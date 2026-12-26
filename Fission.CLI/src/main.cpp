//
// Created by Dottik on 5/10/2025.
//

#include "Analysis/ProgramEquivalence.hpp"
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Decompiler.hpp"
#include "Deserializer.hpp"
#include "InstructionDecoder.hpp"
#include "SSABuilder.hpp"
#include "libassert/assert.hpp"

#include <Luau/Ast.h>
#include <Luau/Compiler.h>
#include <Luau/Parser.h>

#include <Windows.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <sstream>
#include <string_view>
#include <vector>

#include "CrashTrace.hpp"

static void CliFailureHandler(const libassert::assertion_info &info) {
    libassert::enable_virtual_terminal_processing_if_needed();
    auto msg = info.to_string(0, libassert::color_scheme::blank);
    std::fprintf(stderr, "\n*** LIBASSERT ASSERTION FAILED ***\n%s\n", msg.c_str());
    std::fflush(stderr);
    std::_Exit(1);
}

// Debug-CRT and MSVC STL checks otherwise block headless runs on a modal dialog.
static void SuppressCrashDialogs() {
    SetErrorMode(SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX | SEM_NOOPENFILEERRORBOX);
    for ([[maybe_unused]] int report : {_CRT_ASSERT, _CRT_ERROR, _CRT_WARN}) {
        _CrtSetReportMode(report, _CRTDBG_MODE_FILE);
        _CrtSetReportFile(report, _CRTDBG_FILE_STDERR);
    }
    _set_abort_behavior(0, _WRITE_ABORT_MSG | _CALL_REPORTFAULT);
}

struct InitCliHandler {
    InitCliHandler() { libassert::set_failure_handler(CliFailureHandler); }
};
static InitCliHandler g_cliHandlerInit;

struct CliJob {
    std::string mode, path, extra;
};

static constexpr std::array<std::string_view, 8> kInputModes{
    "--vanilla-file", "--roblox-file", "--roblox-b64", "--roblox-ast", "--decompile-test", "--decompile-test-ast", "--ssa-dump", "--parse-check"
};

static std::optional<DecompilerFlags> OutputFlagFor(const std::string_view arg) {
    if (arg == "--omit-comments")
        return DecompilerFlags::OmitFissionComments;
    if (arg == "--optimize-ir")
        return DecompilerFlags::OptimizeIR;
    if (arg == "--debug-notes")
        return DecompilerFlags::FissionDebugNotes;
    if (arg == "--write-ir")
        return DecompilerFlags::WriteIRToFile;
    if (arg == "--recover-inline")
        return DecompilerFlags::RecoverInline;
    if (arg == "--reroll-loops")
        return DecompilerFlags::RerollLoops;
    if (arg == "--auto-name")
        return DecompilerFlags::AutoNameVariables;
    if (arg == "--infer-types")
        return DecompilerFlags::InferTypes;
    if (arg == "--infer-roblox-types")
        return DecompilerFlags::InferRobloxTypes;
    return std::nullopt;
}

static void PrintUsage(const char *program) {
    std::fprintf(
        stdout,
        "Usage: %s <mode> <file> [options]\n"
        "\n"
        "Decompile bytecode:\n"
        "  --vanilla-file <file>        Decompile raw (unencoded) Luau bytecode\n"
        "  --roblox-file <file>         Decompile raw Roblox-encoded bytecode\n"
        "  --roblox-b64 <file>          Decompile base64 Roblox-encoded bytecode\n"
        "  --roblox-ast <file>          Base64 Roblox bytecode -> lifted AST as JSON\n"
        "  (the bytecode modes accept several files in one run)\n"
        "\n"
        "Compile Luau source, then decompile it:\n"
        "  --decompile-test <file>      Round-trip source; IR written to ir_out.txt\n"
        "  --decompile-test-ast <file>  Round-trip source -> post-rewrite AST as JSON\n"
        "  --ssa-dump <file>            Print SSA IR with register versions and access modes\n"
        "  --compile-to <src> <out>     Write raw bytecode (decompile with --vanilla-file)\n"
        "  --parse-check <file>         Parse only, report syntax errors\n"
        "\n"
        "Options:\n"
        "  --opt <0-2>                  Compiler optimization level for source modes (default 1)\n"
        "  --debug <0-2>                Compiler debug level for source modes (default 2)\n"
        "  --auto-name                  Name variables from usage\n"
        "  --no-recover-inline          Keep calls the compiler inlined as inlined code (recovered by default)\n"
        "  --no-reroll-loops            Keep loops the compiler unrolled as unrolled code (rerolled by default)\n"
        "  --infer-types                Annotate types inferred from how values are used\n"
        "  --infer-roblox-types         Annotate Roblox class types of services, instances and constructors\n"
        "  --optimize-ir                Run IR optimizations\n"
        "  --omit-comments              Drop the Fission header and notes from the output\n"
        "  --debug-notes                Print decompiler debug notes to stderr\n"
        "  --write-ir                   Write the lifted IR to ir_out.txt\n"
        "  --disable-rewriter <name>    Skip an AST rewriter by its pipeline name (repeatable; required passes still run)\n"
        "  --force-routes <n>           Give n shared blocks of each function one way in before lifting (testing)\n"
        "  -o, --output <file>          Write the decompiled source (or AST JSON) to <file> instead of stdout\n"
        "  -h, --help                   Show this help\n"
        "\n"
        "No arguments: decompile ./test.txt (Luau source) and render cfg.svg via graph_generator.bat.\n",
        program
    );
}

static void PrintDecompileError(const DecompilationResult &result) {
    if (!result.errorMessage.empty())
        std::fprintf(stderr, "%s\n", result.errorMessage.c_str());
}

#pragma comment(lib, "crypt32.lib")

std::string DecodeBase64FileToBinary(const std::wstring &filepath) {
    std::ifstream file(filepath.c_str(), std::ios::binary);
    if (!file.is_open())
        throw std::runtime_error("Failed to open Base64 file");

    std::stringstream ss;
    ss << file.rdbuf();
    std::string rawContent = ss.str();

    std::string base64Content;
    base64Content.reserve(rawContent.size());

    for (unsigned char c : rawContent) {
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '+' || c == '/' || c == '=') {
            base64Content.push_back(c);
        }
    }

    if (base64Content.empty())
        throw std::runtime_error("Base64 content is empty after sanitization");

    while (base64Content.size() % 4 != 0) {
        base64Content.push_back('=');
    }

    DWORD decodedLength = 0;
    if (!CryptStringToBinaryA(
            base64Content.c_str(), static_cast<DWORD>(base64Content.size()), CRYPT_STRING_BASE64, nullptr, &decodedLength, nullptr, nullptr
        )) {
        throw std::runtime_error("CryptStringToBinaryA (Size) failed with error: " + std::to_string(GetLastError()));
    }

    std::vector<BYTE> decodedData(decodedLength);
    if (!CryptStringToBinaryA(
            base64Content.c_str(), static_cast<DWORD>(base64Content.size()), CRYPT_STRING_BASE64, decodedData.data(), &decodedLength, nullptr, nullptr
        )) {
        throw std::runtime_error("CryptStringToBinaryA (Decode) failed with error: " + std::to_string(GetLastError()));
    }

    decodedData.resize(decodedLength);
    return std::string(reinterpret_cast<const char *>(decodedData.data()), decodedData.size());
}

int main(int argc, char **argv) {
    SuppressCrashDialogs();
    Fission::InstallCrashTraceHandler();
    std::vector<CliJob> jobs;
    auto outputFlags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    int testOptimizationLevel = 1, testDebugLevel = 2;
    std::string outputPath;
    std::set<std::string, std::less<>> disabledRewriters;
    const auto with = [&](DecompilerFlags flags) {
        DecompilerSettings settings{flags};
        settings.disabledRewriters = disabledRewriters;
        return settings;
    };
    const auto fail = [](const std::string &message) {
        std::fprintf(stderr, "error: %s\nRun with --help for usage.\n", message.c_str());
        return 2;
    };
    for (int i = 1; i < argc; ++i) {
        const std::string arg = argv[i];
        const auto value = [&]() -> const char * { return i + 1 < argc ? argv[++i] : nullptr; };
        if (arg == "-h" || arg == "--help" || arg == "/?" || arg == "?") {
            PrintUsage(argv[0]);
            return 0;
        }
        if (arg == "--opt" || arg == "--debug") {
            const char *raw = value();
            const std::string_view level = raw ? raw : "";
            if (level != "0" && level != "1" && level != "2")
                return fail(arg + " expects 0, 1 or 2");
            (arg == "--opt" ? testOptimizationLevel : testDebugLevel) = level[0] - '0';
        } else if (arg == "--disable-rewriter") {
            const char *name = value();
            if (!name)
                return fail(arg + " expects a rewriter name");
            disabledRewriters.emplace(name);
        } else if (arg == "--force-routes") {
            const char *count = value();
            if (!count)
                return fail(arg + " expects a number");
            Fission::g_routesForced = std::atoi(count);
        } else if (arg == "-o" || arg == "--output") {
            const char *path = value();
            if (!path)
                return fail(arg + " expects a file");
            outputPath = path;
        } else if (arg == "--compile-to") {
            const char *source = value();
            const char *output = value();
            if (!source || !output)
                return fail("--compile-to expects <src> <out>");
            jobs.push_back({arg, source, output});
        } else if (std::ranges::find(kInputModes, arg) != kInputModes.end()) {
            const char *path = value();
            if (!path)
                return fail(arg + " expects a file");
            jobs.push_back({arg, path, {}});
        } else if (arg == "--no-recover-inline") {
            outputFlags &= ~DecompilerFlags::RecoverInline;
        } else if (arg == "--no-reroll-loops") {
            outputFlags &= ~DecompilerFlags::RerollLoops;
        } else if (const auto flag = OutputFlagFor(arg)) {
            outputFlags |= *flag;
        } else {
            return fail("unknown argument '" + arg + "'");
        }
    }
    if (argc > 1 && jobs.empty())
        return fail("no input given");
    if (!outputPath.empty() && jobs.size() > 1)
        return fail("--output takes a single input");
    if (argc == 1 && !std::filesystem::exists("test.txt")) {
        PrintUsage(argv[0]);
        return 2;
    }
    const auto emit = [&](const std::string &text, const bool markers) {
        if (!outputPath.empty()) {
            std::ofstream(outputPath, std::ios::binary) << text;
            std::fprintf(stderr, "wrote %s\n", outputPath.c_str());
        } else if (markers) {
            std::cout << "\n===SOURCE===\n" << text << "\n===END===\n";
        } else {
            std::cout << text << "\n";
        }
    };
    Decompiler decompiler{};
    int inputExitCode = 0;
    bool handledInputs = false;

    for (const auto &job : jobs) {
        const std::string &arg = job.mode;
        const char *path = job.path.c_str();
        // Compile source and print SSA IR with register versions and access modes.
        if (arg == "--ssa-dump") {
            std::ifstream sin(path, std::ios::binary);
            if (!sin) {
                std::fprintf(stderr, "open failed: %s\n", path);
                return 2;
            }
            std::stringstream sss;
            sss << sin.rdbuf();
            const std::string ssrc = sss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
                    flag->value = true;
            Luau::CompileOptions sopts{};
            sopts.optimizationLevel = testOptimizationLevel;
            sopts.debugLevel = 1;
            // bytecode opens with its version, which no source does
            const std::string bc = !ssrc.empty() && static_cast<unsigned char>(ssrc[0]) < '\t' + 24 && ssrc[0] != '\t' && ssrc[0] != '\n' && ssrc[0] != '\r'
                                       ? ssrc
                                       : Luau::compile(ssrc, sopts);
            if (bc.empty() || bc[0] == '\0') {
                std::fprintf(stderr, "[ssa-dump] compile failed\n");
                return 1;
            }
            Fission::InstructionDecoder decoder{};
            Deserializer des{};
            auto d = des.Deserialize(bc);
            if (!d || d->functions.empty()) {
                std::fprintf(stderr, "[ssa-dump] deserialize failed\n");
                return 1;
            }
            BytecodeLifter lifter{&decoder};
            LiftedFunction lifted = lifter.LiftDeserializedBytecode(*d);
            ControlFlowAnalyzer cfa{};
            cfa.SetOptimizing((outputFlags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR);
            AnalyzedFunction fn;
            try {
                fn = cfa.DetermineBasicBlocks(&lifted);
                cfa.OptimizeGraph(fn);
                cfa.PruneUnreachable(fn);
                cfa.IdentifyStructures(fn);
                SSABuilder ssa{};
                ssa.Build(fn);
            } catch (const std::exception &error) {
                // what it cannot lay out it lists as lifted
                std::printf("!! %s\n", error.what());
                const auto list = [](const auto &self, const LiftedFunction &function) -> void {
                    std::printf("== function (params=%d) ==\n", function.numparams);
                    for (size_t at = 0; at < function.instructions.size(); ++at) {
                        const auto &instruction = function.instructions[at];
                        std::string text;
                        for (const auto &operand : instruction.operands)
                            text += operand.type == LiftedOperandType::Register ? std::format(" R{}", operand.value.reg) : std::format(" {}", operand.value.imm.n);
                        std::printf("  _%zu %s%s", at, std::string(OperationToString(instruction.operation)).c_str(), text.c_str());
                        if (ControlFlowAnalyzer::JumpOperand(instruction.operation))
                            std::printf(" -> _%d", Fission::JumpTargetOf(instruction, static_cast<int32_t>(at)));
                        std::printf("\n");
                    }
                    for (const auto &inner : function.subfunctions)
                        self(self, inner);
                };
                list(list, lifted);
                return 1;
            }

            std::function<void(const AnalyzedFunction &, int)> dump = [&](const AnalyzedFunction &f, int depth) {
                const std::string pad(depth * 2, ' ');
                std::printf(
                    "%s== function (params=%d) blocks=%zu ==\n", pad.c_str(), f.lpLiftedFunction ? f.lpLiftedFunction->numparams : 0, f.basicBlocks.size()
                );
                auto opnd = [&](const LiftedInstruction &in, size_t k) {
                    const auto &o = in.operands[k];
                    if (o.type != LiftedOperandType::Register)
                        return std::string("#");
                    const AccessType a = SSABuilder::GetRegisterAccess(in, k);
                    const char *acc = a == AccessType::Write ? "w" : a == AccessType::ReadWrite ? "rw" : a == AccessType::Read ? "r" : "-";
                    return std::format("R{}:v{}{}", o.value.reg, o.ssaVersion, acc);
                };
                std::map<const LiftedInstruction *, std::vector<SSARef>> defsOf;
                for (const auto &[ref, def] : f.definitionMap)
                    defsOf[def].push_back(ref);
                const auto uses = [&](const SSARef &ref) {
                    const auto count = f.useCounts.find(ref);
                    return count == f.useCounts.end() ? 0 : count->second;
                };
                const auto joinIds = [](const auto &ids) {
                    std::string out;
                    for (const auto id : ids)
                        out += std::format("{}{}", out.empty() ? "" : ",", id);
                    return out;
                };
                const auto defsText = [&](const LiftedInstruction *def) {
                    std::string out;
                    if (const auto found = defsOf.find(def); found != defsOf.end())
                        for (const auto &ref : found->second)
                            out += std::format(" R{}#{}(uses={})", ref.regIndex, ref.version, uses(ref));
                    return out;
                };
                for (const auto &b : f.basicBlocks) {
                    std::printf(
                        "%sBB%u [%s] preds=[%s] succs=[%s]\n", pad.c_str(), b.dwBlockId, BlockTypeToString(b.bType).c_str(), joinIds(b.predecessors).c_str(),
                        joinIds(b.successors).c_str()
                    );
                    for (const auto &phi : b.phiNodes) {
                        if (phi.operands.empty())
                            continue;
                        std::string inputs;
                        for (size_t k = 1; k < phi.operands.size(); ++k)
                            inputs += std::format("{}v{}", k > 1 ? ", " : "", phi.operands[k].ssaVersion);
                        std::printf("%s    PHI R%d:v%d <- [%s] uses=%d\n", pad.c_str(), phi.operands[0].value.reg, phi.operands[0].ssaVersion, inputs.c_str(),
                                    uses({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion}));
                    }
                    if (!b.lpHead)
                        continue;
                    for (const LiftedInstruction *p = b.lpHead; p && p <= b.lpTail; ++p) {
                        std::string ops;
                        for (size_t k = 0; k < p->operands.size(); ++k)
                            ops += (k ? ", " : "") + opnd(*p, k);
                        std::string implicit;
                        if (const auto found = f.implicitUses.find(p); found != f.implicitUses.end())
                            implicit = " implicit=[" + joinIds(found->second) + "]";
                        std::printf("%s    _%d %s %s%s  defs:%s\n", pad.c_str(), p->instructionIndex, std::string(OperationToString(p->operation)).c_str(), ops.c_str(),
                                    implicit.c_str(), defsText(p).c_str());
                    }
                }
                // verifier: users/useCounts agree, every used version is defined, phi arity matches predecessors
                for (const auto &[ref, list] : f.users) {
                    if (static_cast<int32_t>(list.size()) != uses(ref))
                        std::printf("%s  !! R%d#%d users=%zu useCount=%d\n", pad.c_str(), ref.regIndex, ref.version, list.size(), uses(ref));
                    for (size_t a = 0; a < list.size(); ++a)
                        for (size_t c = a + 1; c < list.size(); ++c)
                            if (list[a] == list[c] && list[a]->operation != LiftedOperation::PHI && std::ranges::count_if(list[a]->operands, [&](const LiftedOperand &o) { return o.type == LiftedOperandType::Register && o.value.reg == ref.regIndex; }) < 2)
                                std::printf("%s  !! R%d#%d listed twice by _%d %s\n", pad.c_str(), ref.regIndex, ref.version, list[a]->instructionIndex,
                                            std::string(OperationToString(list[a]->operation)).c_str());
                    if (ref.version > 0 && !f.definitionMap.contains(ref))
                        std::printf("%s  !! R%d#%d used but never defined\n", pad.c_str(), ref.regIndex, ref.version);
                }
                const auto dominators = AnalyzeDenominators(f);
                const auto dominates = [&](int32_t outer, int32_t inner) {
                    for (int32_t cursor = inner; cursor >= 0;) {
                        if (cursor == outer)
                            return true;
                        const auto it = dominators.find(cursor);
                        if (it == dominators.end() || it->second.idom == cursor)
                            return false;
                        cursor = it->second.idom;
                    }
                    return false;
                };
                std::map<const LiftedInstruction *, int32_t> blockOf;
                for (const auto &b : f.basicBlocks) {
                    for (const auto &phi : b.phiNodes)
                        blockOf[&phi] = static_cast<int32_t>(b.dwBlockId);
                    if (b.lpHead)
                        for (const LiftedInstruction *p = b.lpHead; p <= b.lpTail; ++p)
                            blockOf[p] = static_cast<int32_t>(b.dwBlockId);
                }
                for (const auto &[ref, list] : f.users) {
                    const auto def = f.definitionMap.find(ref);
                    if (def == f.definitionMap.end() || !blockOf.contains(def->second))
                        continue;
                    const int32_t defBlock = blockOf.at(def->second);
                    for (const auto *user : list) {
                        if (!blockOf.contains(user))
                            continue;
                        const int32_t useBlock = blockOf.at(user);
                        bool ok = false;
                        if (user->operation == LiftedOperation::PHI) {
                            const auto &b = f.basicBlocks[useBlock];
                            for (size_t k = 1; k < user->operands.size() && !ok; ++k)
                                if (user->operands[k].ssaVersion == ref.version)
                                    ok = k > b.predecessors.size() ? defBlock == 0 : dominates(defBlock, static_cast<int32_t>(b.predecessors[k - 1]));
                        } else
                            ok = defBlock == useBlock ? def->second->operation == LiftedOperation::PHI || def->second <= user : dominates(defBlock, useBlock);
                        if (!ok)
                            std::printf("%s  !! R%d#%d defined in BB%d by _%d %s does not dominate its use in BB%d by _%d %s\n", pad.c_str(), ref.regIndex,
                                        ref.version, defBlock, def->second->instructionIndex, std::string(OperationToString(def->second->operation)).c_str(),
                                        useBlock, user->instructionIndex, std::string(OperationToString(user->operation)).c_str());
                    }
                }
                for (const auto &b : f.basicBlocks)
                    for (const auto &phi : b.phiNodes) {
                        const size_t expected = b.predecessors.size() + (b.dwBlockId == 0 ? 1 : 0);
                        if (phi.operands.size() != expected + 1)
                            std::printf("%s  !! BB%u phi R%d arity %zu for %zu predecessors\n", pad.c_str(), b.dwBlockId, phi.operands[0].value.reg,
                                        phi.operands.size() - 1, b.predecessors.size());
                        for (size_t k = 1; k < phi.operands.size(); ++k) {
                            if (phi.operands[k].ssaVersion >= 0 || k > b.predecessors.size())
                                continue;
                            const uint32_t pred = b.predecessors[k - 1];
                            const auto *latchTail = b.loopLatch && *b.loopLatch < f.basicBlocks.size() ? f.basicBlocks[*b.loopLatch].lpTail : nullptr;
                            const bool genericEntry = latchTail && latchTail->operation == LiftedOperation::FORGLOOP && pred != *b.loopLatch;
                            const char *kind = b.loopLatch == pred ? "latch" : genericEntry ? "generic-entry" : "other";
                            const bool duplicate = std::count(b.predecessors.begin(), b.predecessors.end(), pred) > 1;
                            std::printf("%s  !! BB%u phi R%d:v%d input %zu from BB%u undefined (%s%s)\n", pad.c_str(), b.dwBlockId, phi.operands[0].value.reg,
                                        phi.operands[0].ssaVersion, k, pred, kind, duplicate ? ", duplicate edge" : "");
                        }
                    }
                for (const auto &inner : f.innerFunctions)
                    dump(inner, depth + 1);
            };
            dump(fn, 0);
            return 0;
        }
        // Parse without compiling, avoiding Luau's 200-local compiler limit.
        if (arg == "--parse-check") {
            std::ifstream pin(path, std::ios::binary);
            if (!pin) {
                std::fprintf(stderr, "open failed: %s\n", path);
                return 2;
            }
            std::stringstream pss;
            pss << pin.rdbuf();
            const std::string psrc = pss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
                    flag->value = true;
            Luau::Allocator allocator;
            Luau::AstNameTable names(allocator);
            Luau::ParseResult res = Luau::Parser::parse(psrc.data(), psrc.size(), names, allocator, Luau::ParseOptions{});
            if (res.errors.empty()) {
                std::fprintf(stderr, "[parse-check] OK: %s (%zu bytes)\n", path, psrc.size());
                handledInputs = true;
                continue;
            }
            std::fprintf(stderr, "[parse-check] FAIL: %zu error(s) in %s\n", res.errors.size(), path);
            size_t shown = 0;
            for (const auto &e : res.errors) {
                if (shown++ >= 100) {
                    std::fprintf(stderr, "  ... %zu more\n", res.errors.size() - 100);
                    break;
                }
                const Luau::Location loc = e.getLocation();
                std::fprintf(stderr, "  %d:%d: %s\n", static_cast<int>(loc.begin.line) + 1, static_cast<int>(loc.begin.column) + 1, e.getMessage().c_str());
            }
            inputExitCode = 1;
            handledInputs = true;
            continue;
        }
        // Decode Roblox bytecode and print its lifted AST as JSON.
        if (arg == "--roblox-ast") {
            const std::string p(path);
            const std::string bytecode = DecodeBase64FileToBinary(std::wstring(p.begin(), p.end()));
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
                    flag->value = true;
            decompiler.SetDecompileBudget(std::chrono::seconds(120));
            const auto r = decompiler.DecompileRobloxBytecode(bytecode, with(DecompilerFlags::CaptureAST | outputFlags));
            std::fprintf(stderr, "[roblox-ast] %s: code=%d\n", path, static_cast<int>(r.resultCode));
            PrintDecompileError(r);
            if (!r.debugNotes.empty())
                std::fprintf(stderr, "%s", r.debugNotes.c_str());
            emit(r.astJson, false);
            return r.resultCode == DecompileResult::Success ? 0 : 1;
        }
        // Compile source and print its post-rewrite AST as JSON.
        if (arg == "--decompile-test-ast") {
            std::ifstream din(path, std::ios::binary);
            if (!din) {
                std::fprintf(stderr, "open failed: %s\n", path);
                return 2;
            }
            std::stringstream dss;
            dss << din.rdbuf();
            const std::string dsrc = dss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
                    flag->value = true;
            decompiler.SetDecompileBudget(std::chrono::seconds(120));
            Luau::CompileOptions dopts{};
            dopts.optimizationLevel = testOptimizationLevel;
            dopts.debugLevel = testDebugLevel;
            const auto dr = decompiler.DecompileTestCode(dsrc, with(DecompilerFlags::AutoNameVariables | DecompilerFlags::CaptureAST | outputFlags), dopts);
            std::fprintf(stderr, "[decompile-test-ast] %s: code=%d\n", path, static_cast<int>(dr.resultCode));
            PrintDecompileError(dr);
            if (!dr.debugNotes.empty())
                std::fprintf(stderr, "%s", dr.debugNotes.c_str());
            emit(dr.astJson, false);
            return dr.resultCode == DecompileResult::Success ? 0 : 1;
        }
        // Compile source to raw bytecode at --opt/--debug; decompile it with --vanilla-file.
        if (arg == "--compile-to") {
            std::ifstream cin_(path, std::ios::binary);
            if (!cin_) {
                std::fprintf(stderr, "open failed: %s\n", path);
                return 2;
            }
            std::stringstream css;
            css << cin_.rdbuf();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
                    flag->value = true;
            Luau::CompileOptions copts{};
            copts.optimizationLevel = testOptimizationLevel;
            copts.debugLevel = testDebugLevel;
            const std::string cbc = Luau::compile(css.str(), copts);
            if (cbc.empty() || cbc[0] == '\0') {
                std::fprintf(stderr, "[compile-to] compile failed\n");
                return 1;
            }
            std::ofstream(job.extra.c_str(), std::ios::binary).write(cbc.data(), static_cast<std::streamsize>(cbc.size()));
            std::fprintf(stderr, "[compile-to] %s -> %s (%zu bytes)\n", path, job.extra.c_str(), cbc.size());
            return 0;
        }
        // Compile and decompile source without generating a CFG graph.
        if (arg == "--decompile-test") {
            std::ifstream din(path, std::ios::binary);
            if (!din) {
                std::fprintf(stderr, "open failed: %s\n", path);
                return 2;
            }
            std::stringstream dss;
            dss << din.rdbuf();
            const std::string dsrc = dss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
                    flag->value = true;
            decompiler.SetDecompileBudget(std::chrono::seconds(120));
            Luau::CompileOptions dopts{};
            dopts.optimizationLevel = testOptimizationLevel;
            dopts.debugLevel = testDebugLevel;
            const auto dr = decompiler.DecompileTestCode(dsrc, with(DecompilerFlags::AutoNameVariables | DecompilerFlags::WriteIRToFile | outputFlags), dopts);
            std::fprintf(stderr, "[decompile-test] %s: code=%d (IR -> ir_out.txt)\n", path, static_cast<int>(dr.resultCode));
            PrintDecompileError(dr);
            if (!dr.debugNotes.empty())
                std::fprintf(stderr, "%s", dr.debugNotes.c_str());
            emit(dr.decompilationOutput, true);
            return dr.resultCode == DecompileResult::Success ? 0 : 1;
        }
        const bool isVanilla = (arg == "--vanilla-file");
        const bool isBin = (arg == "--roblox-file") || isVanilla;
        const bool isB64 = (arg == "--roblox-b64");
        if (!isBin && !isB64)
            continue;
        std::string bytecode;
        if (isBin) {
            std::ifstream in(path, std::ios::binary);
            if (!in) {
                std::fprintf(stderr, "open failed: %s\n", path);
                return 2;
            }
            std::stringstream ss;
            ss << in.rdbuf();
            bytecode = ss.str();
        } else {
            const std::string p(path);
            bytecode = DecodeBase64FileToBinary(std::wstring(p.begin(), p.end()));
        }
        for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
            if (strncmp(flag->name, "Luau", 4) == 0 || strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 ||
                strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0)
                flag->value = true;
        decompiler.SetDecompileBudget(std::chrono::seconds(120));
        const auto t0 = std::chrono::steady_clock::now();
        const auto r = isVanilla ? decompiler.DecompileVanillaBytecode(bytecode, with(DecompilerFlags::PrintTimingBreakdown | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitIR | outputFlags))
                                 : decompiler.DecompileRobloxBytecode(bytecode, with(DecompilerFlags::PrintTimingBreakdown | DecompilerFlags::OmitIR | outputFlags));
        const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        const size_t lines = static_cast<size_t>(std::count(r.decompilationOutput.begin(), r.decompilationOutput.end(), '\n'));
        std::fprintf(
            stderr, "[roblox] %s: code=%d %lldms %zu lines %zu bytes\n", path, static_cast<int>(r.resultCode), static_cast<long long>(ms), lines,
            r.decompilationOutput.size()
        );
        PrintDecompileError(r);
        if (!r.debugNotes.empty())
            std::fprintf(stderr, "%s", r.debugNotes.c_str());
        if (!r.timingStatistics.empty())
            std::fprintf(stderr, "%s\n", r.timingStatistics.c_str());
        emit(r.decompilationOutput, true);
        const std::string recompiled = Luau::compile(r.decompilationOutput, Luau::CompileOptions{});
        const bool recompiles = !recompiled.empty() && recompiled.front() != '\0';
        std::fprintf(stderr, "[roblox] recompile: %s\n", recompiles ? "ok" : recompiled.empty() ? "(empty)" : recompiled.c_str() + 1);
        if (r.resultCode != DecompileResult::Success || !recompiles)
            inputExitCode = 1;
        handledInputs = true;
    }
    if (handledInputs)
        return inputExitCode;

    for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (strncmp(flag->name, "Luau", 4) == 0 || strncmp(flag->name, "DebugLuauUserDefinedClasses", 27) == 0)
            flag->value = true; // enable all fflags, because integer is experimental.

    Luau::CompileOptions tmpOpts{};
    tmpOpts.optimizationLevel = 2;
    tmpOpts.debugLevel = 0;
    auto decompileResult = decompiler.DecompileTestCodeFromFile(
        "test.txt",
        DecompilerFlags::PrintTimingBreakdown | DecompilerFlags::WriteIRToFile | DecompilerFlags::GenerateSSAIRGraph | DecompilerFlags::GenerateIRGraph |
            DecompilerFlags::InferRobloxTypes | DecompilerFlags::InferTypes | DecompilerFlags::AutoNameVariables,
        tmpOpts
    );
    if (decompileResult.resultCode != DecompileResult::Success) {
        PrintDecompileError(decompileResult);
        return 1;
    }

    emit(decompileResult.decompilationOutput, true);

    if (!decompileResult.timingStatistics.empty())
        std::cout << decompileResult.timingStatistics << std::endl;

    system("graph_generator.bat");
}
