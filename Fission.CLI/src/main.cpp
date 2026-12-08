//
// Created by Dottik on 5/10/2025.
//

#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Decompiler.hpp"
#include "Deserializer.hpp"
#include "InstructionDecoder.hpp"
#include "SSABuilder.hpp"
#include "libassert/assert.hpp"
#include "luacode.h"

#include <Luau/Ast.h>
#include <Luau/Compiler.h>
#include <Luau/Parser.h>

#include <Windows.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>

static void CliFailureHandler(const libassert::assertion_info &info) {
    libassert::enable_virtual_terminal_processing_if_needed();
    auto msg = info.to_string(0, libassert::color_scheme::blank);
    std::fprintf(stderr, "\n*** LIBASSERT ASSERTION FAILED ***\n%s\n", msg.c_str());
    std::fflush(stderr);
    std::_Exit(1);
}

struct InitCliHandler {
    InitCliHandler() { libassert::set_failure_handler(CliFailureHandler); }
};
static InitCliHandler g_cliHandlerInit;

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
    Decompiler decompiler{};
    const bool omitComments = std::any_of(argv + 1, argv + argc, [](const char *arg) { return std::strcmp(arg, "--omit-comments") == 0; });
    const bool optimizeIR = std::any_of(argv + 1, argv + argc, [](const char *arg) { return std::strcmp(arg, "--optimize-ir") == 0; });
    const bool debugNotes = std::any_of(argv + 1, argv + argc, [](const char *arg) { return std::strcmp(arg, "--debug-notes") == 0; });
    auto outputFlags = static_cast<DecompilerFlags>(0);
    if (omitComments)
        outputFlags |= DecompilerFlags::OmitFissionComments;
    if (optimizeIR)
        outputFlags |= DecompilerFlags::OptimizeIR;
    if (debugNotes)
        outputFlags |= DecompilerFlags::FissionDebugNotes;
    if (std::any_of(argv + 1, argv + argc, [](const char *arg) { return std::strcmp(arg, "--write-ir") == 0; }))
        outputFlags |= DecompilerFlags::WriteIRToFile;
    if (std::any_of(argv + 1, argv + argc, [](const char *arg) { return std::strcmp(arg, "--recover-inline") == 0; }))
        outputFlags |= DecompilerFlags::RecoverInline;
    if (std::any_of(argv + 1, argv + argc, [](const char *arg) { return std::strcmp(arg, "--auto-name") == 0; }))
        outputFlags |= DecompilerFlags::AutoNameVariables;
    int testOptimizationLevel = 1, testDebugLevel = 2;
    for (int i = 1; i + 1 < argc; ++i)
        if (std::strcmp(argv[i], "--opt") == 0)
            testOptimizationLevel = std::clamp(std::atoi(argv[i + 1]), 0, 2);
        else if (std::strcmp(argv[i], "--debug") == 0)
            testDebugLevel = std::clamp(std::atoi(argv[i + 1]), 0, 2);
    int inputExitCode = 0;
    bool handledInputs = false;

    // Decompile raw or base64-encoded Roblox bytecode with an optional time budget.
    for (int i = 1; i + 1 < argc; ++i) {
        const std::string arg = argv[i];
        // Compile source and print SSA IR with register versions and access modes.
        if (arg == "--ssa-dump") {
            std::ifstream sin(argv[i + 1], std::ios::binary);
            if (!sin) {
                std::fprintf(stderr, "open failed: %s\n", argv[i + 1]);
                return 2;
            }
            std::stringstream sss;
            sss << sin.rdbuf();
            const std::string ssrc = sss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0)
                    flag->value = true;
            Luau::CompileOptions sopts{};
            sopts.optimizationLevel = testOptimizationLevel;
            sopts.debugLevel = 1;
            const std::string bc = Luau::compile(ssrc, sopts);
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
            AnalyzedFunction fn = cfa.DetermineBasicBlocks(&lifted);
            cfa.OptimizeGraph(fn);
            cfa.PruneUnreachable(fn);
            cfa.IdentifyStructures(fn);
            SSABuilder ssa{};
            ssa.Build(fn);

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
            std::ifstream pin(argv[i + 1], std::ios::binary);
            if (!pin) {
                std::fprintf(stderr, "open failed: %s\n", argv[i + 1]);
                return 2;
            }
            std::stringstream pss;
            pss << pin.rdbuf();
            const std::string psrc = pss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0)
                    flag->value = true;
            Luau::Allocator allocator;
            Luau::AstNameTable names(allocator);
            Luau::ParseResult res = Luau::Parser::parse(psrc.data(), psrc.size(), names, allocator, Luau::ParseOptions{});
            if (res.errors.empty()) {
                std::fprintf(stderr, "[parse-check] OK: %s (%zu bytes)\n", argv[i + 1], psrc.size());
                handledInputs = true;
                ++i;
                continue;
            }
            std::fprintf(stderr, "[parse-check] FAIL: %zu error(s) in %s\n", res.errors.size(), argv[i + 1]);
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
            ++i;
            continue;
        }
        // Decode Roblox bytecode and print its lifted AST as JSON.
        if (arg == "--roblox-ast") {
            const std::string p(argv[i + 1]);
            const std::string bytecode = DecodeBase64FileToBinary(std::wstring(p.begin(), p.end()));
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0)
                    flag->value = true;
            decompiler.SetDecompileBudget(std::chrono::seconds(120));
            const auto r = decompiler.DecompileRobloxBytecode(bytecode, DecompilerFlags::CaptureAST | outputFlags);
            std::fprintf(stderr, "[roblox-ast] %s: code=%d\n", argv[i + 1], static_cast<int>(r.resultCode));
            PrintDecompileError(r);
            if (!r.debugNotes.empty())
                std::fprintf(stderr, "%s", r.debugNotes.c_str());
            std::cout << r.astJson << "\n";
            return r.resultCode == DecompileResult::Success ? 0 : 1;
        }
        // Compile source and print its post-rewrite AST as JSON.
        if (arg == "--decompile-test-ast") {
            std::ifstream din(argv[i + 1], std::ios::binary);
            if (!din) {
                std::fprintf(stderr, "open failed: %s\n", argv[i + 1]);
                return 2;
            }
            std::stringstream dss;
            dss << din.rdbuf();
            const std::string dsrc = dss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0)
                    flag->value = true;
            decompiler.SetDecompileBudget(std::chrono::seconds(120));
            Luau::CompileOptions dopts{};
            dopts.optimizationLevel = testOptimizationLevel;
            dopts.debugLevel = testDebugLevel;
            const auto dr = decompiler.DecompileTestCode(dsrc, DecompilerFlags::AutoNameVariables | DecompilerFlags::CaptureAST | outputFlags, dopts);
            std::fprintf(stderr, "[decompile-test-ast] %s: code=%d\n", argv[i + 1], static_cast<int>(dr.resultCode));
            PrintDecompileError(dr);
            if (!dr.debugNotes.empty())
                std::fprintf(stderr, "%s", dr.debugNotes.c_str());
            std::cout << dr.astJson << "\n";
            return dr.resultCode == DecompileResult::Success ? 0 : 1;
        }
        // Compile source to raw bytecode at --opt/--debug; decompile it with --vanilla-file.
        if (arg == "--compile-to" && i + 2 < argc) {
            std::ifstream cin_(argv[i + 1], std::ios::binary);
            if (!cin_) {
                std::fprintf(stderr, "open failed: %s\n", argv[i + 1]);
                return 2;
            }
            std::stringstream css;
            css << cin_.rdbuf();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0)
                    flag->value = true;
            Luau::CompileOptions copts{};
            copts.optimizationLevel = testOptimizationLevel;
            copts.debugLevel = testDebugLevel;
            const std::string cbc = Luau::compile(css.str(), copts);
            if (cbc.empty() || cbc[0] == '\0') {
                std::fprintf(stderr, "[compile-to] compile failed\n");
                return 1;
            }
            std::ofstream(argv[i + 2], std::ios::binary).write(cbc.data(), static_cast<std::streamsize>(cbc.size()));
            std::fprintf(stderr, "[compile-to] %s -> %s (%zu bytes)\n", argv[i + 1], argv[i + 2], cbc.size());
            return 0;
        }
        // Compile and decompile source without generating a CFG graph.
        if (arg == "--decompile-test") {
            std::ifstream din(argv[i + 1], std::ios::binary);
            if (!din) {
                std::fprintf(stderr, "open failed: %s\n", argv[i + 1]);
                return 2;
            }
            std::stringstream dss;
            dss << din.rdbuf();
            const std::string dsrc = dss.str();
            for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
                if (strncmp(flag->name, "Luau", 4) == 0)
                    flag->value = true;
            decompiler.SetDecompileBudget(std::chrono::seconds(120));
            Luau::CompileOptions dopts{};
            dopts.optimizationLevel = testOptimizationLevel;
            dopts.debugLevel = testDebugLevel;
            const auto dr = decompiler.DecompileTestCode(dsrc, DecompilerFlags::AutoNameVariables | DecompilerFlags::WriteIRToFile | outputFlags, dopts);
            std::fprintf(stderr, "[decompile-test] %s: code=%d (IR -> ir_out.txt)\n", argv[i + 1], static_cast<int>(dr.resultCode));
            PrintDecompileError(dr);
            if (!dr.debugNotes.empty())
                std::fprintf(stderr, "%s", dr.debugNotes.c_str());
            std::cout << "\n===SOURCE===\n" << dr.decompilationOutput << "\n===END===\n";
            return dr.resultCode == DecompileResult::Success ? 0 : 1;
        }
        const bool isVanilla = (arg == "--vanilla-file");
        const bool isBin = (arg == "--roblox-file") || isVanilla;
        const bool isB64 = (arg == "--roblox-b64");
        if (!isBin && !isB64)
            continue;
        std::string bytecode;
        if (isBin) {
            std::ifstream in(argv[i + 1], std::ios::binary);
            if (!in) {
                std::fprintf(stderr, "open failed: %s\n", argv[i + 1]);
                return 2;
            }
            std::stringstream ss;
            ss << in.rdbuf();
            bytecode = ss.str();
        } else {
            const std::string p(argv[i + 1]);
            bytecode = DecodeBase64FileToBinary(std::wstring(p.begin(), p.end()));
        }
        for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
            if (strncmp(flag->name, "Luau", 4) == 0)
                flag->value = true;
        decompiler.SetDecompileBudget(std::chrono::seconds(120));
        const auto t0 = std::chrono::steady_clock::now();
        const auto r = isVanilla ? decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::PrintTimingBreakdown | DecompilerFlags::VanillaEnvironment | outputFlags)
                                 : decompiler.DecompileRobloxBytecode(bytecode, DecompilerFlags::PrintTimingBreakdown | outputFlags);
        const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - t0).count();
        const size_t lines = static_cast<size_t>(std::count(r.decompilationOutput.begin(), r.decompilationOutput.end(), '\n'));
        std::fprintf(
            stderr, "[roblox] %s: code=%d %lldms %zu lines %zu bytes\n", argv[i + 1], static_cast<int>(r.resultCode), static_cast<long long>(ms), lines,
            r.decompilationOutput.size()
        );
        PrintDecompileError(r);
        if (!r.debugNotes.empty())
            std::fprintf(stderr, "%s", r.debugNotes.c_str());
        if (!r.timingStatistics.empty())
            std::fprintf(stderr, "%s\n", r.timingStatistics.c_str());
        std::cout << "\n===SOURCE===\n" << r.decompilationOutput << "\n===END===\n";
        const std::string recompiled = Luau::compile(r.decompilationOutput, Luau::CompileOptions{});
        const bool recompiles = !recompiled.empty() && recompiled.front() != '\0';
        std::fprintf(stderr, "[roblox] recompile: %s\n", recompiles ? "ok" : recompiled.empty() ? "(empty)" : recompiled.c_str() + 1);
        if (r.resultCode != DecompileResult::Success || !recompiles)
            inputExitCode = 1;
        handledInputs = true;
        ++i;
    }
    if (handledInputs)
        return inputExitCode;

    std::string s = "____";
    uintptr_t size = 0;
    auto sz = luau_compile(
        "print(\"hi\", 0, vector.create(1,1,1), { a = 2 }, nil, 0.2)", sizeof("print(\"hi\", 0, vector.create(1,1,1), { a = 2 }, nil, 0.2)"), nullptr, &size
    );
    s.resize(size);
    memcpy(s.data(), sz, size);
    for (unsigned char c : s) {
        std::cout << std::format("0x{:02x}, ", c);
    }

    for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (strncmp(flag->name, "Luau", 4) == 0)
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
    ASSERT(decompileResult.resultCode == DecompileResult::Success, "Decompilation failed.");

    std::cout << "\n===SOURCE===\n" << decompileResult.decompilationOutput << "\n===END===\n";

    if (!decompileResult.timingStatistics.empty())
        std::cout << decompileResult.timingStatistics << std::endl;

    system("graph_generator.bat");
}
