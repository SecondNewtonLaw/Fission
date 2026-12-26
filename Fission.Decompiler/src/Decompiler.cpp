#include "Decompiler.hpp"
#include "Fission/Rewriter.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Analysis/ConstantPropagation.hpp"
#include "Analysis/RobloxTypeInferer.hpp"
#include "Analysis/TypeInferer.hpp"
#include "FloatingPointClassify.hpp"
#include "Luau/Bytecode.h"
#include "Luau/Common.h"
#include "LuauIdentifiers.hpp"
#include "Rewriters/AttributeRenamer.hpp"
#include "Rewriters/BoolStoreFolder.hpp"
#include "Rewriters/ChildLookupRenamer.hpp"
#include "Rewriters/ClassMethodRewriter.hpp"
#include "Rewriters/ClassNameRestorer.hpp"
#include "Rewriters/CommutedNumberGuard.hpp"
#include "Rewriters/ConditionFolder.hpp"
#include "Rewriters/ConstLiteralFolder.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "Rewriters/ConstructorResultRenamer.hpp"
#include "Rewriters/CounterLoopFolder.hpp"
#include "Rewriters/DeadArmPruner.hpp"
#include "Rewriters/DeadLocalEliminator.hpp"
#include "Rewriters/DeadStoreEliminator.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/DeepChainSplitter.hpp"
#include "Rewriters/ExitFlagFolder.hpp"
#include "Rewriters/ExportDeclarationRewriter.hpp"
#include "Rewriters/FoldedPowerGuard.hpp"
#include "Rewriters/GetterRenamer.hpp"
#include "Rewriters/GlobalAssignmentRenamer.hpp"
#include "Rewriters/GuardedArmOpener.hpp"
#include "Rewriters/IfChainSimplifier.hpp"
#include "Rewriters/IfExpressionFolder.hpp"
#include "Rewriters/IfExpressionToLogical.hpp"
#include "Rewriters/ImpliedTestFolder.hpp"
#include "Rewriters/InlineRegionMarker.hpp"
#include "Rewriters/KnownLoopCleaner.hpp"
#include "Rewriters/LeadingDeclarationSink.hpp"
#include "Rewriters/LengthCountRenamer.hpp"
#include "Rewriters/LocalDeclarationSplitter.hpp"
#include "Rewriters/LocalFusion.hpp"
#include "Rewriters/LocalLimiter.hpp"
#include "Rewriters/LongConditionSplitter.hpp"
#include "Rewriters/LongIfChainSplitter.hpp"
#include "Rewriters/LoopReroller.hpp"
#include "Rewriters/LoopVariableRenamer.hpp"
#include "Rewriters/LoopVariableWriteFolder.hpp"
#include "Rewriters/MultipleAssignmentFolder.hpp"
#include "Rewriters/NameFieldRenamer.hpp"
#include "Rewriters/ParameterAliasEliminator.hpp"
#include "Rewriters/ParameterRenamer.hpp"
#include "Rewriters/PatternRenamer.hpp"
#include "Rewriters/PcallResultRenamer.hpp"
#include "Rewriters/PropertyRenamer.hpp"
#include "Rewriters/RepeatedGuardMerger.hpp"
#include "Rewriters/RequireRenamer.hpp"
#include "Rewriters/ReverseFieldRenamer.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "Rewriters/ScopeBlockFlattener.hpp"
#include "Rewriters/ScopeBlockIntroducer.hpp"
#include "Rewriters/SelfAssignmentEliminator.hpp"
#include "Rewriters/ShadowRenamer.hpp"
#include "Rewriters/ShortCircuitChainFolder.hpp"
#include "Rewriters/ShortCircuitFolder.hpp"
#include "Rewriters/SingleResultCalls.hpp"
#include "Rewriters/StateMachineReducer.hpp"
#include "Rewriters/TableConstructorRebuilder.hpp"
#include "Rewriters/ValueCaptureKeeper.hpp"
#include "Rewriters/WhileTrueRepeatRewriter.hpp"
#include "Rewriters/WriteOnlyLocalEliminator.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/AstJsonSerializer.hpp"

#include <libassert/assert.hpp>

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <format>
#include <fstream>
#include <functional>
#include <map>
#include <new>
#include <set>
#include <unordered_set>
#include <future>
#include <iostream>
#include <optional>
#include <ostream>
#include <sstream>
#include <unordered_map>

#ifdef _WIN32
#define NOMINMAX
#define WIN32_LEAN_AND_MEAN
#include <process.h>
#include <windows.h>
#else
#include <pthread.h>
#endif

LUAU_FASTFLAG(DebugLuauUserDefinedClasses)
LUAU_FASTFLAG(LuauExportValueSyntax)

// Marks the names several classes of the program share, but for a class kept in a global, so that each is a variable of its own.
static void NameClassesApart(LiftedFunction &root) {
    struct Use {
        LiftedFunction *function;
        LiftedOperand *shape;
    };
    std::map<std::string, std::vector<Use>> named;
    for (std::vector<LiftedFunction *> pending{&root}; !pending.empty();) {
        auto *function = pending.back();
        pending.pop_back();
        for (auto &inner : function->subfunctions)
            pending.push_back(&inner);
        const auto &constants = function->lpDeserialized->constants;
        const auto constantAt = [&](const LiftedOperand &operand) {
            const auto index = static_cast<size_t>(operand.value.imm.k);
            return operand.type == LiftedOperandType::ImmediateConstant && index < constants.size() ? &constants[index] : nullptr;
        };
        std::unordered_set<std::string> stored;
        for (const auto &instruction : function->instructions)
            if (instruction.operation == LiftedOperation::SETGLOBAL && instruction.operands.size() > 1)
                if (const auto *name = constantAt(instruction.operands[1]); name && name->kType == LUA_TSTRING)
                    stored.insert(std::get<std::string>(name->constantData));
        for (auto &instruction : function->instructions) {
            const size_t at = instruction.operation == LiftedOperation::NEWCLASS ? 3 : instruction.operation == LiftedOperation::LOAD ? 1 : SIZE_MAX;
            if (at >= instruction.operands.size())
                continue;
            if (const auto *shape = constantAt(instruction.operands[at]); shape && shape->IsClassShape())
                if (const auto &name = std::get<LuauClassShape>(shape->constantData).className; !name.empty() && !stored.contains(name))
                    named[name].push_back({function, &instruction.operands[at]});
        }
    }
    for (const auto &[name, uses] : named)
        for (size_t number = 0; uses.size() > 1 && number < uses.size(); ++number) {
            auto &constants = uses[number].function->lpDeserialized->constants;
            auto shape = constants[static_cast<size_t>(uses[number].shape->value.imm.k)];
            std::get<LuauClassShape>(shape.constantData).className = std::format("{}{}{}", name, kClassNameMark, number + 1);
            constants.push_back(std::move(shape));
            uses[number].shape->value.imm.k = static_cast<int32_t>(constants.size() - 1);
        }
}

// Private members are unnamed slots: name each once and rewrite its accesses to plain field operations.
static void NamePrivateMembers(DeserializedBytecode &bytecode, Fission::InstructionDecoder *decoder) {
    std::unordered_set<std::string> taken;
    std::vector<LuauClassShape *> shapes;
    for (auto &function : bytecode.functions)
        for (auto &constant : function.constants)
            if (auto *shape = std::get_if<LuauClassShape>(&constant.constantData)) {
                shapes.push_back(shape);
                taken.insert(shape->className);
                taken.insert(shape->propertyNames.begin(), shape->propertyNames.end());
                taken.insert(shape->methodNames.begin(), shape->methodNames.end());
            }
    if (shapes.empty())
        return;

    const auto decode = [&](const LuauInstruction &word) { return LuauInstruction{decoder->DecodeInstruction(word.instruction)}; };
    const auto walk = [&](DeserializedFunction &function, const std::function<void(size_t, const LuauInstruction &)> &visit) {
        for (size_t pc = 0; pc < function.instructions.size();) {
            const auto instruction = decode(function.instructions[pc]);
            visit(pc, instruction);
            pc += static_cast<size_t>((std::max)(1, instruction.GetOpCodeSize()));
        }
    };

    std::map<uint32_t, std::set<std::string>> methodNames;
    for (auto &function : bytecode.functions) {
        std::unordered_map<uint8_t, const DeserializedFunction *> closures;
        walk(function, [&](const size_t pc, const LuauInstruction &instruction) {
            const auto a = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            if (instruction.GetOpCode() == LOP_NEWCLOSURE) {
                const auto child = static_cast<size_t>(LUAU_INSN_D(instruction.instruction));
                closures[a] = child < function.subfunctions.size() ? function.subfunctions[child] : nullptr;
            } else if (instruction.GetOpCode() == LOP_DUPCLOSURE) {
                const auto k = static_cast<size_t>(LUAU_INSN_D(instruction.instruction));
                const auto *proto = k < function.constants.size() ? std::get_if<LuauProto>(&function.constants[k].constantData) : nullptr;
                closures[a] = proto ? *proto : nullptr;
            } else if (instruction.GetOpCode() == LOP_NEWCLASSMEMBER && instruction.GetABCOperand(LuauInstruction::LuauOperand::B) == LCMV_PRIVATE &&
                       pc + 1 < function.instructions.size()) {
                const auto *method = closures[instruction.GetABCOperand(LuauInstruction::LuauOperand::C)];
                methodNames[function.instructions[pc + 1].instruction].insert(method && method->debugName ? *method->debugName : std::string{});
            }
        });
    }

    const auto fresh = [&](std::string name) {
        while (taken.contains(name))
            name += '_';
        taken.insert(name);
        return name;
    };
    std::vector<std::string> fields;
    const auto field = [&](const uint32_t slot) -> const std::string & {
        while (fields.size() <= slot)
            fields.push_back(fresh(std::format("_private{}", fields.size() + 1)));
        return fields[slot];
    };
    std::map<uint32_t, std::string> methods;
    const auto method = [&](const uint32_t slot) -> const std::string & {
        if (const auto known = methods.find(slot); known != methods.end())
            return known->second;
        const auto written = methodNames.find(slot);
        const bool named = written != methodNames.end() && written->second.size() == 1 && Fission::IsValidLuauIdentifier(*written->second.begin());
        return methods[slot] = fresh(named ? *written->second.begin() : std::format("_method{}", slot + 1));
    };
    for (const auto *shape : shapes)
        for (uint32_t slot = 0; slot < shape->numPrivateStaticProps; ++slot)
            method(slot);
    for (auto *shape : shapes)
        for (uint32_t slot = 0; slot < shape->numPrivateInstanceProps; ++slot)
            shape->privatePropertyNames.push_back(field(slot));

    const auto key = [](DeserializedFunction &function, const std::string &name) {
        for (size_t k = 0; k < function.constants.size(); ++k)
            if (const auto *text = std::get_if<LuauString>(&function.constants[k].constantData); text && function.constants[k].kType == LUA_TSTRING && *text == name)
                return static_cast<uint32_t>(k);
        auto &constant = function.constants.emplace_back(LUA_TSTRING);
        constant.constantData = name;
        return static_cast<uint32_t>(function.constants.size() - 1);
    };
    const auto encode = [&](const LuauInstruction &word, const LuauOpcode op) {
        const uint32_t operands = word.instruction & 0x00FFFF00u;
        for (uint32_t raw = 0; raw < 256; ++raw)
            if (LUAU_INSN_OP(decoder->DecodeInstruction(operands | raw)) == op)
                return LuauInstruction{operands | raw};
        throw Fission::DecompilerError("the instruction decoder cannot encode a field access");
    };
    for (auto &function : bytecode.functions)
        walk(function, [&](const size_t pc, const LuauInstruction &instruction) {
            const auto op = instruction.GetOpCode();
            if (pc + 1 >= function.instructions.size())
                return;
            const uint32_t aux = function.instructions[pc + 1].instruction;
            if (op == LOP_GETPRIVATEFIELD || op == LOP_SETPRIVATEFIELD) {
                const bool member = op == LOP_GETPRIVATEFIELD && (aux >> 8 & 1);
                const bool namecall = op == LOP_GETPRIVATEFIELD && (aux >> 9 & 1);
                const auto name = member ? method(aux & 0xFF) : field(aux & 0xFF);
                function.instructions[pc] = encode(function.instructions[pc], op == LOP_SETPRIVATEFIELD ? LOP_SETTABLEKS : namecall ? LOP_NAMECALL : LOP_GETTABLEKS);
                function.instructions[pc + 1].instruction = key(function, name);
            } else if (op == LOP_NEWCLASSMEMBER && instruction.GetABCOperand(LuauInstruction::LuauOperand::B) == LCMV_PRIVATE) {
                function.instructions[pc + 1].instruction = key(function, method(aux));
            }
        });
}

// A vanilla host cannot resolve Roblox globals, so their presence is what separates a Roblox
// program carried in plain bytecode from stock Luau. Used to keep Roblox-only naming off chunks
// like a bare `require` smoke test while still naming real game scripts.
static bool ProgramUsesRobloxGlobals(const LiftedFunction &function) {
    static constexpr std::string_view kGlobals[] = {
        "game",           "workspace",     "Instance",           "Enum",      "CFrame", "Vector3", "Vector2", "Color3",
        "UDim",           "UDim2",         "BrickColor",         "TweenInfo", "Ray",    "Region3", "Rect",    "NumberRange",
        "NumberSequence", "ColorSequence", "PhysicalProperties",
    };
    const auto isRobloxGlobal = [](std::string_view name) {
        return std::ranges::any_of(kGlobals, [name](std::string_view candidate) { return candidate == name; });
    };
    const auto constantName = [](const LiftedFunction &owner, int32_t index) -> std::string_view {
        if (index < 0 || owner.lpDeserialized == nullptr || static_cast<size_t>(index) >= owner.lpDeserialized->constants.size())
            return {};
        const auto &constant = owner.lpDeserialized->constants[index];
        if (constant.kType != LUA_TSTRING)
            return {};
        return std::get<std::string>(constant.constantData);
    };

    for (const auto &instruction : function.instructions) {
        if (instruction.operation == LiftedOperation::GETGLOBAL && instruction.operands.size() >= 2 &&
            instruction.operands[1].type == LiftedOperandType::ImmediateConstant) {
            if (isRobloxGlobal(constantName(function, instruction.operands[1].value.imm.k)))
                return true;
        } else if (
            instruction.operation == LiftedOperation::GETIMPORT && instruction.operands.size() >= 3 &&
            instruction.operands[2].type == LiftedOperandType::ImmediateAux
        ) {
            const auto aux = instruction.operands[2].value.imm.u;
            const int count = static_cast<int>(aux >> 30);
            if (count >= 1 && isRobloxGlobal(constantName(function, static_cast<int>((aux >> 20) & 1023))))
                return true;
        }
    }
    return std::ranges::any_of(function.subfunctions, [&](const LiftedFunction &subfunction) { return ProgramUsesRobloxGlobals(subfunction); });
}

// Whether code here may find something else than the host's own table under a library's name. `_G` holds the globals of a
// vanilla host only.
static bool LibraryMayChange(const Fission::ScopeMap &names, const std::string &library, const bool vanillaHost) {
    using Map = Fission::ScopeMap;
    return names.GlobalsExposed() || (vanillaHost && !names.GlobalIsFixed(library)) ||
           std::ranges::any_of(names.Bindings(), [&](const Map::Binding &binding) { return binding.name == library; }) ||
           std::ranges::any_of(names.Occurrences(), [&](const Map::Occurrence &occurrence) {
               return (occurrence.access != Map::Access::Read || occurrence.use == Map::Use::FieldWrite) && names.NameOf(occurrence) == library;
           });
}

// True when a chunk reaches for Roblox-specific lookup/require contracts. Vanilla hosts treat these
// as implementation-defined, so source-derived names from them must stay off.
static boost::unordered_flat_set<std::string_view> RecordedNames(const DeserializedBytecode &bytecode) {
    boost::unordered_flat_set<std::string_view> names;
    for (const auto &function : bytecode.functions) {
        if (function.debugName)
            names.insert(*function.debugName);
        for (const auto &local : function.locvars)
            names.insert(local.varname);
        names.insert(function.upvalueNames.begin(), function.upvalueNames.end());
    }
    return names;
}

static bool ProgramUsesEnvironmentSensitiveCalls(const DeserializedBytecode &bytecode) {
    static constexpr std::string_view kSensitive[] = {
        "require", "GetService", "FindFirstChild", "WaitForChild", "GetAttribute", "FindFirstAncestor", "GetChildren",
    };
    return std::ranges::any_of(bytecode.stringTable, [](const std::string &value) {
        return std::ranges::any_of(kSensitive, [&](std::string_view candidate) { return value == candidate; });
    });
}

std::string GetIndentation(int indentationLevel) {
    std::string indent(indentationLevel, ' ');
    return indent;
}

std::string FormatIntList(const std::vector<std::uint32_t> &list) {
    if (list.empty())
        return "[]";
    std::stringstream ss;
    ss << "[";
    for (size_t i = 0; i < list.size(); ++i) {
        ss << list[i];
        if (i < list.size() - 1)
            ss << ", ";
    }
    ss << "]";
    return ss.str();
}

void PrintFunctionOntoStream(std::stringstream &stream, int indentationLevel, const AnalyzedFunction &analyzedFunc) {
    LiftedFunction *rawFunc = analyzedFunc.lpLiftedFunction;

    stream << GetIndentation(indentationLevel) << "/* Function Name: '" << rawFunc->name << "' */\n";
    stream << GetIndentation(indentationLevel) << "/* Basic Blocks: " << analyzedFunc.basicBlocks.size() << " */\n";

    // Reverse definitions annotate each instruction with SSA versions and use counts.
    std::unordered_map<const LiftedInstruction *, std::vector<SSARef>> defsByInst;
    for (const auto &[ref, inst] : analyzedFunc.definitionMap)
        defsByInst[inst].push_back(ref);

    for (const auto &block : analyzedFunc.basicBlocks) {
        stream << "\n";
        stream << GetIndentation(indentationLevel + 2) << "BLOCK_" << block.dwBlockId << ":\n";
        stream << GetIndentation(indentationLevel + 4) << "Type: " << BlockTypeToString(block.bType) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Terminator: " << BlockTerminatorToString(block.bTerminator) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Predecessors: " << FormatIntList(block.predecessors) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Successors:   " << FormatIntList(block.successors) << "\n";
        stream << GetIndentation(indentationLevel + 4) << "Code:\n";

        if (block.lpHead == nullptr || block.lpTail == nullptr) {
            stream << GetIndentation(indentationLevel + 6) << "<Empty/Error Block>\n";
            continue;
        }

        LiftedInstruction *currentInst = block.lpHead;
        while (true) {
            stream << GetIndentation(indentationLevel + 6) << "_" << currentInst->instructionIndex << ": " << OperationToString(currentInst->operation) << " ";

            for (std::size_t i = 0; i < currentInst->operands.size(); i++) {
                const auto &operand = currentInst->operands[i];
                switch (operand.type) {
                case LiftedOperandType::Register:
                    stream << "R" << std::to_string(operand.value.reg) << "#" << std::to_string(operand.ssaVersion);
                    break;
                case LiftedOperandType::ImmediateNil:
                    stream << "nil";
                    break;
                case LiftedOperandType::ImmediateInteger:
                    stream << std::format("0x{:X}", static_cast<uint32_t>(operand.value.imm.n));
                    break;
                case LiftedOperandType::ImmediateBool:
                    stream << std::format("{}", operand.value.imm.b ? "true" : "false");
                    break;
                case LiftedOperandType::ImmediateConstant:
                    stream << "K" << std::to_string(operand.value.imm.k);
                    break;
                case LiftedOperandType::ImmediateAux:
                    stream << "AUXV_" << std::to_string(operand.value.imm.u);
                    break;
                default:
                    ASSERT(false, "unhandled mapping of operand to text");
                }
                if (i + 1 != currentInst->operands.size())
                    stream << ", ";
            }

            if (currentInst->instructionRemarks)
                stream << " /* " << *currentInst->instructionRemarks << " */";

            // Single-use definitions expose unexpected spill decisions in diagnostic output.
            if (const auto defIt = defsByInst.find(currentInst); defIt != defsByInst.end() && !defIt->second.empty()) {
                stream << " /* SSA def:";
                for (const auto &ref : defIt->second) {
                    const auto ucIt = analyzedFunc.useCounts.find(ref);
                    const int32_t uses = (ucIt != analyzedFunc.useCounts.end()) ? ucIt->second : 0;
                    stream << " R" << std::to_string(ref.regIndex) << "#" << std::to_string(ref.version) << "(uses=" << uses << ")";
                }
                stream << " */";
            }
            // Include call, SETLIST, and RETURN reads not represented by explicit operands.
            if (const auto iuIt = analyzedFunc.implicitUses.find(currentInst); iuIt != analyzedFunc.implicitUses.end() && !iuIt->second.empty()) {
                stream << " /* implicit-use versions: [";
                for (size_t j = 0; j < iuIt->second.size(); ++j) {
                    stream << iuIt->second[j];
                    if (j + 1 != iuIt->second.size())
                        stream << ", ";
                }
                stream << "] */";
            }

            stream << "\n";

            if (currentInst == block.lpTail)
                break;

            currentInst++;
        }
    }

    if (analyzedFunc.innerFunctions.empty())
        stream << "\n" << GetIndentation(indentationLevel) << "/* There are no nested functions inside of this function. */" << "\n";
    else
        stream << "\n" << GetIndentation(indentationLevel) << "/* Functions inside of Function (size: " << analyzedFunc.innerFunctions.size() << ") */" << "\n";

    for (const auto &subfunction : analyzedFunc.innerFunctions)
        PrintFunctionOntoStream(stream, indentationLevel + 4, subfunction);
}

std::string FormatAnalyzedIR(const AnalyzedFunction &func) {
    std::stringstream sstream;

    sstream << "/* Fission IR Viewer */\n";
    sstream << "/* Created by Fission Contributors */\n";
    sstream << GetIndentation(4) << "/* Program Root (Main Procedure/Prototype/Function) */\n";
    PrintFunctionOntoStream(sstream, 4, func);

    return sstream.str();
}

void writefile(const std::filesystem::path &path, const std::string &content) {
    std::ofstream file(path);

    if (!file.is_open())
        return;

    file << content;
    file.close();
}

std::optional<std::string> readfile(const std::filesystem::path &path, const bool isBinary = false) {
    auto mode = std::ios::ate;
    if (isBinary)
        mode |= std::ios::binary;

    std::ifstream file(path, mode);

    if (!file.is_open())
        return std::nullopt;

    std::streamsize size = file.tellg();

    file.seekg(0, std::ios::beg);

    std::string buffer(size, '\0');

    file.read(&buffer[0], size);
    // Trim after CRLF translation or a short read.
    buffer.resize(static_cast<size_t>(file.gcount()));
    return buffer;
}

static std::string FormatDecompilerOptions(DecompilerFlags flags) {
    std::vector<std::string> enabled;
    if ((flags & DecompilerFlags::PrintIR) == DecompilerFlags::PrintIR)
        enabled.emplace_back("PrintIR");
    if ((flags & DecompilerFlags::WriteIRToFile) == DecompilerFlags::WriteIRToFile)
        enabled.emplace_back("WriteIRToFile");
    if ((flags & DecompilerFlags::GenerateIRGraph) == DecompilerFlags::GenerateIRGraph)
        enabled.emplace_back("GenerateIRGraph");
    if ((flags & DecompilerFlags::GenerateSSAIRGraph) == DecompilerFlags::GenerateSSAIRGraph)
        enabled.emplace_back("GenerateSSAIRGraph");
    if ((flags & DecompilerFlags::PrintTimingBreakdown) == DecompilerFlags::PrintTimingBreakdown)
        enabled.emplace_back("PrintTimingBreakdown");
    if ((flags & DecompilerFlags::InferTypes) == DecompilerFlags::InferTypes)
        enabled.emplace_back("InferTypes");
    if ((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR)
        enabled.emplace_back("OptimizeIR");
    if ((flags & DecompilerFlags::InferRobloxTypes) == DecompilerFlags::InferRobloxTypes)
        enabled.emplace_back("InferRobloxTypes");
    if ((flags & DecompilerFlags::AutoNameVariables) == DecompilerFlags::AutoNameVariables)
        enabled.emplace_back("AutoNameVariables");
    if ((flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments)
        enabled.emplace_back("OmitFissionComments");
    if ((flags & DecompilerFlags::RecoverInline) == DecompilerFlags::RecoverInline)
        enabled.emplace_back("RecoverInline");
    if ((flags & DecompilerFlags::RerollLoops) == DecompilerFlags::RerollLoops)
        enabled.emplace_back("RerollLoops");
    if (enabled.empty())
        return "None";

    std::string result = enabled.front();
    for (size_t i = 1; i < enabled.size(); ++i)
        result += ", " + enabled[i];
    return result;
}

static bool LeavesClosureUnread(const AnalyzedFunction &function) {
    return std::ranges::any_of(
               function.lpLiftedFunction->instructions,
               [&](const LiftedInstruction &instruction) {
                   return (instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE) &&
                          !function.IsConsumedByPhi(instruction.operands[0]) &&
                          function.UseCount({static_cast<uint8_t>(instruction.operands[0].value.reg), instruction.operands[0].ssaVersion}) == 0;
               }
           ) ||
           std::ranges::any_of(function.innerFunctions, LeavesClosureUnread);
}

static void AddDecompilerOptionsToHeader(ASTFunction &ast, DecompilerFlags flags, const bool settledTests) {
    if (ast.statements.empty())
        return;
    auto header = NodeCast<CommentNode>(ast.statements.front());
    if (!header)
        return;
    if ((flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments) {
        // `--no-comments` also drops the banner: it is decompiler metadata, not source, and it costs
        // several lines on every chunk.
        if (header->comment.find("Decompiled with the Fission decompiler") != std::string::npos)
            ast.statements.erase(ast.statements.begin());
        return;
    }
    header->comment += "\n    Decompile Options: " + FormatDecompilerOptions(flags);
    if (settledTests)
        header->comment += "\n    Left out: branches that constants decide. With them, this code cannot be written as Luau source.";
}

static std::optional<bool> EvaluateBooleanConstant(const std::shared_ptr<Expression> &expr) {
    if (auto boolean = AsLiteral<BooleanLiteralNode>(expr))
        return boolean->value;
    if (auto nil = AsLiteral<NilLiteralNode>(expr)) {
        (void)nil;
        return false;
    }
    if (auto unary = NodeCast<UnaryExpressionNode>(expr); unary && unary->op == "not ") {
        auto value = EvaluateBooleanConstant(unary->operand);
        if (value)
            return !*value;
    }
    if (auto binary = NodeCast<BinaryExpressionNode>(expr)) {
        const auto compare = [&](const auto left, const auto right) -> std::optional<bool> {
            if (binary->op == "==")
                return left == right;
            if (binary->op == "~=")
                return left != right;
            if (binary->op == "<")
                return left < right;
            if (binary->op == ">")
                return left > right;
            if (binary->op == "<=")
                return left <= right;
            if (binary->op == ">=")
                return left >= right;
            return std::nullopt;
        };
        if (const auto left = AsLiteral<NumberLiteralNode>(binary->left); left && Fission::IsFiniteDouble(left->value))
            if (const auto right = AsLiteral<NumberLiteralNode>(binary->right); right && Fission::IsFiniteDouble(right->value))
                return compare(left->value, right->value);
        if (const auto left = AsLiteral<IntegerLiteralNode>(binary->left))
            if (const auto right = AsLiteral<IntegerLiteralNode>(binary->right))
                return compare(left->value, right->value);
    }
    return std::nullopt;
}

// Whether the statements declare a name in the block that holds them, which code after them in it can see.
static bool DeclaresInBlock(const std::vector<std::shared_ptr<Statement>> &body) {
    return std::ranges::any_of(body, [](const std::shared_ptr<Statement> &held) {
        const auto *wrapped = NodeAs<ExpressionStatementNode>(held);
        const std::shared_ptr<Statement> statement = wrapped ? std::shared_ptr<Statement>(wrapped->expression) : held;
        if (const auto *block = NodeAs<BlockStatementNode>(statement))
            return !block->bEmitAsDoBlock && DeclaresInBlock(block->body);
        if (const auto *function = NodeAs<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration || function->bExported;
        const auto results = [](const auto *call) { return call && call->bIsLocalDeclaration && !call->rets.empty(); };
        return NodeAs<VariableDeclarationNode>(statement) || results(NodeAs<CallExpressionNode>(statement)) ||
               results(NodeAs<NameCallExpressionNode>(statement));
    });
}

// `endsScope`: nothing after the statements can name what they declare
static void OptimizeStatements(std::vector<std::shared_ptr<Statement>> &stmts, const bool endsScope = true) {
    for (size_t i = 0; i < stmts.size();) {
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmts[i]); fn && fn->lpFunctionBody)
            OptimizeStatements(fn->lpFunctionBody->body);
        const auto *block = NodeAs<BlockStatementNode>(stmts[i]);
        const bool ownScope = !NodeAs<RepeatStatementNode>(stmts[i]) && (!block || block->bEmitAsDoBlock || (endsScope && i + 1 == stmts.size()));
        ForEachChildBlock(stmts[i], [&](std::vector<std::shared_ptr<Statement>> &body) { OptimizeStatements(body, ownScope); });
        if (auto ifStmt = NodeCast<IfStatementNode>(stmts[i])) {
            auto cond = EvaluateBooleanConstant(ifStmt->condition);
            if (cond) {
                const auto arm = *cond ? ifStmt->thenBranch : ifStmt->elseBranch;
                const bool leaves = arm && !arm->body.empty() && (NodeAs<ReturnStatementNode>(arm->body.back()) ||
                                                                  NodeAs<BreakStatementNode>(arm->body.back()) ||
                                                                  NodeAs<ContinueStatementNode>(arm->body.back()));
                const bool last = leaves || (endsScope && i + 1 == stmts.size());
                std::vector<std::shared_ptr<Statement>> replacement;
                if (arm && !last && DeclaresInBlock(arm->body)) {
                    arm->bEmitAsDoBlock = true;
                    replacement.push_back(arm);
                } else if (arm) {
                    replacement = arm->body;
                }
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
                if (leaves)
                    stmts.resize(i);
                stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i), replacement.begin(), replacement.end());
                i += replacement.size();
                continue;
            }
        } else if (auto whileStmt = NodeCast<WhileStatementNode>(stmts[i])) {
            auto cond = EvaluateBooleanConstant(whileStmt->condition);
            if (cond && !*cond) {
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
                continue;
            }
        }
        ++i;
    }
}

static void OptimizeAST(ASTFunction &ast) { OptimizeStatements(ast.statements); }

DecompilationResult
Decompiler::CommonDecompilerEntry(const std::string &bytecode, Fission::InstructionDecoder *decoder, const DecompilerSettings &settings, uint32_t targetBytecodeId,
                                  const Fission::RewriterOptions *rewriterOptions) {
    const DecompilerFlags flags = settings.flags;
    // outlives the stage release below, which frees most of what the decompile allocated
    Fission::NodeArenaScope arena;
    Fission::ScopedThrowingAssertHandler assertGuard;
    Fission::ScopedDecompileBudget budget(m_decompileBudget);
    const bool debugEnabled = (flags & DecompilerFlags::FissionDebugNotes) == DecompilerFlags::FissionDebugNotes;
    m_debugNotes.Reset(debugEnabled);
    controlFlowAnalyzer.SetDebugNotes(debugEnabled ? &m_debugNotes : nullptr);
    controlFlowAnalyzer.ForgetDispatchStates();
    ssaBuilder.SetDebugNotes(debugEnabled ? &m_debugNotes : nullptr);
    astLifter.SetDebugNotes(debugEnabled ? &m_debugNotes : nullptr);
    m_debugNotes.Add(FissionDebugStage::Pipeline, "decompilation started for {} bytecode bytes", bytecode.size());

    struct StageStateRelease {
        ASTLifter &lifter;
        SourceGenerator &generator;
        ~StageStateRelease() {
            lifter.ReleaseRetainedState();
            generator.ReleaseRetainedState();
        }
    } releaseStageState{astLifter, sourceGenerator};

    if (decoder == nullptr) {
        DecompilationResult failure{"", "", "", DecompileResult::FailedToDecompile};
        m_debugNotes.Add(FissionDebugStage::Pipeline, "stopped before deserialization because decoder is null");
        failure.debugNotes = m_debugNotes.Render();
        return failure;
    }

    struct Outcome {
        DecompilationResult result{};
        // it ran to its end and nothing is known to be wrong with it
        bool sound = false;
        // the bytecode does what no compiler has it do, as far as this run looked
        bool malformed = false;
        // no other run would take it
        bool refused = false;
    };
    const auto run = [&](Attempt attempt) {
        Outcome outcome;
        auto &result = outcome.result;
        result.resultCode = DecompileResult::FailedToDecompile;
        try {
            result = CommonDecompilerEntryImpl(bytecode, decoder, attempt, targetBytecodeId, rewriterOptions);
            outcome.sound = TakeContainedLiftFailures() == 0 && !attempt.faulty;
        } catch (const std::exception &error) {
            // A DecompilerError is the safety boundary declining malformed/unsupported input. That is a
            // property of the input, not an internal failure, so hosts can distinguish a clean rejection
            // (HTTP 4xx) from a genuine decompiler fault (HTTP 5xx). Keep the message; the server needs
            // it to tell the client why the input was refused.
            const bool malformedInput = dynamic_cast<const Fission::DecompilerError *>(&error) != nullptr;
            result.resultCode = malformedInput ? DecompileResult::FailedToDeserialize : DecompileResult::FailedToDecompile;
            result.errorMessage = error.what();
            outcome.malformed = malformedInput && result.errorMessage.starts_with("malformed");
            outcome.refused = dynamic_cast<const std::bad_alloc *>(&error) != nullptr;
            m_debugNotes.Add(FissionDebugStage::Pipeline, "aborted: {}", error.what());
#ifndef PRODUCTION_BUILD
            result.decompilationOutput = std::string("--[[ Fission failed to decompile this chunk: ") + error.what() + " ]]";
#endif
        } catch (...) {
            m_debugNotes.Add(FissionDebugStage::Pipeline, "aborted with a non-standard exception");
        }
        result.debugNotes = m_debugNotes.Render();
        return outcome;
    };

    const auto started = std::chrono::steady_clock::now();
    auto outcome = run({settings});
    bool threaded = controlFlowAnalyzer.Threaded();
    // keeps what the second run made when that is an improvement
    const auto runAgain = [&](Attempt attempt) {
        const std::string reason = outcome.result.errorMessage;
        threaded = threaded || controlFlowAnalyzer.Threaded();
        astLifter.ReleaseRetainedState();
        sourceGenerator.ReleaseRetainedState();
        controlFlowAnalyzer.ForgetDispatchStates();
        m_debugNotes.Reset(debugEnabled);
        m_debugNotes.Add(FissionDebugStage::Pipeline, "the first run was set aside: {}", reason);
        auto second = run(std::move(attempt));
        if (second.result.resultCode == DecompileResult::Success && (second.sound || outcome.result.resultCode != DecompileResult::Success))
            outcome = std::move(second);
    };
    const bool deepClosures =
        outcome.result.resultCode != DecompileResult::Success && outcome.result.errorMessage.find("closures unfold into too many copies") != std::string::npos;
    if (deepClosures) {
        // each closure body is written once, with what it captures handed to it
        SetForcedClosureLifting(true);
        struct ResetForced {
            ~ResetForced() { SetForcedClosureLifting(false); }
        } resetForced;
        runAgain({settings});
    }
    const auto mayRunAgain = [&] { return !outcome.sound && !outcome.refused && std::chrono::steady_clock::now() - started < m_decompileBudget; };
    if (mayRunAgain() && outcome.result.resultCode != DecompileResult::Success && !deepClosures) {
        // behind tests that never go one way can stand code that ties the rest into a knot or reads what nothing wrote
        Attempt settled{settings};
        settled.settleTests = true;
        runAgain(std::move(settled));
    }
    if (mayRunAgain() && threaded && outcome.result.resultCode != DecompileResult::Success && !deepClosures) {
        // the states written out in the order they run can share code in ways the dispatcher does not
        Attempt dispatched{settings};
        dispatched.keepDispatchers = true;
        runAgain(std::move(dispatched));
    }
    if (mayRunAgain() && !outcome.malformed && !deepClosures) {
        // Something in the pipeline could not place or print the program: run it on the code as compiled.
        Attempt plain{settings, true};
        plain.settings.flags &= ~(DecompilerFlags::OptimizeIR | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops);
        plain.settings.deepDeadArms = false;
        plain.keepDispatchers = true;
        SetLiftFailuresContained(true);
        struct Uncontained {
            ~Uncontained() { SetLiftFailuresContained(false); }
        } uncontained;
        runAgain(std::move(plain));
    }
    return std::move(outcome.result);
}

struct SourceFault {
    std::string reason;
    // the program is written out right, but is more than the Luau compiler takes at once
    bool tooLarge = false;
};

// A name the printed source gives another meaning than the tree does. A function printed on its own names the locals around it
// without declaring them.
static std::optional<std::string> MisreadName(const Fission::ScopeMap &names, const bool wholeChunk) {
    using Map = Fission::ScopeMap;
    const auto &occurrences = names.Occurrences();
    const auto &bindings = names.Bindings();
    if (!names.HiddenGlobals().empty())
        return std::format("a local hides the global '{}' where it is used", names.NameOf(occurrences[names.HiddenGlobals().front()]));

    std::unordered_set<std::string_view> declared;
    bool reserved = false;
    for (const auto &binding : bindings) {
        declared.insert(binding.name);
        reserved = reserved || binding.name.starts_with(kReservedNamePrefix);
    }
    for (const auto &occurrence : occurrences) {
        const auto &name = names.NameOf(occurrence);
        const bool unbound = wholeChunk && occurrence.binding == Map::kNone && !occurrence.global && occurrence.node;
        if (unbound && occurrence.node->nodeKind == ASTNodeKind::IdentifierExpression && declared.contains(name) && !names.GlobalIsFixed(name))
            return std::format("the local '{}' is used outside its scope", RestoreReservedNames(name));
        if (!reserved)
            continue;
        // `v3` prints the same with and without the prefix
        const auto alike = name.starts_with(kReservedNamePrefix) ? name.substr(kReservedNamePrefix.size()) : std::string{kReservedNamePrefix} + name;
        const uint32_t hiding = names.ResolveAt(alike, occurrence.at);
        if (hiding != Map::kNone && (occurrence.binding == Map::kNone || bindings[occurrence.binding].begin < bindings[hiding].begin))
            return std::format("two variables are named '{}' in one place", RestoreReservedNames(name));
    }
    return std::nullopt;
}

// What is wrong with the printed source, as far as its names and the Luau compiler can tell.
static std::optional<SourceFault>
FindSourceFault(const std::string &source, const SourceGenerator &generator, const Fission::ScopeMap &names, const bool wholeChunk) {
    if (auto misread = MisreadName(names, wholeChunk))
        return SourceFault{std::move(*misread)};
    // a parser without these would refuse correct source
    if ((generator.SawClassSyntax() && !FFlag::DebugLuauUserDefinedClasses) || (generator.SawExportSyntax() && !FFlag::LuauExportValueSyntax))
        return std::nullopt;
    Luau::CompileOptions options{};
    options.optimizationLevel = 1;
    options.debugLevel = 0;
    const std::string compiled = Luau::compile(source, options);
    if (compiled.empty() || compiled.front() != '\0')
        return std::nullopt;
    // `:line: message`
    const size_t position = compiled.find(": ");
    const std::string reason = compiled.substr(position == std::string::npos ? 1 : position + 2);
    if (reason.find("recursion depth") != std::string::npos)
        throw Fission::DecompilerError(std::format("the decompiled source nests deeper than the Luau parser accepts: {}", reason));
    return SourceFault{std::format("the source does not compile: {}", reason), reason.find("xceeded") != std::string::npos};
}

DecompilationResult
Decompiler::CommonDecompilerEntryImpl(const std::string &bytecode, Fission::InstructionDecoder *decoder, Attempt &attempt, uint32_t targetBytecodeId,
                                      const Fission::RewriterOptions *rewriterOptions) {
    const DecompilerSettings &settings = attempt.settings;
    const DecompilerFlags flags = settings.flags;
    DEBUG_ASSERT(decoder != nullptr);
    DecompilationResult res{};
#ifndef PRODUCTION_BUILD
    if (!bytecode.empty() && bytecode.front() == '\0') {
        res.resultCode = DecompileResult::FailedToDeserialize;
        res.errorMessage = "Nothing to decompile, bytecode is a script error: " + bytecode.substr(1);
        m_debugNotes.Add(FissionDebugStage::Pipeline, "compiler input contains an error diagnostic instead of bytecode");
        return res;
    }
#endif
    const auto deserializeStart = std::chrono::steady_clock::now();
    auto deserializedBytecode = deserializer.Deserialize(bytecode);
    const auto deserializeEnd = std::chrono::steady_clock::now();
    if (!deserializedBytecode || deserializedBytecode->functions.empty()) {
        m_debugNotes.Add(FissionDebugStage::Pipeline, "deserializer produced no functions");
        return {"", "", "", DecompileResult::FailedToDeserialize};
    }
    m_debugNotes.Add(FissionDebugStage::Pipeline, "deserialized {} functions", deserializedBytecode->functions.size());

    if (targetBytecodeId != UINT32_MAX) {
        DeserializedFunction *target = nullptr;
        for (auto &function : deserializedBytecode->functions) {
            if (function.bytecodeId == targetBytecodeId) {
                target = &function;
                break;
            }
        }
        if (!target) {
            m_debugNotes.Add(FissionDebugStage::Pipeline, "requested function {} was not present", targetBytecodeId);
            return {"", "", "", DecompileResult::FailedToDeserialize};
        }
        deserializedBytecode->lpMainFunction = target;
    }
    astLifter.SeedAnonymousNames(bytecode, deserializedBytecode->stringTable);
    NamePrivateMembers(*deserializedBytecode, decoder);
    const auto wants = [&](DecompilerFlags flag) { return (flags & flag) == flag; };
    const bool irOutput = !wants(DecompilerFlags::OmitIR) || wants(DecompilerFlags::PrintIR) || wants(DecompilerFlags::WriteIRToFile) ||
                          wants(DecompilerFlags::GenerateIRGraph) || wants(DecompilerFlags::GenerateSSAIRGraph) || wants(DecompilerFlags::CaptureCFGGraph);
    auto bytecodeLifter = BytecodeLifter{decoder, irOutput};
    const auto bytecodeLiftStart = std::chrono::steady_clock::now();
    auto liftedBytecode = bytecodeLifter.LiftDeserializedBytecode(*deserializedBytecode, attempt.recoverApart);
    const auto bytecodeLiftEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(
        FissionDebugStage::Pipeline, "bytecode lift produced {} root instructions and {} nested functions", liftedBytecode.instructions.size(),
        liftedBytecode.subfunctions.size()
    );
    const auto inlineSources = BuildInlineSourceMap(*deserializedBytecode, decoder, liftedBytecode);
    AssignInlineOrigins(liftedBytecode, *inlineSources);
    MarkInlinedCallees(liftedBytecode, *inlineSources);
    const bool recoverInline = (flags & DecompilerFlags::RecoverInline) == DecompilerFlags::RecoverInline;
    if (recoverInline)
        FoldTableFields(liftedBytecode, *inlineSources);

    const auto controlFlowAnalyzeStart = std::chrono::steady_clock::now();
    const auto basicBlockIdentificationStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.SetOptimizing(
        attempt.settleTests || settings.deepDeadArms.value_or((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR)
    );
    controlFlowAnalyzer.SettleTests(attempt.settleTests);
    controlFlowAnalyzer.KeepDispatchers(attempt.keepDispatchers);
    auto controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
    const auto basicBlockIdentificationEnd = std::chrono::steady_clock::now();

    const auto optimizeGraphStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.DeferInlineSelects(recoverInline);
    if (!attempt.plain)
        controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
    const auto optimizeGraphEnd = std::chrono::steady_clock::now();

    // Dead code after an infinite loop must not contribute back-edges or exits to live loops.
    const auto unreachablePruningStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
    const auto unreachablePruningEnd = std::chrono::steady_clock::now();

    const auto identifyLoopStructuresStart = std::chrono::steady_clock::now();
    controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
    const auto identifyLoopStructuresEnd = std::chrono::steady_clock::now();
    const auto controlFlowAnalyzeEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(FissionDebugStage::Pipeline, "CFA retained {} root blocks", controlFlowAnalyzedFunction.basicBlocks.size());

    const auto ssaStart = std::chrono::steady_clock::now();
    ssaBuilder.Build(controlFlowAnalyzedFunction);
    const auto ssaEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(FissionDebugStage::Pipeline, "SSA recorded {} root definitions", controlFlowAnalyzedFunction.definitionMap.size());

    const auto irOptimizationStart = std::chrono::steady_clock::now();
    astLifter.SetHoldsInlinedBodies(LeavesClosureUnread(controlFlowAnalyzedFunction));
    // Recover inlined call sites before any folding: the recovery matches the expanded body against the
    // line table, which constant propagation is free to rewrite.
    // A call recovered inside another inlined body joins that body's region, which the next round recovers.
    for (int round = 0;
         round < settings.inlineRecoveryRounds && recoverInline && RecoverInlinedCalls(controlFlowAnalyzedFunction, *inlineSources, attempt.recoverApart);
         ++round) {
        std::ignore = controlFlowAnalyzer.TakeDeferredInlineSelect();
        controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
        controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
        controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
        controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
        ssaBuilder.Build(controlFlowAnalyzedFunction);
    }
    if (recoverInline && !attempt.recoverApart && LacksCapture(liftedBytecode, *inlineSources)) {
        m_debugNotes.Add(FissionDebugStage::Pipeline, "a rebuilt call reads a value some closures were never given; recovering again");
        attempt.recoverApart = true;
        controlFlowAnalyzer.ForgetDispatchStates();
        return CommonDecompilerEntryImpl(bytecode, decoder, attempt, targetBytecodeId, rewriterOptions);
    }
    const bool jumpsBack = recoverInline && RestoreTableReads(liftedBytecode);
    controlFlowAnalyzer.DeferInlineSelects(false);
    // selects and flag tests deferred for a recovery that never came fold now
    if (controlFlowAnalyzer.TakeDeferredInlineSelect() || jumpsBack) {
        controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
        controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
        controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
        controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
        ssaBuilder.Build(controlFlowAnalyzedFunction);
    }
    // Fold, clean, and re-run the whole control-flow analysis until the graph stops changing. The
    // bounded loop converges instead of trusting a single pass: each constant propagation rewrites
    // instructions and repartitions the graph, which can expose another foldable branch or an empty
    // forwarder. Hosts opt in with OptimizeIR.
    if ((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR) {
        for (int round = 0; round < settings.constantPropagationRounds; ++round) {
            if (!Fission::ConstantPropagation{}.Run(controlFlowAnalyzedFunction).Changed())
                break;
            controlFlowAnalyzedFunction = controlFlowAnalyzer.DetermineBasicBlocks(&liftedBytecode);
            controlFlowAnalyzer.OptimizeGraph(controlFlowAnalyzedFunction);
            controlFlowAnalyzer.PruneUnreachable(controlFlowAnalyzedFunction);
            controlFlowAnalyzer.IdentifyStructures(controlFlowAnalyzedFunction);
            ssaBuilder.Build(controlFlowAnalyzedFunction);
        }
    }
    if (controlFlowAnalyzer.Flattened())
        controlFlowAnalyzer.NoteDispatchStates(controlFlowAnalyzedFunction);
    const auto irOptimizationEnd = std::chrono::steady_clock::now();

    const auto astStart = std::chrono::steady_clock::now();
    NameClassesApart(liftedBytecode);
    astLifter.SetInlineSources(inlineSources);
    const bool deepArms = settings.deepDeadArms.value_or((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR);
    astLifter.SetKeepUnreadLocals(!deepArms);
    auto liftedAST = astLifter.Lift(controlFlowAnalyzedFunction);
    const bool shuffledAllocator = astLifter.HadShuffledRegisters(), optimized = astLifter.Optimized();
    if (auto impls = TakeHoistedClosureImpls(); !impls.empty())
        liftedAST.statements.insert(liftedAST.statements.begin(), impls.begin(), impls.end());
    AddDecompilerOptionsToHeader(liftedAST, flags, attempt.settleTests);
    const size_t statementsBeforeRewrite = liftedAST.statements.size();
    const bool vanillaEnvironment = (flags & DecompilerFlags::VanillaEnvironment) == DecompilerFlags::VanillaEnvironment;
    const bool robloxProgram = !vanillaEnvironment || ProgramUsesRobloxGlobals(liftedBytecode);
    // the rewriters read only the AST, so the IR and SSA go now unless an output below renders them
    if (!irOutput) {
        controlFlowAnalyzedFunction = {};
        liftedBytecode = {};
    }

    const auto astRewriteStart = std::chrono::steady_clock::now();
    struct RewriteStage {
        std::string_view name;
        std::chrono::duration<float> time{};
        int passes = 0;
        std::vector<std::pair<std::string, std::chrono::duration<float>>> slowest;
    };
    std::vector<RewriteStage> rewriteStages;
    std::string_view rewriteStage = "Structure";
    // passes are reported per stage; `name` labels the pass at its call site
    const auto timeRewriter = [&](const char *name, auto &&run) {
        if (settings.RewriterDisabled(name))
            return;
        const auto start = std::chrono::steady_clock::now();
#ifdef FISSION_VERIFY_MENTION_CACHE
        g_verifyPass = name;
#endif
        run();
        if (rewriteStages.empty() || rewriteStages.back().name != rewriteStage)
            rewriteStages.emplace_back().name = rewriteStage;
        const std::chrono::duration<float> took = std::chrono::steady_clock::now() - start;
        rewriteStages.back().time += took;
        ++rewriteStages.back().passes;
        if (took >= std::chrono::milliseconds(1))
            rewriteStages.back().slowest.emplace_back(name, took);
    };
    auto runRewriterExtensions = [&](Fission::RewriterPhase phase) {
        if (!rewriterOptions)
            return;
        for (const auto &extension : rewriterOptions->extensions) {
            if (!extension || extension->Phase() != phase || (extension->RobloxOnly() && !robloxProgram))
                continue;
            const std::string name(extension->Name());
            timeRewriter(name.c_str(), [&] { extension->Rewrite(liftedAST.statements); });
        }
    };
    runRewriterExtensions(Fission::RewriterPhase::BeforeNaming);
    timeRewriter("Inline Region Marker", [&] { InlineRegionMarker{inlineSources}.Run(liftedAST.statements); });
    timeRewriter("Short-Circuit Chain Folder", [&] { ShortCircuitChainFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    timeRewriter("Guarded Arm Opener", [&] { GuardedArmOpener{}.Run(liftedAST.statements); });
    // Hoisting must run while names still identify registers and before later passes reshape scopes.
    timeRewriter("Declaration Hoister 1", [&] { DeclarationHoister{}.Run(liftedAST.statements); });
    timeRewriter("Pcall Result Renamer", [&] { PcallResultRenamer{}.Run(liftedAST.statements); });
    // an allocator that moves registers around re-tests a condition to split one arm in pieces
    if (shuffledAllocator)
        timeRewriter("Repeated Guard Merger", [&] { RepeatedGuardMerger{}.Run(liftedAST.statements); });
    // Fuse single-use generated temporaries before the short-circuit passes look for value diamonds.
    timeRewriter("Local Fusion", [&] { LocalFusion{shuffledAllocator}.Run(liftedAST.statements); });

    timeRewriter("Short-Circuit Folder", [&] { ShortCircuitFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    // a value a test chooses leaves the constructor around it written out, and that the value the constructor is part of
    const auto nestConstructors = [&] {
        for (int round = 0; round < 16; ++round) {
            TableConstructorRebuilder constructors{true};
            timeRewriter("Nested Constructor Rebuilder", [&] { constructors.Run(liftedAST.statements); });
            if (!constructors.Changed())
                break;
            timeRewriter("Local Fusion", [&] { LocalFusion{shuffledAllocator}.Run(liftedAST.statements); });
            timeRewriter("Short-Circuit Folder", [&] { ShortCircuitFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
        }
    };
    nestConstructors();
    // Conditions feed the loop and branch shape decisions below, so normalize them first.
    timeRewriter("Condition Folder", [&] { ConditionFolder{}.Run(liftedAST.statements); });
    // unoptimized code keeps its jumps
    timeRewriter("While-True Repeat Rewriter", [&] { WhileTrueRepeatRewriter{}.Run(liftedAST.statements); });
    // Method reconstruction must precede dead-local elimination.
    timeRewriter("Class Method Rewriter", [&] { ClassMethodRewriter{}.Run(liftedAST.statements); });
    timeRewriter("Declaration Hoister 2", [&] { DeclarationHoister{}.Run(liftedAST.statements); });
    timeRewriter("Value Capture Keeper", [&] { ValueCaptureKeeper{}.Run(liftedAST.statements); });
    // Hoister 2 promotes a reused register's first assignment back into a declaration; fuse that
    // binding into its immediate consumer so register recycling does not leave `v = expr` steps.
    timeRewriter("Local Fusion 2", [&] { LocalFusion{shuffledAllocator}.Run(liftedAST.statements); });
    timeRewriter("Dead Local Eliminator 1", [&] { DeadLocalEliminator{}.Run(liftedAST.statements); });
    timeRewriter("Self-Assignment Eliminator", [&] { SelfAssignmentEliminator{}.Run(liftedAST.statements); });
    timeRewriter("If-Chain Simplifier", [&] { IfChainSimplifier{}.Run(liftedAST.statements); });
    // The if-chain pass flattens `if c then break else rest end` into a leading guard, so loop guards
    // are only foldable once it has run. The earlier run normalizes conditions for its branch decisions.
    timeRewriter("Condition Folder 2", [&] { ConditionFolder{}.Run(liftedAST.statements); });
    // Roblox-only naming: plain Luau has no `game:GetService`/`FindFirstChild`/attributes/properties
    // contract, and a `require` result has no path-derived script name there. A host that runs vanilla
    // programs asks for that with VanillaEnvironment; otherwise these renamers still apply (a vanilla
    // encoder can carry a Roblox program, and embedded hosts may rely on the names). A Roblox program
    // in plain bytecode still has Roblox globals, so it keeps the source-derived names.
    rewriteStage = "Naming";
    const RecordedNameRestorer recordedNames{RecordedNames(*deserializedBytecode)};
    std::unordered_map<std::string, std::string> splitNames;
    timeRewriter("Redeclaration Splitter", [&] { splitNames = ScopeAwareRenamer::SplitRedeclaredRegisterNames(liftedAST.statements); });
    timeRewriter("Loop Variable Renamer", [&] { LoopVariableRenamer{&splitNames}.Run(liftedAST.statements); });
    timeRewriter("Name Inference", [&] {
        std::vector<ScopeAwareRenamer::Pass> passes;
        if (robloxProgram) {
            passes.push_back({ChildLookupRenamer::Detect});
            passes.push_back({RequireRenamer::Detect});
            passes.push_back({AttributeRenamer::Detect, true});
            passes.push_back({GetterRenamer::Detect});
            passes.push_back({PropertyRenamer::Detect});
            passes.push_back({NameFieldRenamer::Detect});
        } else if (!ProgramUsesEnvironmentSensitiveCalls(*deserializedBytecode)) {
            // Plain-Luau module imports (`import("modules/Foo")`) and field reads are ordinary table
            // access, not the Roblox require/child-lookup contract.
            passes.push_back({RequireRenamer::Detect});
            passes.push_back({GetterRenamer::Detect});
            passes.push_back({PropertyRenamer::Detect});
            passes.push_back({NameFieldRenamer::Detect});
        }
        passes.push_back({PatternRenamer::For(liftedAST.statements), true});
        passes.push_back({ConstructorResultRenamer::Detect});
        passes.push_back({LengthCountRenamer::Detect});
        // Assignment-based naming is weakest and runs after source-based naming; a field or global still names a
        // local better than its value's kind.
        passes.push_back({ReverseFieldRenamer::Detect});
        passes.push_back({ReverseFieldRenamer::DetectParameters, true});
        passes.push_back({GlobalAssignmentRenamer::Detect});
        passes.push_back({ConstructorResultRenamer::DetectPlainValues});
        PatternRenamer::NameComparators(liftedAST.statements);
        if (robloxProgram)
            PatternRenamer::NameEventHandlers(liftedAST.statements);
        ScopeAwareRenamer::Run(liftedAST.statements, passes, [&](const std::string_view name) { return recordedNames.Spells(name); });
    });
    timeRewriter("Call Name Propagation", [&] {
        PatternRenamer::PropagateCallNames(liftedAST.statements);
        PatternRenamer::NameFromUses(liftedAST.statements);
    });
    ScopeAwareRenamer::RestoreSplitNames(liftedAST.statements, splitNames);
    runRewriterExtensions(Fission::RewriterPhase::AfterNaming);
    // Fold branch assignments before scope blocks separate declarations from their diamonds.
    rewriteStage = "Value Folding";
    timeRewriter("Early Exit Flag Folder", [&] { EarlyExitFlagFolder{}.Run(liftedAST.statements); });
    timeRewriter("If-Expression Folder", [&] { IfExpressionFolder{}.Run(liftedAST.statements); });
    // Value diamonds only become plain assignments after the if-expression fold, so the and-chain
    // terminal shape is complete here; dead-local elimination below then drops the emptied bindings.
    timeRewriter("Guarded Value Folder", [&] { GuardedValueFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    timeRewriter("And-Chain Folder", [&] { AndChainFolder{}.Run(liftedAST.statements); });
    timeRewriter("If-Expression Folder 2", [&] { IfExpressionFolder{}.Run(liftedAST.statements); });
    timeRewriter("Guarded Value Folder 2", [&] {
        GuardedValueFolder values{inlineSources->constantOperands};
        values.Run(liftedAST.statements);
        if (values.Changed())
            IfExpressionFolder{}.Run(liftedAST.statements);
    });
    timeRewriter("Write-Only Local Eliminator", [&] { WriteOnlyLocalEliminator{}.Run(liftedAST.statements); });
    if (deepArms)
        timeRewriter("Bool Store Folder", [&] { BoolStoreFolder{}.Run(liftedAST.statements); });
    // junk loops and dispatchers go from an obfuscated program whether or not its unrolled loops are wanted back
    const bool allowLoopFolding = deepArms || (flags & DecompilerFlags::RerollLoops) == DecompilerFlags::RerollLoops;
    timeRewriter("Const Literal Folder", [&] {
        if (allowLoopFolding)
            ConstLiteralFolder{deepArms}.Run(liftedAST.statements);
    });
    // each takes away what keeps the others from telling junk
    if (deepArms)
        timeRewriter("Junk Removal", [&] {
            DeadStoreEliminator::RetainUnreadTables(liftedAST.statements);
            DeadStoreEliminator{}.Run(liftedAST.statements);
            if (KnownLoopCleaner{false}.Run(liftedAST.statements))
                DeadStoreEliminator{}.Run(liftedAST.statements);
        });
    timeRewriter("Dead Arm Pruner", [&] { DeadArmPruner{deepArms, deepArms}.Run(liftedAST.statements); });
    if (deepArms)
        timeRewriter("Dead Store Eliminator", [&] { DeadStoreEliminator{}.Run(liftedAST.statements); });
    // ordinary code keeps the loops its author wrote
    bool ranLoops = false;
    if (deepArms)
        timeRewriter("Known Loop Cleaner", [&] { ranLoops = KnownLoopCleaner{}.Run(liftedAST.statements); });
    // a dispatcher run out leaves its states' junk in straight code
    if (ranLoops)
        timeRewriter("Junk Removal 2", [&] {
            DeadStoreEliminator{}.Run(liftedAST.statements);
            DeadArmPruner{true, true}.Run(liftedAST.statements);
            DeadStoreEliminator{}.Run(liftedAST.statements);
        });
    if (deepArms)
        timeRewriter("State Machine Reducer", [&] { StateMachineReducer{}.Run(liftedAST.statements); });
    if (controlFlowAnalyzer.Flattened())
        timeRewriter("Exit Flag Folder", [&] { ExitFlagFolder{}.Run(liftedAST.statements); });
    if (deepArms)
        timeRewriter("Implied Test Folder", [&] { ImpliedTestFolder{true}.Run(liftedAST.statements); });
    timeRewriter("Write-Only Local Eliminator 2", [&] { WriteOnlyLocalEliminator{deepArms}.Run(liftedAST.statements); });
    timeRewriter("Dead Local Eliminator 2", [&] { DeadLocalEliminator{}.Run(liftedAST.statements); });
    timeRewriter("While-True Repeat Rewriter 2", [&] { WhileTrueRepeatRewriter{}.Run(liftedAST.statements); });

    // Export folding reads the module's statements in their unwrapped shape, so it has to run before
    // scope blocks split them apart.
    if (deserializedBytecode->lpMainFunction->flags & LPF_USES_EXPORT)
        ExportDeclarationRewriter::Run(liftedAST.statements);
    // a constructor around a value folded since is whole now; a scope block would part it
    nestConstructors();
    // Scope blocks run last against final statement lifetimes.
    rewriteStage = "Scoping";
    // optimized code reuses a register without a scope ending
    if (!optimized)
        timeRewriter("Scope Block Introducer", [&] { ScopeBlockIntroducer{}.Run(liftedAST.statements); });
    timeRewriter("Declaration Hoister 3", [&] { DeclarationHoister{}.Run(liftedAST.statements); });
    // Hoister 3 promotes loop/branch writes into declarations; fuse those bindings into the
    // expression that consumes them before the block structure is finalized.
    timeRewriter("Local Fusion 3", [&] { LocalFusion{shuffledAllocator}.Run(liftedAST.statements); });
    // arms that took a temporary apart are single stores now
    timeRewriter("Guarded Value Folder 3", [&] { GuardedValueFolder{inlineSources->constantOperands}.Run(liftedAST.statements); });
    timeRewriter("Scope Block Flattener", [&] {
        ScopeBlockFlattener{}.Run(liftedAST.statements, (flags & DecompilerFlags::OmitFissionComments) == static_cast<DecompilerFlags>(0));
    });
    timeRewriter("If-Expression To Logical", [&] { IfExpressionToLogical{}.Run(liftedAST.statements, allowLoopFolding); });
    timeRewriter("Leading Declaration Sink", [&] { LeadingDeclarationSink{}.Run(liftedAST.statements); });
    // Rebuild constructors the lifter split into an empty table plus field stores; consecutive
    // stores into a fresh table preserve evaluation order and enable the compiler's table template.
    timeRewriter("Table Constructor Rebuilder", [&] { TableConstructorRebuilder{}.Run(liftedAST.statements); });
    // Sinking materializes declarations at their first use; a single-use one is still an inline
    // expression and fusing it removes a temporary the reference source never had. Several passes
    // are needed because one fuse makes the next declaration adjacent to its reader.
    for (int pass = 0; pass < 2; ++pass)
        timeRewriter("Local Fusion 4", [&] { LocalFusion{shuffledAllocator}.Run(liftedAST.statements); });
    // fusing a split binding's reads leaves the hoisted declaration unread
    if (shuffledAllocator)
        timeRewriter("Dead Local Eliminator 3", [&] { DeadLocalEliminator{}.Run(liftedAST.statements); });
    // A bare prologue local whose uses are dominated by one write in disjoint branches becomes a
    // per-branch declaration, removing the entry LOADNIL without sharing a value across branches.
    timeRewriter("Local Declaration Splitter", [&] { LocalDeclarationSplitter{}.Run(liftedAST.statements); });
    // Scoped mention resolution can leave a bare declaration above the write that initializes it;
    // sink those so the binding sits at its first use instead of shifting register first-use order.
    timeRewriter("Leading Declaration Sink (late)", [&] { LeadingDeclarationSink{}.Run(liftedAST.statements); });
    if (deepArms) {
        timeRewriter("Dead Store Eliminator 2", [&] { DeadStoreEliminator{}.Run(liftedAST.statements); });
        timeRewriter("Known Loop Cleaner 2", [&] { KnownLoopCleaner{}.Run(liftedAST.statements); });
        timeRewriter("Counter Loop Folder", [&] { CounterLoopFolder{}.Run(liftedAST.statements); });
    }
    timeRewriter("Loop Variable Write Folder", [&] { LoopVariableWriteFolder{}.Run(liftedAST.statements); });
    if ((flags & DecompilerFlags::RerollLoops) == DecompilerFlags::RerollLoops)
        timeRewriter("Loop Reroller", [&] { LoopReroller{}.Run(liftedAST.statements); });
    if (deepArms)
        timeRewriter("Known Loop Cleaner 3", [&] { KnownLoopCleaner{}.Run(liftedAST.statements); });
    timeRewriter("Deep Chain Splitter", [&] { DeepChainSplitter{}.Run(liftedAST.statements); });
    timeRewriter("Long If-Chain Splitter", [&] { LongIfChainSplitter{}.Run(liftedAST.statements); });
    timeRewriter("Long Condition Splitter", [&] { LongConditionSplitter{}.Run(liftedAST.statements); });
    if (deepArms)
        timeRewriter("Known Loop Cleaner 4", [&] { KnownLoopCleaner{}.Run(liftedAST.statements); });
    timeRewriter("If-Expression To Logical 2", [&] { if (allowLoopFolding) IfExpressionToLogical{}.Run(liftedAST.statements, true); });
    timeRewriter("Branch Shaper", [&] { BranchShaper{}.Run(liftedAST.statements); });
    timeRewriter("Conjunction Speller", [&] { ConjunctionSpeller{}.Run(liftedAST.statements); });
    const auto astRewriteEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(
        FissionDebugStage::Pipeline, "AST rewrites changed root statement count from {} to {}", statementsBeforeRewrite, liftedAST.statements.size()
    );

    if ((flags & DecompilerFlags::OptimizeIR) == DecompilerFlags::OptimizeIR)
        OptimizeAST(liftedAST);

    const auto typeInferenceStart = std::chrono::steady_clock::now();
    if ((flags & DecompilerFlags::InferTypes) == DecompilerFlags::InferTypes)
        TypeInferer::Infer(liftedAST, std::ranges::any_of(deserializedBytecode->functions, [](DeserializedFunction &function) {
                               for (int32_t parameter = 0; parameter < function.numparams; ++parameter)
                                   if (const auto type = Deserializer::TryGetTypeName(&function, static_cast<uint8_t>(parameter)); type && *type != "any")
                                       return true;
                               return false;
                           }));
    const auto typeInferenceEnd = std::chrono::steady_clock::now();

    const auto robloxPropagationStart = std::chrono::steady_clock::now();
    const auto inferRobloxTypes = (flags & DecompilerFlags::InferRobloxTypes) == DecompilerFlags::InferRobloxTypes;
    const auto autoNameVariables = (flags & DecompilerFlags::AutoNameVariables) == DecompilerFlags::AutoNameVariables;
    // Roblox type names and call-derived local names (RunService, Humanoid, ...) do not exist in a
    // plain-Luau host; the server signals that with VanillaEnvironment, except for programs that
    // actually use Roblox globals.
    if (robloxProgram && (inferRobloxTypes || autoNameVariables))
        RobloxTypeInferer{}.Infer(liftedAST, inferRobloxTypes, autoNameVariables, recordedNames);
    // Type annotations are attached above, so parameter types are readable here.
    rewriteStage = "Final Naming";
    timeRewriter("Parameter Renamer", [&] { ParameterRenamer{}.Run(liftedAST.statements); });
    // Parameter/local renames above can introduce a shadow of an enclosing binding; fix those last so
    // the emitted names are safe against hostile or heuristic collisions.
    timeRewriter("Shadow Renamer", [&] { ShadowRenamer{}.Run(liftedAST.statements); });
    // Parameter/type naming can materialize a bare declaration that did not exist at the earlier
    // split stage; split those too, then repair any shadow the new per-branch locals introduced.
    timeRewriter("Local Declaration Splitter (late)", [&] { LocalDeclarationSplitter{}.Run(liftedAST.statements); });
    timeRewriter("Shadow Renamer (late)", [&] { ShadowRenamer{}.Run(liftedAST.statements); });
    timeRewriter("Recorded Name Restorer", [&] { recordedNames.Run(liftedAST.statements); });
    timeRewriter("Parameter Alias Eliminator", [&] { if (allowLoopFolding) ParameterAliasEliminator{}.Run(liftedAST.statements); });
    ScopeAwareRenamer::PruneStaleRenameComments(liftedAST.statements);
    if (shuffledAllocator)
        timeRewriter("Dead Local Eliminator 4", [&] { DeadLocalEliminator{}.Run(liftedAST.statements); });
    ConstLocalMarker{}.Run(liftedAST.statements);
    timeRewriter("Multiple Assignment Folder", [&] { MultipleAssignmentFolder{}.Run(liftedAST.statements); });
    timeRewriter("Commuted Number Guard", [&] { CommutedNumberGuard{}.Run(liftedAST.statements); });
    timeRewriter("Folded Power Guard", [&] { FoldedPowerGuard::Run(liftedAST.statements); });
    const auto robloxPropagationEnd = std::chrono::steady_clock::now();

    runRewriterExtensions(Fission::RewriterPhase::Final);
    // an unread local left in place for its possible metamethod gets a note saying why
    if ((flags & DecompilerFlags::OmitFissionComments) == static_cast<DecompilerFlags>(0))
        DeadLocalEliminator{true}.Run(liftedAST.statements);
    if (inlineSources)
        InlineRegionMarker{inlineSources}.NoteRecovered(liftedAST.statements);

    Fission::ScopeMap names{liftedAST.statements};
    ClassNameRestorer::Run(names, liftedAST.statements);
    const auto recorded = [&](const std::string &name) { return recordedNames.Spells(name); };
    ScopeAwareRenamer::NumberParameters(names, recorded);
    ScopeAwareRenamer::NumberLocals(names, recorded);
    SingleResultCalls{names}.Run(liftedAST.statements);
    LocalLimiter{names}.Run(liftedAST.statements);
    RootNode root{liftedAST.statements};
    const bool vanillaHost = dynamic_cast<Fission::RobloxClientDecoder *>(decoder) == nullptr;

    sourceGenerator.bOmitInformationalComments = (flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments;
    sourceGenerator.vectorConstructor = vanillaHost ? "vector.create" : "Vector3.new";
    sourceGenerator.m_bNamesMathConstants = !LibraryMayChange(names, "math", vanillaHost);
    const auto sgenStart = std::chrono::steady_clock::now();
    auto generator = sourceGenerator.GenerateSource(&root);
    if (sourceGenerator.SawVectorConstant()) {
        const std::string constructorRoot = sourceGenerator.vectorConstructor.substr(0, sourceGenerator.vectorConstructor.find('.'));
        // The alias protects against user code rebinding the constructor table; output asked for without comments goes without it
        // where nothing can have.
        const bool minimalChunk = (flags & DecompilerFlags::OmitFissionComments) == DecompilerFlags::OmitFissionComments;
        if (!minimalChunk || LibraryMayChange(names, constructorRoot, vanillaHost)) {
            std::string alias = "__fissionVectorCtor";
            while (generator.find(alias) != std::string::npos)
                alias += '_';
            generator = sourceGenerator.GenerateSource(&root, std::move(alias));
        }
    }
    const auto sgenEnd = std::chrono::steady_clock::now();
    m_debugNotes.Add(FissionDebugStage::Pipeline, "source generation emitted {} bytes", generator.size());

    const auto printIR = (flags & DecompilerFlags::PrintIR) == DecompilerFlags::PrintIR;
    if (printIR) // debug echo only; unconditional writes to std::cout race across threads and spam embedders
        std::cout << "generated source code:\n" << generator << '\n';

    const auto writeIR = (flags & DecompilerFlags::WriteIRToFile) == DecompilerFlags::WriteIRToFile;
    const auto omitIR = (flags & DecompilerFlags::OmitIR) == DecompilerFlags::OmitIR;
    auto formattedIR = !omitIR || printIR || writeIR ? FormatAnalyzedIR(controlFlowAnalyzedFunction) : std::string{};
    if (printIR || writeIR) {
        if (writeIR)
            writefile(std::filesystem::path{"ir_out.txt"}, formattedIR);
    }

    const auto generateIRGraph = (flags & DecompilerFlags::GenerateIRGraph) == DecompilerFlags::GenerateIRGraph;
    const auto generateSSAGraph = (flags & DecompilerFlags::GenerateSSAIRGraph) == DecompilerFlags::GenerateSSAIRGraph;
    if (generateIRGraph || generateSSAGraph) {
        const auto dotGraph = visualizer.GenerateDotGraph(
            controlFlowAnalyzedFunction, generateIRGraph && generateSSAGraph ? GraphContent::Both
                                         : generateIRGraph == true           ? GraphContent::IROnly
                                                                             : GraphContent::SSAOnly
        );

        writefile("cfg.dot", dotGraph);
    }

    // Capture requested server artifacts without file I/O.
    if ((flags & DecompilerFlags::CaptureCFGGraph) == DecompilerFlags::CaptureCFGGraph) {
        const bool includeSSA = (flags & DecompilerFlags::FissionDebugNotes) == DecompilerFlags::FissionDebugNotes;
        res.cfgGraph = GraphVisualizer::GenerateDotGraph(controlFlowAnalyzedFunction, includeSSA ? GraphContent::SSAOnly : GraphContent::IROnly);
    }

    if ((flags & DecompilerFlags::CaptureAST) == DecompilerFlags::CaptureAST) {
        AstJsonSerializer astSerializer{};
        res.astJson = astSerializer.Serialize(&root);
    }

    if ((flags & DecompilerFlags::PrintTimingBreakdown) == DecompilerFlags::PrintTimingBreakdown) {
        std::string rewriterTimings;
        for (auto &stage : rewriteStages) {
            rewriterTimings += std::format("\t\t{}: {} ({} passes)\n", stage.name, stage.time, stage.passes);
            std::ranges::sort(stage.slowest, std::greater{}, &std::pair<std::string, std::chrono::duration<float>>::second);
            for (const auto &[pass, took] : stage.slowest)
                rewriterTimings += std::format("\t\t\t{}: {}\n", pass, took);
        }
        res.timingStatistics = std::format(
            "Decompilation Breakdown:\n\t"
            "Deserializing Bytecode: {}\n\t"
            "Lifting into IR: {}\n\t"
            "Control Flow Analysis: {}\n\t"
            "\tDetermining Basic Blocks: {}\n\t"
            "\tGraph Optimization: {}\n\t"
            "\tBlock Pruning: {}\n\t"
            "\tStructure Identification: {}\n\t"
            "IR -> SSA Form: {}\n\t"
            "IR (SSA) -> AST: {}\n\t"
            "AST Rewriting: {}\n{}\t"
            "AST -> Source Code: {}\n\t"
            "IR Optimization: {}\n\t"
            "Type Propagation: {}\n\t"
            "Roblox TypeName/Name Propagation: {}",
            std::chrono::duration<float>(deserializeEnd - deserializeStart), std::chrono::duration<float>(bytecodeLiftEnd - bytecodeLiftStart),
            std::chrono::duration<float>(controlFlowAnalyzeEnd - controlFlowAnalyzeStart),
            std::chrono::duration<float>(basicBlockIdentificationEnd - basicBlockIdentificationStart),
            std::chrono::duration<float>(optimizeGraphEnd - optimizeGraphStart), std::chrono::duration<float>(unreachablePruningEnd - unreachablePruningStart),
            std::chrono::duration<float>(identifyLoopStructuresEnd - identifyLoopStructuresStart), std::chrono::duration<float>(ssaEnd - ssaStart),
            std::chrono::duration<float>(astRewriteStart - astStart), std::chrono::duration<float>(astRewriteEnd - astRewriteStart), rewriterTimings,
            std::chrono::duration<float>(sgenEnd - sgenStart), std::chrono::duration<float>(irOptimizationEnd - irOptimizationStart),
            std::chrono::duration<float>(typeInferenceEnd - typeInferenceStart), std::chrono::duration<float>(robloxPropagationEnd - robloxPropagationStart)
        );
    }

    res.irOutput = std::move(formattedIR);
    if (auto fault = FindSourceFault(generator, sourceGenerator, names, targetBytecodeId == UINT32_MAX)) {
        std::ranges::replace_if(fault->reason, [](const unsigned char c) { return c < 0x20 || c >= 0x7f; }, ' ');
        m_debugNotes.Add(FissionDebugStage::Pipeline, "the generated source is wrong: {}", fault->reason);
        generator.insert(0, std::format("-- Fission: {}\n", fault->reason));
        attempt.faulty = !fault->tooLarge;
        res.errorMessage = std::move(fault->reason);
    }
    // a hot comment only counts ahead of the first token
    if (deserializedBytecode->lpMainFunction->flags & LPF_NATIVE_MODULE)
        generator.insert(0, "--!native\n");
    res.resultCode = DecompileResult::Success;
    res.decompilationOutput = std::move(generator);
    return res;
}

namespace {
    // Luau's parser recurses once per nesting level with large (especially debug) frames, so a few
    // hundred nested constructors overflow the calling thread before Luau's own recursion limit can
    // fire. Compile on a dedicated thread with room to spare; the decompile below keeps running on
    // the caller's stack, so a decompiler-side overflow still surfaces instead of hiding behind this
    // bigger one.
    constexpr size_t kLuauCompileStackSize = 8u * 1024u * 1024u;

    struct CompileArgs {
        const std::string *source;
        const Luau::CompileOptions *options;
        std::promise<std::string> *done;
    };

    void RunLuauCompile(CompileArgs *args) {
        try {
            args->done->set_value(Luau::compile(*args->source, *args->options));
        } catch (...) {
            args->done->set_exception(std::current_exception());
        }
    }

#ifdef _WIN32
    unsigned __stdcall CompileThreadMain(void *param) {
        RunLuauCompile(static_cast<CompileArgs *>(param));
        return 0;
    }
#else
    void *CompileThreadMain(void *param) {
        RunLuauCompile(static_cast<CompileArgs *>(param));
        return nullptr;
    }
#endif

    std::string CompileOnLargeStack(const std::string &source, const Luau::CompileOptions &options) {
        std::promise<std::string> done;
        CompileArgs args{&source, &options, &done};
        std::future<std::string> result = done.get_future();
#ifdef _WIN32
        // _beginthreadex (not CreateThread) so the CRT the parser allocates with is per-thread ready.
        const uintptr_t thread = _beginthreadex(nullptr, static_cast<unsigned>(kLuauCompileStackSize), &CompileThreadMain, &args, 0, nullptr);
        if (thread == 0)
            return Luau::compile(source, options); // same as before when no thread is available
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-reinterpret-cast): Win32 thread APIs traffic in HANDLE.
        auto handle = reinterpret_cast<HANDLE>(thread);
        WaitForSingleObject(handle, INFINITE);
        CloseHandle(handle);
#else
        pthread_attr_t attr{};
        pthread_t thread{};
        bool created = pthread_attr_init(&attr) == 0;
        if (created) {
            created = pthread_attr_setstacksize(&attr, kLuauCompileStackSize) == 0 && pthread_create(&thread, &attr, &CompileThreadMain, &args) == 0;
            pthread_attr_destroy(&attr);
        }
        if (!created)
            return Luau::compile(source, options); // same as before when no thread is available
        pthread_join(thread, nullptr);
#endif
        return result.get(); // rethrows a compile failure on the caller thread
    }
    // Deeply nested ASTs recurse through every rewriter, one frame per nesting level. A branch-heavy
    // program (hundreds of nested `if`s, long `and` chains) overflows the caller's 1 MB stack, so the
    // pipeline runs on a dedicated thread with room to spare; the time budget arms itself there.
    constexpr size_t kDecompileStackSize = 32u * 1024u * 1024u;

    struct DecompileTask {
        std::function<void()> run;
    };

#ifdef _WIN32
    unsigned __stdcall DecompileThreadMain(void *param) {
        static_cast<DecompileTask *>(param)->run();
        return 0;
    }
#else
    void *DecompileThreadMain(void *param) {
        static_cast<DecompileTask *>(param)->run();
        return nullptr;
    }
#endif

    void RunOnLargeStack(size_t stackSize, const std::function<void()> &run) {
        DecompileTask task{run};
#ifdef _WIN32
        const uintptr_t thread = _beginthreadex(nullptr, static_cast<unsigned>(stackSize), &DecompileThreadMain, &task, 0, nullptr);
        if (thread == 0) {
            run(); // same as before when no thread is available
            return;
        }
        // NOLINTNEXTLINE(cppcoreguidelines-pro-type-reinterpret-cast): Win32 thread APIs traffic in HANDLE.
        auto handle = reinterpret_cast<HANDLE>(thread);
        WaitForSingleObject(handle, INFINITE);
        CloseHandle(handle);
#else
        pthread_attr_t attr{};
        pthread_t thread{};
        bool created = pthread_attr_init(&attr) == 0;
        if (created) {
            created = pthread_attr_setstacksize(&attr, stackSize) == 0 && pthread_create(&thread, &attr, &DecompileThreadMain, &task) == 0;
            pthread_attr_destroy(&attr);
        }
        if (!created) {
            run(); // same as before when no thread is available
            return;
        }
        pthread_join(thread, nullptr);
#endif
    }
} // namespace

DecompilationResult Decompiler::CommonDecompilerEntryOnLargeStack(
    const std::string &bytecode, Fission::InstructionDecoder *decoder, const DecompilerSettings &settings, uint32_t targetBytecodeId,
    const Fission::RewriterOptions *rewriterOptions
) {
    DecompilationResult result{};
    std::exception_ptr failure;
    RunOnLargeStack(kDecompileStackSize, [&] {
        try {
            result = CommonDecompilerEntry(bytecode, decoder, settings, targetBytecodeId, rewriterOptions);
        } catch (...) {
            failure = std::current_exception();
        }
    });
    if (failure)
        std::rethrow_exception(failure);
    return result;
}

DecompilationResult Decompiler::DecompileTestCode(const std::string &testCode, const DecompilerSettings &settings, const Luau::CompileOptions &compileOpts) {
    try {
        const auto compiledBytecode = CompileOnLargeStack(testCode, compileOpts);
        auto normalDecoder = Fission::InstructionDecoder{};
        return CommonDecompilerEntryOnLargeStack(compiledBytecode, &normalDecoder, settings);
    } catch (...) {
        return {"", "", "", DecompileResult::FailedToDecompile};
    }
}

DecompilationResult Decompiler::DecompileTestCodeFromFile(const std::string &fileName, const DecompilerSettings &settings, const Luau::CompileOptions &compileOpts) {
    const auto readFile = readfile(std::filesystem::path(fileName));
    if (!readFile)
        return {"", "", "", DecompileResult::FailedToReadFile};

    return DecompileTestCode(*readFile, settings, compileOpts);
}

DecompilationResult Decompiler::DecompileVanillaBytecode(const std::string &bytecode, const DecompilerSettings &settings) {
    auto normalDecoder = Fission::InstructionDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &normalDecoder, settings);
}

DecompilationResult Decompiler::DecompileVanillaBytecode(const std::string &bytecode, const DecompilerSettings &settings, const Fission::RewriterOptions &rewriterOptions) {
    auto normalDecoder = Fission::InstructionDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &normalDecoder, settings, UINT32_MAX, &rewriterOptions);
}

DecompilationResult Decompiler::DecompileVanillaFunction(const std::string &bytecode, uint32_t bytecodeId, const DecompilerSettings &settings) {
    auto normalDecoder = Fission::InstructionDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &normalDecoder, settings, bytecodeId);
}

DecompilationResult Decompiler::DecompileRobloxBytecode(const std::string &bytecode, const DecompilerSettings &settings) {
    auto robloxDecoder = Fission::RobloxClientDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &robloxDecoder, settings);
}

DecompilationResult Decompiler::DecompileRobloxBytecode(const std::string &bytecode, const DecompilerSettings &settings, const Fission::RewriterOptions &rewriterOptions) {
    auto robloxDecoder = Fission::RobloxClientDecoder{};
    return CommonDecompilerEntryOnLargeStack(bytecode, &robloxDecoder, settings, UINT32_MAX, &rewriterOptions);
}

DecompilationResult Decompiler::DecompileRobloxBytecodeFromFile(const std::string &fileName, const DecompilerSettings &settings) {
    const auto readFile = readfile(std::filesystem::path(fileName), true);
    if (!readFile)
        return {"", "", "", DecompileResult::FailedToReadFile};

    return DecompileRobloxBytecode(*readFile, settings);
}
