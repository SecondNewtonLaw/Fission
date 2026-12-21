//
// Created by Dottik on 1/10/2026.
//

#include "InlineCallRecovery.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"

#include "SSABuilder.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cmath>
#include <cstring>
#include <format>
#include <functional>
#include <ranges>
#include <limits>
#include <map>
#include <span>
#include <unordered_map>

static std::optional<int32_t> SourceLine(const DeserializedFunction &function, int32_t pc) {
    if (function.lineinfo.empty() || pc < 0 || static_cast<size_t>(pc) >= function.instructions.size())
        return std::nullopt;
    const size_t offset = function.abslineinfoOffset + (static_cast<size_t>(pc) >> function.linegaplog2) * sizeof(int);
    if (offset + sizeof(int) > function.lineinfo.size())
        return std::nullopt;
    int base = 0;
    std::memcpy(&base, function.lineinfo.data() + offset, sizeof(int));
    return base + function.lineinfo[pc];
}

// O2 folds a math builtin whose arguments are all numeric constants, so a call left loading them into its argument slots was compiled below O2
static bool FoldsOnConstants(int32_t builtin, const DeserializedFunction &proto, const std::vector<LiftedInstruction> &instructions, int64_t callIndex) {
    const auto &call = instructions[callIndex];
    const int64_t count = call.operands[1].value.imm.n - 1;
    switch (builtin) {
    case LBF_MATH_ABS:
    case LBF_MATH_ACOS:
    case LBF_MATH_ASIN:
    case LBF_MATH_ATAN:
    case LBF_MATH_CEIL:
    case LBF_MATH_COSH:
    case LBF_MATH_COS:
    case LBF_MATH_DEG:
    case LBF_MATH_EXP:
    case LBF_MATH_FLOOR:
    case LBF_MATH_LOG10:
    case LBF_MATH_RAD:
    case LBF_MATH_SINH:
    case LBF_MATH_SIN:
    case LBF_MATH_SQRT:
    case LBF_MATH_TANH:
    case LBF_MATH_TAN:
    case LBF_MATH_SIGN:
    case LBF_MATH_ROUND:
        if (count != 1)
            return false;
        break;
    case LBF_MATH_ATAN2:
    case LBF_MATH_FMOD:
    case LBF_MATH_LDEXP:
    case LBF_MATH_POW:
        if (count != 2)
            return false;
        break;
    case LBF_MATH_LOG:
        if (count != 1 && count != 2)
            return false;
        break;
    case LBF_MATH_MAX:
    case LBF_MATH_MIN:
        if (count < 1)
            return false;
        break;
    default:
        return false;
    }
    // an inlined callee's constant result loads the same way; only its line tells it apart
    const auto callLine = SourceLine(proto, call.instructionIndex);
    if (!callLine)
        return false;
    const int32_t base = call.operands[0].value.reg + 1;
    uint32_t loaded = 0;
    for (int64_t at = callIndex - 1; at >= 0; --at) {
        const auto &instruction = instructions[at];
        switch (instruction.operation) {
        case LiftedOperation::NOP:
        case LiftedOperation::GETIMPORT:
        case LiftedOperation::FASTCALL:
        case LiftedOperation::FASTCALL1:
        case LiftedOperation::FASTCALL2:
        case LiftedOperation::FASTCALL2K:
        case LiftedOperation::FASTCALL3:
            continue;
        case LiftedOperation::LOAD: {
            const int32_t slot = instruction.operands[0].value.reg - base;
            if (slot < 0 || slot >= count || slot >= 32 || (loaded >> slot & 1u))
                continue;
            const auto &value = instruction.operands[1];
            const bool number = value.type == LiftedOperandType::ImmediateInteger ||
                                (value.type == LiftedOperandType::ImmediateConstant && value.value.imm.k >= 0 && static_cast<size_t>(value.value.imm.k) < proto.constants.size() &&
                                 std::holds_alternative<LuauNumber>(proto.constants[value.value.imm.k].constantData));
            if (!number || SourceLine(proto, instruction.instructionIndex) != callLine)
                return false;
            loaded |= 1u << slot;
            if (std::popcount(loaded) < count)
                continue;
            // a join inside the setup means another path fills the slots
            return std::ranges::none_of(instructions, [&](const LiftedInstruction &branch) {
                const auto jump = ControlFlowAnalyzer::JumpOperand(branch.operation);
                if (!jump || branch.operands.size() <= jump->first)
                    return false;
                const int64_t target = branch.instructionIndex + branch.operands[jump->first].value.imm.n + jump->second;
                return target >= at && target <= callIndex;
            });
        }
        default:
            return false;
        }
    }
    return false;
}

std::shared_ptr<const InlineSourceMap>
BuildInlineSourceMap(const DeserializedBytecode &bytecode, Fission::InstructionDecoder *decoder, const LiftedFunction &root) {
    auto map = Fission::MakeShared<InlineSourceMap>();
    std::vector<const LiftedFunction *> pending{&root};
    while (!pending.empty()) {
        const auto *function = pending.back();
        pending.pop_back();
        if (function->lpDeserialized)
            map->lifted[function->lpDeserialized] = function;
        const auto &instructions = function->instructions;
        map->constantOperands = map->constantOperands || std::ranges::any_of(instructions, [](const LiftedInstruction &instruction) {
            switch (instruction.operation) {
            case LiftedOperation::GETIMPORT:
            case LiftedOperation::ADDK:
            case LiftedOperation::SUBK:
            case LiftedOperation::MULK:
            case LiftedOperation::DIVK:
            case LiftedOperation::MODK:
            case LiftedOperation::POWK:
            case LiftedOperation::IDIVK:
            case LiftedOperation::SUBRK:
            case LiftedOperation::DIVRK:
            case LiftedOperation::ANDK:
            case LiftedOperation::ORK:
                return true;
            default:
                return false;
            }
        });
        for (const auto &guard : instructions) {
            if (map->singleResultBuiltinsSpread)
                break;
            const bool fastcall = guard.operation == LiftedOperation::FASTCALL || guard.operation == LiftedOperation::FASTCALL1 ||
                                  guard.operation == LiftedOperation::FASTCALL2 || guard.operation == LiftedOperation::FASTCALL2K ||
                                  guard.operation == LiftedOperation::FASTCALL3;
            const size_t skipOperand = guard.operation == LiftedOperation::FASTCALL ? 1 : 2;
            if (!fastcall || guard.operands.size() <= skipOperand)
                continue;
            const int64_t at = guard.instructionIndex + 1 + guard.operands[skipOperand].value.imm.n;
            if (at < 0 || at >= static_cast<int64_t>(instructions.size()))
                continue;
            const auto &call = instructions[at];
            if ((call.operation != LiftedOperation::CALL && call.operation != LiftedOperation::CALLFB) || call.operands.size() <= 2)
                continue;
            const int32_t builtin = static_cast<int32_t>(guard.operands[0].value.imm.n);
            map->singleResultBuiltinsSpread = (call.operands[2].value.imm.n == 0 && Luau::Compile::getBuiltinInfo(builtin).results == 1) ||
                                              (function->lpDeserialized && FoldsOnConstants(builtin, *function->lpDeserialized, instructions, at));
        }
        for (const auto &child : function->subfunctions)
            pending.push_back(&child);
    }
    const auto &functions = bytecode.functions;
    map->sources.reserve(functions.size());
    for (const auto &function : functions) {
        int32_t lastLine = -1;
        if (!function.lineinfo.empty() && !function.instructions.empty()) {
            map->hasLineInfo = true;
            // the implicit `return` sits on the closing `end`, which the caller's next statement may share
            auto end = static_cast<int32_t>(function.instructions.size());
            const LuauInstruction tail{
                decoder ? decoder->DecodeInstruction(function.instructions.back().instruction) : function.instructions.back().instruction
            };
            if (tail.GetOpCode() == LOP_RETURN && tail.GetABCOperand(LuauInstruction::LuauOperand::B) == 1)
                --end;
            for (int32_t pc = 0; pc < end; ++pc)
                if (const auto line = SourceLine(function, pc))
                    lastLine = (std::max)(lastLine, *line);
        }
        map->sources.push_back({&function, -1, static_cast<int32_t>(function.lineDefined), lastLine});
        map->upvalues.emplace(&function, function.nups);
    }
    // an inlined copy of a body re-creates its closures from the caller; the lexical parent is the narrowest creator spanning the child
    const auto spans = [&](int32_t parent, int32_t line) {
        return parent >= 0 && map->sources[parent].firstLine <= line && line <= map->sources[parent].lastLine;
    };
    const auto width = [&](int32_t parent) { return map->sources[parent].lastLine - map->sources[parent].firstLine; };
    for (size_t index = 0; index < functions.size(); ++index)
        for (const auto *child : functions[index].subfunctions)
            if (child >= functions.data() && child < functions.data() + functions.size() && child != &functions[index]) {
                auto &source = map->sources[child - functions.data()];
                const auto creator = static_cast<int32_t>(index);
                if (!spans(source.parent, source.firstLine) || (spans(creator, source.firstLine) && width(creator) < width(source.parent)))
                    source.parent = creator;
            }

    // a body owns the lines after its header up to its last statement; spans nest, so painting widest first leaves the innermost
    constexpr int32_t kMaxTrackedLine = 1 << 22;
    // a body on its header's line owns that line only when no other body shares it and the parent's run on the line creating it does
    // nothing else; the parent's other runs on the line are inlined copies of it
    boost::unordered_flat_map<int32_t, int32_t> oneLiners;
    for (const auto &source : map->sources)
        if (!source.function->isvararg && source.firstLine >= 0 && source.lastLine == source.firstLine)
            ++oneLiners[source.firstLine];
    // a parent's instructions split into maximal runs on one source line, per line
    struct LineRun {
        bool creates, other;
        int32_t first, last;
    };
    boost::unordered_flat_map<const DeserializedFunction *, boost::unordered_flat_map<int32_t, std::vector<LineRun>>> runsOf;
    const auto runsOn = [&](const DeserializedFunction &parent, const std::vector<LiftedInstruction> &instructions, int32_t line) -> const std::vector<LineRun> * {
        auto [runs, fresh] = runsOf.try_emplace(&parent);
        if (fresh) {
            const auto lineOf = [&](size_t k) {
                return instructions[k].instructionIndex >= 0 ? SourceLine(parent, instructions[k].instructionIndex) : std::nullopt;
            };
            for (size_t at = 0; at < instructions.size();) {
                const auto here = lineOf(at);
                if (!here) {
                    ++at;
                    continue;
                }
                LineRun run{false, false, instructions[at].instructionIndex, 0};
                size_t end = at;
                for (; end < instructions.size() && lineOf(end) == here; ++end) {
                    const auto operation = instructions[end].operation;
                    run.creates = run.creates || operation == LiftedOperation::NEWCLOSURE || operation == LiftedOperation::DUPCLOSURE;
                    run.other = run.other || (operation != LiftedOperation::NEWCLOSURE && operation != LiftedOperation::DUPCLOSURE &&
                                              operation != LiftedOperation::CAPTURE && operation != LiftedOperation::NOP &&
                                              operation != LiftedOperation::PREPVARARGS);
                }
                run.last = instructions[end - 1].instructionIndex;
                runs->second[*here].push_back(run);
                at = end;
            }
        }
        const auto found = runs->second.find(line);
        return found == runs->second.end() ? nullptr : &found->second;
    };
    const auto ownsLine = [&](InlineSourceMap::Source &source) {
        if (oneLiners[source.firstLine] != 1 || source.parent < 0)
            return false;
        const auto *parent = map->sources[source.parent].function;
        const auto lifted = map->lifted.find(parent);
        if (lifted == map->lifted.end())
            return false;
        if (const auto *runs = runsOn(*parent, lifted->second->instructions, source.firstLine))
            for (const auto &run : *runs)
                if (run.creates) {
                    if (run.other || source.headerFirst >= 0)
                        return false;
                    source.headerFirst = run.first;
                    source.headerLast = run.last;
                }
        return source.headerFirst >= 0;
    };
    std::vector<int32_t> order;
    for (int32_t index = 0; index < static_cast<int32_t>(map->sources.size()); ++index) {
        auto &source = map->sources[index];
        if (source.function->isvararg || source.firstLine < 0 || source.lastLine >= kMaxTrackedLine)
            continue;
        if (source.lastLine > source.firstLine)
            order.push_back(index);
        else if (source.lastLine == source.firstLine && ownsLine(source)) {
            source.oneLine = true;
            order.push_back(index);
        }
    }
    std::ranges::sort(order, [&](int32_t a, int32_t b) {
        const auto &left = map->sources[a], &right = map->sources[b];
        return left.lastLine - left.firstLine > right.lastLine - right.firstLine;
    });
    for (const int32_t index : order) {
        const auto &source = map->sources[index];
        if (static_cast<size_t>(source.lastLine) >= map->innermostByLine.size())
            map->innermostByLine.resize(source.lastLine + 1, -1);
        std::fill(map->innermostByLine.begin() + source.firstLine + (source.oneLine ? 0 : 1), map->innermostByLine.begin() + source.lastLine + 1, index);
    }
    return map;
}

static std::bitset<256> Writes(const LiftedInstruction &instruction);

// a list's SETLIST, and the NOP its aux word lifts to, keep the stale line of an inlined last item; they belong with the constructor
static void SettleListOrigins(LiftedFunction &function) {
    const auto &instructions = function.instructions;
    if (std::ranges::none_of(instructions, [](const LiftedInstruction &instruction) { return instruction.operation == LiftedOperation::SETLIST; }))
        return;
    // the last instruction ahead of each position that wrote each register
    std::array<size_t, 256> lastWriter;
    lastWriter.fill(instructions.size());
    for (size_t at = 0; at < instructions.size(); ++at) {
        const auto &setList = instructions[at];
        if (setList.operation == LiftedOperation::SETLIST && setList.instructionIndex >= 0 && static_cast<size_t>(setList.instructionIndex) < function.inlineOrigin.size())
            if (const size_t back = lastWriter[setList.operands[0].value.reg]; back < instructions.size())
                if (const auto &opener = instructions[back];
                    (opener.operation == LiftedOperation::NEWTABLE || opener.operation == LiftedOperation::DUPTABLE) && opener.instructionIndex >= 0 &&
                    static_cast<size_t>(opener.instructionIndex) < function.inlineOrigin.size()) {
                    const int32_t stale = function.inlineOrigin[setList.instructionIndex];
                    for (size_t settle = at; settle < instructions.size() && (settle == at || instructions[settle].operation == LiftedOperation::NOP); ++settle)
                        if (const auto pc = instructions[settle].instructionIndex;
                            pc >= 0 && static_cast<size_t>(pc) < function.inlineOrigin.size() && function.inlineOrigin[pc] == stale)
                            function.inlineOrigin[pc] = function.inlineOrigin[opener.instructionIndex];
                }
        const auto written = Writes(setList);
        if (written.none())
            continue;
        for (size_t reg = 0; reg < written.size(); ++reg)
            if (written.test(reg))
                lastWriter[reg] = at;
    }
}

static void CollectInlinedCallees(const LiftedFunction &function, const InlineSourceMap &map, boost::unordered_flat_set<const DeserializedFunction *> &callees) {
    for (const int32_t origin : function.inlineOrigin)
        if (origin >= 0 && static_cast<size_t>(origin) < map.sources.size())
            callees.insert(map.sources[origin].function);
    for (const auto &child : function.subfunctions)
        CollectInlinedCallees(child, map, callees);
}

static void MarkCallees(LiftedFunction &function, const boost::unordered_flat_set<const DeserializedFunction *> &callees) {
    function.inlinedElsewhere = callees.contains(function.lpDeserialized);
    for (auto &child : function.subfunctions)
        MarkCallees(child, callees);
}

void MarkInlinedCallees(LiftedFunction &root, const InlineSourceMap &map) {
    boost::unordered_flat_set<const DeserializedFunction *> callees;
    CollectInlinedCallees(root, map, callees);
    MarkCallees(root, callees);
}

void AssignInlineOrigins(LiftedFunction &function, const InlineSourceMap &map) {
    function.inlineOrigin.assign(function.instructions.size(), -1);
    function.inlineLine.assign(function.instructions.size(), -1);
    function.recoveredCallAt.assign(function.instructions.size(), -1);
    function.recoveredCalls.clear();
    for (auto &child : function.subfunctions)
        AssignInlineOrigins(child, map);
    if (!map.hasLineInfo || !function.lpDeserialized)
        return;
    const auto &sources = map.sources;
    std::vector<bool> enclosing(sources.size(), false);
    for (int32_t index = 0; index < static_cast<int32_t>(sources.size()); ++index)
        if (sources[index].function == function.lpDeserialized)
            // A corrupt proto graph can make a proto its own ancestor; a cycle must not spin here.
            for (int32_t at = index, steps = 0; at >= 0 && steps <= static_cast<int32_t>(sources.size()); at = sources[at].parent, ++steps)
                enclosing[at] = true;
    const auto &byLine = map.innermostByLine;
    for (const auto &instruction : function.instructions) {
        const auto line = SourceLine(*function.lpDeserialized, instruction.instructionIndex);
        if (line && instruction.instructionIndex >= 0 && static_cast<size_t>(instruction.instructionIndex) < function.inlineLine.size())
            function.inlineLine[instruction.instructionIndex] = *line;
        if (!line || *line < 0 || static_cast<size_t>(*line) >= byLine.size() || instruction.instructionIndex < 0 ||
            static_cast<size_t>(instruction.instructionIndex) >= function.inlineOrigin.size())
            continue;
        // a one-line body shares its line with the parent's closure creation
        if (const int32_t source = byLine[*line];
            source >= 0 && !enclosing[source] &&
            !(sources[source].oneLine && sources[sources[source].parent].function == function.lpDeserialized &&
              instruction.instructionIndex >= sources[source].headerFirst && instruction.instructionIndex <= sources[source].headerLast))
            function.inlineOrigin[instruction.instructionIndex] = source;
    }
    SettleListOrigins(function);
}

static LiftedOperation BaseOperation(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::ADDK:
        return LiftedOperation::ADD;
    case LiftedOperation::SUBK:
    case LiftedOperation::SUBRK:
        return LiftedOperation::SUB;
    case LiftedOperation::MULK:
        return LiftedOperation::MUL;
    case LiftedOperation::DIVK:
    case LiftedOperation::DIVRK:
        return LiftedOperation::DIV;
    case LiftedOperation::MODK:
        return LiftedOperation::MOD;
    case LiftedOperation::POWK:
        return LiftedOperation::POW;
    case LiftedOperation::IDIVK:
        return LiftedOperation::IDIV;
    case LiftedOperation::ANDK:
        return LiftedOperation::AND;
    case LiftedOperation::ORK:
        return LiftedOperation::OR;
    case LiftedOperation::CALLFB:
        return LiftedOperation::CALL;
    default:
        return operation;
    }
}

// an upvalue of a closure over the caller's local reads that local in place: GETUPVAL inlines as a MOVE
static bool InlinesAs(LiftedOperation callee, LiftedOperation caller) {
    callee = BaseOperation(callee), caller = BaseOperation(caller);
    // a closure over an argument that is itself constant is duplicated rather than made
    return callee == caller || (callee == LiftedOperation::GETUPVAL && caller == LiftedOperation::MOVE) ||
           (callee == LiftedOperation::NEWCLOSURE && caller == LiftedOperation::DUPCLOSURE) ||
           (callee == LiftedOperation::GETTABLE && (caller == LiftedOperation::GETTABLEN || caller == LiftedOperation::GETTABLEKS)) ||
           (callee == LiftedOperation::SETTABLE && (caller == LiftedOperation::SETTABLEN || caller == LiftedOperation::SETTABLEKS));
}

// operands the two forms share: DUPCLOSURE also carries its prototype's id
static size_t AlignedOperands(const LiftedInstruction &instruction) {
    return instruction.operation == LiftedOperation::DUPCLOSURE ? 2 : instruction.operands.size();
}

static std::optional<std::string> ConstantKey(const LuauConstant &constant) {
    switch (constant.kType) {
    case LUA_TNIL:
        return "nil";
    case LUA_TBOOLEAN:
        return std::format("b{}", std::get<bool>(constant.constantData));
    case LUA_TNUMBER:
        return std::format("n{}", std::get<double>(constant.constantData));
    case LUA_TSTRING:
        return "s" + std::get<std::string>(constant.constantData);
    default:
        return std::nullopt;
    }
}

static std::optional<std::string> LiteralKey(const LiftedOperand &operand, const std::vector<LuauConstant> &constants) {
    switch (operand.type) {
    case LiftedOperandType::ImmediateConstant:
        if (operand.value.imm.k >= 0 && static_cast<size_t>(operand.value.imm.k) < constants.size())
            return ConstantKey(constants[operand.value.imm.k]);
        return std::nullopt;
    case LiftedOperandType::ImmediateInteger:
        return std::format("n{}", static_cast<double>(operand.value.imm.n));
    case LiftedOperandType::ImmediateBool:
        return std::format("b{}", operand.value.imm.b);
    case LiftedOperandType::ImmediateNil:
        return "nil";
    default:
        return std::nullopt;
    }
}

// a closure's operand names a prototype of its owner, not an entry of its constant table
static LiftedOperand Integer(int32_t value);

// the operand as source reads it: a `t[n]` index is stored one below
static LiftedOperand SourceOperand(const LiftedInstruction &instruction, size_t index) {
    if ((instruction.operation == LiftedOperation::GETTABLEN || instruction.operation == LiftedOperation::SETTABLEN) && index == 2)
        return Integer(instruction.operands[2].value.imm.n + 1);
    return instruction.operands[index];
}

static std::optional<std::string> OperandKey(const LiftedInstruction &instruction, size_t index, const DeserializedFunction &owner) {
    if (instruction.operation == LiftedOperation::NEWCLOSURE && index == 1) {
        const auto k = instruction.operands[1].value.imm.k;
        if (k < 0 || static_cast<size_t>(k) >= owner.subfunctions.size())
            return std::nullopt;
        return std::format("p{}", owner.subfunctions[k]->bytecodeId);
    }
    if (instruction.operation == LiftedOperation::DUPCLOSURE && index == 1) {
        const auto k = instruction.operands[1].value.imm.k;
        if (k < 0 || static_cast<size_t>(k) >= owner.constants.size() || !std::holds_alternative<LuauProto>(owner.constants[k].constantData))
            return std::nullopt;
        return std::format("p{}", std::get<LuauProto>(owner.constants[k].constantData)->bytecodeId);
    }
    return LiteralKey(SourceOperand(instruction, index), owner.constants);
}

static LiftedOperand Register(int32_t reg) {
    LiftedOperand operand{};
    operand.type = LiftedOperandType::Register;
    operand.value.reg = static_cast<uint8_t>(reg);
    return operand;
}

static LiftedOperand Integer(int32_t value) {
    LiftedOperand operand{};
    operand.type = LiftedOperandType::ImmediateInteger;
    operand.value.imm.n = value;
    return operand;
}

static std::bitset<256> Writes(const LiftedInstruction &instruction) {
    std::bitset<256> written;
    for (size_t index = 0; index < instruction.operands.size(); ++index)
        if (const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
            instruction.operands[index].type == LiftedOperandType::Register && (access == AccessType::Write || access == AccessType::ReadWrite))
            written.set(instruction.operands[index].value.reg);
    for (const int reg : SSABuilder::GetImplicitDefinitions(instruction))
        if (reg >= 0 && reg < 256)
            written.set(reg);
    return written;
}

// The unmatched callee instruction at `a` computes a value a matched instruction reads: the inliner folded it to a constant.
static bool FoldedIntoMatched(const std::vector<const LiftedInstruction *> &calleeBody, const std::vector<int32_t> &matchOf, size_t a) {
    auto pending = Writes(*calleeBody[a]);
    for (size_t b = a + 1; b < calleeBody.size() && pending.any(); ++b) {
        const auto &instruction = *calleeBody[b];
        bool reads = false;
        for (size_t index = 0; index < instruction.operands.size() && !reads; ++index) {
            const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
            reads = instruction.operands[index].type == LiftedOperandType::Register && pending.test(instruction.operands[index].value.reg) &&
                    (access == AccessType::Read || access == AccessType::ReadWrite);
        }
        const auto operation = BaseOperation(instruction.operation);
        if (!reads && instruction.operands.size() > 1 &&
            (operation == LiftedOperation::CALL || operation == LiftedOperation::CALLFB || operation == LiftedOperation::RETURN)) {
            const int32_t first = instruction.operands[0].value.reg + (operation == LiftedOperation::RETURN ? 0 : 1);
            const int32_t count = instruction.operands[1].value.imm.n;
            const int32_t end = count == 0 ? 256 : (std::min)(256, instruction.operands[0].value.reg + count - (operation == LiftedOperation::RETURN ? 1 : 0));
            for (int32_t reg = (std::max)(first, 0); reg < end && !reads; ++reg)
                reads = pending.test(reg);
        }
        if (reads)
            return matchOf[b] >= 0;
        pending &= ~Writes(instruction);
    }
    return false;
}

static std::optional<int32_t> JumpTarget(const LiftedInstruction &instruction) {
    const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
    if (!jump || instruction.operands.size() <= jump->first)
        return std::nullopt;
    return instruction.instructionIndex + instruction.operands[jump->first].value.imm.n + jump->second;
}

static std::optional<LiftedOperation> NegatedTest(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::JUMPIF:
        return LiftedOperation::JUMPIFNOT;
    case LiftedOperation::JUMPIFNOT:
        return LiftedOperation::JUMPIF;
    case LiftedOperation::JUMPIFEQ:
        return LiftedOperation::JUMPIFNOTEQ;
    case LiftedOperation::JUMPIFNOTEQ:
        return LiftedOperation::JUMPIFEQ;
    case LiftedOperation::JUMPIFLE:
        return LiftedOperation::JUMPIFNOTLE;
    case LiftedOperation::JUMPIFNOTLE:
        return LiftedOperation::JUMPIFLE;
    case LiftedOperation::JUMPIFLT:
        return LiftedOperation::JUMPIFNOTLT;
    case LiftedOperation::JUMPIFNOTLT:
        return LiftedOperation::JUMPIFLT;
    default:
        return std::nullopt;
    }
}

static bool JumpsAlways(LiftedOperation operation) {
    return operation == LiftedOperation::JUMP || operation == LiftedOperation::LOADNJUMP || operation == LiftedOperation::FORGPREP ||
           operation == LiftedOperation::FORGPREP_INEXT || operation == LiftedOperation::FORGPREP_NEXT;
}

static bool CreatesClosure(const LiftedInstruction &instruction, const DeserializedFunction &owner, const DeserializedFunction *function) {
    if (instruction.operation == LiftedOperation::NEWCLOSURE)
        return instruction.operands.size() > 1 && instruction.operands[1].value.imm.k >= 0 &&
               static_cast<size_t>(instruction.operands[1].value.imm.k) < owner.subfunctions.size() &&
               owner.subfunctions[instruction.operands[1].value.imm.k] == function;
    return instruction.operation == LiftedOperation::DUPCLOSURE && instruction.operands.size() > 2 &&
           instruction.operands[2].value.imm.n == static_cast<int32_t>(function->bytecodeId);
}

// Every path from the function's entry to `to` passes through `from`.
static std::optional<int32_t> SoleCreation(const LiftedFunction &owner, const DeserializedFunction *function) {
    std::optional<int32_t> creation;
    for (const auto &instruction : owner.instructions)
        if (CreatesClosure(instruction, *owner.lpDeserialized, function)) {
            if (creation)
                return std::nullopt;
            creation = instruction.instructionIndex;
        }
    return creation;
}

// The local `child`'s upvalue names: the level in `chain` that declares it and its register there, while each closure on the way is created once.
static std::optional<std::pair<size_t, int32_t>>
CapturedLocal(std::span<const LiftedFunction *const> chain, size_t level, const DeserializedFunction *child, int32_t upvalue) {
    for (;;) {
        const auto &owner = *chain[level];
        const auto creation = SoleCreation(owner, child);
        if (!creation || upvalue < 0)
            return std::nullopt;
        const auto at = static_cast<size_t>(*creation) + 1 + static_cast<size_t>(upvalue);
        for (size_t pc = static_cast<size_t>(*creation) + 1; pc <= at; ++pc)
            if (pc >= owner.instructions.size() || owner.instructions[pc].operation != LiftedOperation::CAPTURE)
                return std::nullopt;
        const auto &capture = owner.instructions[at];
        if (capture.operands[0].value.imm.n != 2)
            return std::pair{level, static_cast<int32_t>(capture.operands[1].value.reg)};
        if (level == 0)
            return std::nullopt;
        child = owner.lpDeserialized;
        upvalue = capture.operands[1].value.reg;
        --level;
    }
}

struct ClosureAccess {
    bool upvalue;
    int32_t index;
};

// Replaces [lo, hi] with `code`; hi = lo - 1 inserts before lo. A source of -1 marks code that is not a rebuilt call.
struct Recovery {
    int32_t lo, hi, source;
    std::vector<LiftedInstruction> code;
    // the inlined body this call sat in, so that body's region can recover in the next round
    int32_t enclosing = -1;
};

struct RecoveryState {
    // captures a recovered call needs in an enclosing function, spliced when that function is processed
    std::map<const LiftedFunction *, std::vector<Recovery>> insertions;
    // (parent, child creation pc, captured from an upvalue, register or upvalue index) -> the child's upvalue index
    std::map<std::tuple<const LiftedFunction *, int32_t, bool, int32_t>, int32_t> added;
    // without line info: per function, the local functions it creates whose closure nothing reads, so every call to them was inlined
    std::unordered_map<const LiftedFunction *, std::vector<const DeserializedFunction *>> deadCallees;
    // per function, the local functions it creates that are branch-free arithmetic the compiler folds whole under constant arguments
    std::unordered_map<const LiftedFunction *, std::vector<const DeserializedFunction *>> foldingCallees;
    // the module was compiled with optimizations, which fold constants: unoptimized code imports, dedups closures and fastcalls nothing
    std::optional<bool> optimized;
    std::unordered_map<uint32_t, const DeserializedFunction *> protoById;
    std::unordered_map<const DeserializedFunction *, int32_t> sourceOf;
    // per function, its dead callees' bodies indexed by the operations that can open them; rebuilt once a splice rewrote any body
    struct Candidate {
        int32_t source;
        std::vector<const LiftedInstruction *> body;
        // every operation of the callee's work must be inlined in order, with its literals; the region reaches at least the last
        std::vector<const LiftedInstruction *> work;
        std::vector<std::vector<int32_t>> literals;
        // work that need not show: straight arithmetic a constant argument folds away, or a store into the caller's local
        std::vector<bool> foldable;
    };
    std::unordered_map<std::string, int32_t> literalIds;
    struct CandidateIndex {
        uint64_t generation = UINT64_MAX;
        std::vector<Candidate> bodies;
        std::unordered_map<LiftedOperation, std::vector<size_t>> opening;
    };
    std::unordered_map<const LiftedFunction *, CandidateIndex> candidates;
    uint64_t generation = 0;
    // per function and callee its sole creation, and per function and pc what entry reaches without passing that pc; a splice makes both stale
    std::map<std::pair<const LiftedFunction *, const DeserializedFunction *>, std::pair<uint64_t, std::optional<int32_t>>> creations;
    std::map<std::pair<const LiftedFunction *, int32_t>, std::pair<uint64_t, std::vector<bool>>> reachedAvoiding;
};

static std::optional<int32_t> SoleCreation(const LiftedFunction &owner, const DeserializedFunction *function, RecoveryState &state) {
    auto &[generation, creation] = state.creations[{&owner, function}];
    if (generation != state.generation + 1) {
        generation = state.generation + 1;
        creation = SoleCreation(owner, function);
    }
    return creation;
}

static bool Dominates(const LiftedFunction &function, int32_t from, int32_t to, RecoveryState &state) {
    const auto &instructions = function.instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    if (from == 0 || to < 0 || to >= size)
        return from <= to;
    auto &[generation, seen] = state.reachedAvoiding[{&function, from}];
    if (generation != state.generation + 1) {
        generation = state.generation + 1;
        seen.assign(static_cast<size_t>(size), false);
        std::vector<int32_t> pending{0};
        seen[0] = true;
        while (!pending.empty()) {
            const int32_t pc = pending.back();
            pending.pop_back();
            const auto &instruction = instructions[pc];
            if (instruction.operation == LiftedOperation::RETURN)
                continue;
            const auto target = JumpTarget(instruction);
            for (const int32_t next : {target.value_or(-1), !target || !JumpsAlways(instruction.operation) ? pc + 1 : -1})
                if (next >= 0 && next < size && next != from && !seen[next]) {
                    seen[next] = true;
                    pending.push_back(next);
                }
        }
    }
    return !seen[static_cast<size_t>(to)];
}

// Where `chain.back()` can read the callee's closure before `until`: a register still holding it, or one of its upvalues. When every call was
// inlined the compiler never captured the closure; the capture is then added, but only when `commit` is set.
static std::optional<ClosureAccess>
EnsureClosure(std::span<const LiftedFunction *const> chain, const DeserializedFunction *callee, int32_t until, RecoveryState &state, bool commit) {
    const auto &function = *chain.back();
    if (const auto creation = SoleCreation(function, callee, state)) {
        const int32_t reg = function.instructions[*creation].operands[0].value.reg;
        if (*creation >= until || !Dominates(function, *creation, until, state))
            return std::nullopt;
        for (int32_t pc = *creation + 1; pc < until; ++pc)
            if (Writes(function.instructions[pc]).test(reg))
                return std::nullopt;
        return ClosureAccess{false, reg};
    }
    if (chain.size() < 2)
        return std::nullopt;
    const auto &parent = *chain[chain.size() - 2];
    const auto child = SoleCreation(parent, function.lpDeserialized, state);
    if (!child || (static_cast<size_t>(*child) < parent.inlineOrigin.size() && parent.inlineOrigin[*child] >= 0))
        return std::nullopt;
    const auto outer = EnsureClosure(chain.first(chain.size() - 1), callee, *child, state, commit);
    if (!outer)
        return std::nullopt;
    int32_t upvalue = 0;
    size_t pc = *child + 1;
    for (; pc < parent.instructions.size() && parent.instructions[pc].operation == LiftedOperation::CAPTURE; ++pc, ++upvalue) {
        const auto &capture = parent.instructions[pc];
        if ((capture.operands[0].value.imm.n == 2) == outer->upvalue && capture.operands[1].value.reg == outer->index)
            return ClosureAccess{true, upvalue};
    }
    const auto key = std::make_tuple(&parent, *child, outer->upvalue, outer->index);
    if (const auto added = state.added.find(key); added != state.added.end())
        return ClosureAccess{true, added->second};
    auto &deserialized = *function.lpDeserialized;
    if (deserialized.nups >= 200)
        return std::nullopt;
    const int32_t index = deserialized.nups;
    if (commit) {
        LiftedOperand mode{};
        mode.type = LiftedOperandType::ImmediateInteger;
        mode.value.imm.n = outer->upvalue ? 2 : 0;
        LiftedOperand captured = Register(outer->index);
        state.insertions[&parent].push_back(
            Recovery{static_cast<int32_t>(pc), static_cast<int32_t>(pc) - 1, -1, {LiftedInstruction{LiftedOperation::CAPTURE, -1, {mode, captured}}}}
        );
        state.added.emplace(key, index);
        ++deserialized.nups;
    }
    return ClosureAccess{true, index};
}

static const DeserializedFunction *ClosureProto(const LiftedInstruction &instruction, const LiftedFunction &owner, RecoveryState &state, const InlineSourceMap &map) {
    if (instruction.operation == LiftedOperation::NEWCLOSURE && instruction.operands.size() > 1 && owner.lpDeserialized) {
        const auto index = instruction.operands[1].value.imm.k;
        return index >= 0 && static_cast<size_t>(index) < owner.lpDeserialized->subfunctions.size() ? owner.lpDeserialized->subfunctions[index] : nullptr;
    }
    if (instruction.operation != LiftedOperation::DUPCLOSURE || instruction.operands.size() < 3)
        return nullptr;
    if (state.protoById.empty())
        for (const auto &source : map.sources)
            state.protoById.emplace(source.function->bytecodeId, source.function);
    const auto found = state.protoById.find(static_cast<uint32_t>(instruction.operands[2].value.imm.n));
    return found == state.protoById.end() ? nullptr : found->second;
}

// The creation a capture an earlier recovery appended belongs to; none for the captures the compiler emitted.
static std::optional<size_t> AddedCaptureCreation(const LiftedFunction &function, size_t pc, RecoveryState &state, const InlineSourceMap &map) {
    const auto &instructions = function.instructions;
    if (pc >= instructions.size() || instructions[pc].operation != LiftedOperation::CAPTURE)
        return std::nullopt;
    size_t first = pc;
    while (first > 0 && instructions[first - 1].operation == LiftedOperation::CAPTURE)
        --first;
    if (first == 0)
        return std::nullopt;
    const auto *proto = ClosureProto(instructions[first - 1], function, state, map);
    const auto compiled = proto ? map.upvalues.find(proto) : map.upvalues.end();
    if (compiled == map.upvalues.end() || pc - first < compiled->second)
        return std::nullopt;
    return first - 1;
}

static bool ReadsUpvalue(const LiftedFunction &function, int32_t upvalue) {
    return std::ranges::any_of(function.instructions, [&](const LiftedInstruction &instruction) {
        if (instruction.operation == LiftedOperation::GETUPVAL || instruction.operation == LiftedOperation::SETUPVAL)
            return instruction.operands.size() > 1 && instruction.operands[1].value.imm.n == upvalue;
        return instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && instruction.operands[0].value.imm.n == 2 &&
               instruction.operands[1].value.reg == upvalue;
    });
}

// local functions `analyzed` creates whose closure is never read: a non-variadic one was inlined at every call the program makes
// Operations the compiler evaluates at compile time when every operand is a constant.
static bool Folds(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::LOAD:
    case LiftedOperation::MOVE:
    case LiftedOperation::RETURN:
    case LiftedOperation::ADD:
    case LiftedOperation::SUB:
    case LiftedOperation::MUL:
    case LiftedOperation::DIV:
    case LiftedOperation::MOD:
    case LiftedOperation::POW:
    case LiftedOperation::IDIV:
    case LiftedOperation::ADDK:
    case LiftedOperation::SUBK:
    case LiftedOperation::MULK:
    case LiftedOperation::DIVK:
    case LiftedOperation::MODK:
    case LiftedOperation::POWK:
    case LiftedOperation::IDIVK:
    case LiftedOperation::SUBRK:
    case LiftedOperation::DIVRK:
    case LiftedOperation::MINUS:
        return true;
    default:
        return false;
    }
}

// Operations folded on constants, `or` and `and` included.
static bool Evaluates(LiftedOperation operation) {
    const auto base = BaseOperation(operation);
    return Folds(operation) || base == LiftedOperation::OR || base == LiftedOperation::AND;
}

static std::vector<const DeserializedFunction *> FoldingCallees(const AnalyzedFunction &analyzed, const InlineSourceMap &map, RecoveryState &state) {
    std::vector<const DeserializedFunction *> folding;
    const auto &function = *analyzed.lpLiftedFunction;
    for (const auto &creation : function.instructions) {
        const auto *proto = ClosureProto(creation, function, state, map);
        const auto lifted = proto && !proto->isvararg ? map.lifted.find(proto) : map.lifted.end();
        if (lifted == map.lifted.end() || std::ranges::contains(folding, proto))
            continue;
        const auto &body = lifted->second->instructions;
        if (!body.empty() && body.back().operation == LiftedOperation::RETURN && body.back().operands.size() > 1 && body.back().operands[1].value.imm.n > 1 &&
            std::ranges::all_of(body, [](const LiftedInstruction &instruction) { return Folds(instruction.operation); }))
            folding.push_back(proto);
    }
    return folding;
}

static std::vector<const DeserializedFunction *> DeadCallees(const AnalyzedFunction &analyzed, const InlineSourceMap &map, RecoveryState &state) {
    std::vector<const DeserializedFunction *> dead;
    const auto &function = *analyzed.lpLiftedFunction;
    const auto &instructions = function.instructions;
    for (const auto &creation : instructions) {
        const auto *proto = ClosureProto(creation, function, state, map);
        if (!proto || proto->isvararg || !map.lifted.contains(proto) || creation.operands.empty())
            continue;
        const auto users = analyzed.users.find(SSARef{static_cast<uint8_t>(creation.operands[0].value.reg), creation.operands[0].ssaVersion});
        const bool read = users != analyzed.users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                              if (user->operation != LiftedOperation::CAPTURE || user->instructionIndex <= 0)
                                  return true;
                              int32_t at = user->instructionIndex;
                              while (at > 0 && instructions[at - 1].operation == LiftedOperation::CAPTURE)
                                  --at;
                              const auto *owner = at > 0 ? ClosureProto(instructions[at - 1], function, state, map) : nullptr;
                              const auto child = owner ? map.lifted.find(owner) : map.lifted.end();
                              return child == map.lifted.end() || ReadsUpvalue(*child->second, user->instructionIndex - at);
                          });
        if (!read)
            dead.push_back(proto);
    }
    return dead;
}

// copies and loads alone are no evidence of a call: the compiler can fold a whole call down to its result
static bool Works(const LiftedInstruction &instruction) {
    const auto operation = instruction.operation;
    return operation != LiftedOperation::MOVE && operation != LiftedOperation::LOAD && operation != LiftedOperation::LOADNJUMP &&
           operation != LiftedOperation::JUMP && operation != LiftedOperation::RETURN && operation != LiftedOperation::GETUPVAL;
}

// the first end at or past `minimum` and the largest end within `limit` closing [lo, end]: entered only at lo, left only to end + 1,
// with no return inside
static std::pair<int32_t, int32_t>
ClosedEnd(const std::vector<LiftedInstruction> &instructions, const std::vector<std::vector<int32_t>> &incoming, int32_t lo, int32_t minimum, int32_t limit) {
    int32_t first = -1, best = -1;
    // sources past the window that jump into it, and targets past end + 1 that the window jumps to
    std::vector<int32_t> entering, leaving;
    for (int32_t hi = lo; hi <= limit; ++hi) {
        const auto &instruction = instructions[hi];
        if (instruction.operation == LiftedOperation::RETURN)
            break;
        std::erase(entering, hi);
        if (hi > lo)
            for (const int32_t from : incoming[hi]) {
                if (from < lo)
                    return {first, best};
                if (from > hi)
                    entering.push_back(from);
            }
        if (const auto target = JumpTarget(instruction)) {
            if (*target < lo)
                return {first, best};
            leaving.push_back(*target);
        }
        std::erase_if(leaving, [&](int32_t target) { return target <= hi + 1; });
        if (entering.empty() && leaving.empty()) {
            best = hi;
            if (first < 0 && hi >= minimum)
                first = hi;
        }
    }
    return {first, best};
}

// Lookups shared by every region of one function; its instructions, blocks and SSA map are only rewritten by Splice, after the region loop.
struct RecoveryCache {
    struct Callee {
        bool nested = false;
        std::vector<const LiftedInstruction *> body;
    };

    // instructions that are a RETURN or carry a jump target, in stream order
    std::vector<const LiftedInstruction *> control;
    std::vector<const BasicBlock *> blocks;
    boost::unordered_flat_map<const LiftedInstruction *, std::vector<SSARef>> definitions;
    std::unordered_map<const LiftedFunction *, Callee> callees;
    // registers some closure captures by reference
    std::bitset<256> referenceCaptured;
    // the region was found by aligning a callee without line info, so it must show the callee's own work, not shape alone
    bool inferred = false;
    // the region is a literal the caller reads where no source constant could stand, so the callee folded under constant arguments
    bool folded = false;
};

static RecoveryCache BuildRecoveryCache(const AnalyzedFunction &analyzed) {
    const auto &instructions = analyzed.lpLiftedFunction->instructions;
    RecoveryCache cache;
    cache.control.reserve(instructions.size());
    for (const auto &instruction : instructions) {
        if (instruction.operation == LiftedOperation::RETURN || JumpTarget(instruction))
            cache.control.push_back(&instruction);
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && EffectiveCaptureMode(instruction) == LCT_REF &&
            instruction.operands[1].type == LiftedOperandType::Register)
            cache.referenceCaptured.set(instruction.operands[1].value.reg);
    }
    cache.blocks.reserve(analyzed.basicBlocks.size());
    for (const auto &block : analyzed.basicBlocks)
        if (block.lpHead)
            cache.blocks.push_back(&block);
    std::ranges::sort(cache.blocks, {}, [](const BasicBlock *block) { return block->lpHead->instructionIndex; });
    for (const auto &[ref, definition] : analyzed.definitionMap)
        cache.definitions[definition].push_back(ref);
    return cache;
}

static const RecoveryCache::Callee &CalleeScan(RecoveryCache &cache, const LiftedFunction &callee, RecoveryState &state, const InlineSourceMap &map) {
    if (const auto at = cache.callees.find(&callee); at != cache.callees.end())
        return at->second;
    auto &scan = cache.callees[&callee];
    for (size_t at = 0; at < callee.inlineOrigin.size() && at < callee.instructions.size(); ++at)
        if (callee.inlineOrigin[at] >= 0 && callee.instructions[at].operation != LiftedOperation::NOP) {
            scan.nested = true;
            break;
        }
    scan.body.reserve(callee.instructions.size());
    // the copies inlined before a recovery added a capture to a closure the callee creates lack it
    for (size_t at = 0; at < callee.instructions.size(); ++at)
        if (const auto &instruction = callee.instructions[at];
            instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::PREPVARARGS && !AddedCaptureCreation(callee, at, state, map))
            scan.body.push_back(&instruction);
    return scan;
}

// a number or a float vector: the constants the compiler folds an inlined call over
using FoldValue = std::variant<double, std::array<float, 4>>;

static bool SameFold(const FoldValue &a, const FoldValue &b) {
    if (a.index() != b.index())
        return false;
    if (const auto *number = std::get_if<double>(&a))
        return std::bit_cast<uint64_t>(*number) == std::bit_cast<uint64_t>(std::get<double>(b));
    return std::ranges::equal(std::get<1>(a), std::get<1>(b), [](float x, float y) { return std::bit_cast<uint32_t>(x) == std::bit_cast<uint32_t>(y); });
}

static std::optional<FoldValue> FoldLiteral(const LiftedOperand &operand, const std::vector<LuauConstant> &constants) {
    if (operand.type == LiftedOperandType::ImmediateInteger)
        return static_cast<double>(operand.value.imm.n);
    if (operand.type != LiftedOperandType::ImmediateConstant || operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= constants.size())
        return std::nullopt;
    const auto &constant = constants[operand.value.imm.k];
    if (constant.kType == LUA_TNUMBER)
        return std::get<double>(constant.constantData);
    if (const auto *vector = std::get_if<LuauVectorConstant>(&constant.constantData); vector && constant.kType == LUA_TVECTOR)
        if (const auto *components = std::get_if<LuauVectorConstant::Float>(&vector->components))
            return *components;
    return std::nullopt;
}

// Luau's constant folder: vectors fold lane by lane in float, a number standing for every lane; a product or quotient keeps w only if
// an operand had one or it comes out zero
static std::optional<FoldValue> FoldBinary(LiftedOperation operation, const FoldValue &a, const FoldValue &b) {
    if (const auto *x = std::get_if<double>(&a), *y = std::get_if<double>(&b); x && y) {
        switch (operation) {
        case LiftedOperation::ADD:
            return *x + *y;
        case LiftedOperation::SUB:
            return *x - *y;
        case LiftedOperation::MUL:
            return *x * *y;
        case LiftedOperation::DIV:
            return *x / *y;
        case LiftedOperation::IDIV:
            return std::floor(*x / *y);
        case LiftedOperation::MOD:
            return *x - std::floor(*x / *y) * *y;
        case LiftedOperation::POW:
            return std::pow(*x, *y);
        default:
            return std::nullopt;
        }
    }
    const auto lanes = [](const FoldValue &value) {
        if (const auto *number = std::get_if<double>(&value))
            return std::array<float, 4>{static_cast<float>(*number), static_cast<float>(*number), static_cast<float>(*number), static_cast<float>(*number)};
        return std::get<1>(value);
    };
    const auto l = lanes(a), r = lanes(b);
    std::array<float, 4> result{};
    const bool scaling = operation == LiftedOperation::MUL || operation == LiftedOperation::DIV;
    if (!scaling && (a.index() != 1 || b.index() != 1))
        return std::nullopt;
    for (size_t lane = 0; lane < 4; ++lane)
        switch (operation) {
        case LiftedOperation::ADD:
            result[lane] = l[lane] + r[lane];
            break;
        case LiftedOperation::SUB:
            result[lane] = l[lane] - r[lane];
            break;
        case LiftedOperation::MUL:
            result[lane] = l[lane] * r[lane];
            break;
        case LiftedOperation::DIV:
            result[lane] = l[lane] / r[lane];
            break;
        default:
            return std::nullopt;
        }
    const bool hadW = (a.index() == 1 && l[3] != 0.0f) || (b.index() == 1 && r[3] != 0.0f);
    if (scaling && result[3] != 0.0f && !hadW)
        return std::nullopt;
    return result;
}

// The value `instruction` writes when every operand it reads is known, folded the way the compiler folds constants.
static std::optional<FoldValue>
Evaluate(const LiftedInstruction &instruction, const std::array<std::optional<FoldValue>, 256> &registers, const std::vector<LuauConstant> &constants) {
    const auto &operands = instruction.operands;
    const auto value = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register ? registers[operand.value.reg] : FoldLiteral(operand, constants);
    };
    if (operands.size() < 2)
        return std::nullopt;
    const auto operation = BaseOperation(instruction.operation);
    if (operation == LiftedOperation::LOAD || operation == LiftedOperation::MOVE)
        return value(operands[1]);
    if (operation == LiftedOperation::MINUS) {
        const auto operand = value(operands[1]);
        if (!operand)
            return std::nullopt;
        if (const auto *number = std::get_if<double>(&*operand))
            return -*number;
        auto lanes = std::get<1>(*operand);
        for (auto &lane : lanes)
            lane = -lane;
        return lanes;
    }
    if (operands.size() < 3)
        return std::nullopt;
    const auto a = value(operands[1]), b = value(operands[2]);
    if (!a || !b)
        return std::nullopt;
    // numbers and vectors are truthy
    if (operation == LiftedOperation::OR)
        return a;
    if (operation == LiftedOperation::AND)
        return b;
    return FoldBinary(operation, *a, *b);
}

// The first `count` returns of a branch-free callee run on constant arguments, folded the way the compiler folds an inlined call.
static std::optional<std::vector<FoldValue>>
FoldCall(const std::vector<const LiftedInstruction *> &body, const std::vector<LuauConstant> &constants, std::span<const std::optional<FoldValue>> arguments, int32_t count) {
    std::array<std::optional<FoldValue>, 256> registers{};
    std::ranges::copy(arguments, registers.begin());
    for (const auto *instruction : body) {
        const auto &operands = instruction->operands;
        const auto operation = BaseOperation(instruction->operation);
        if (operation == LiftedOperation::RETURN) {
            if (operands.size() < 2 || (operands[1].value.imm.n != 0 && operands[1].value.imm.n - 1 < count))
                return std::nullopt;
            std::vector<FoldValue> returned;
            for (int32_t slot = 0; slot < count; ++slot) {
                const auto result = operands[0].value.reg + slot < 256 ? registers[operands[0].value.reg + slot] : std::nullopt;
                if (!result)
                    return std::nullopt;
                returned.push_back(*result);
            }
            return returned;
        }
        if (operands.size() < 2 || operands[0].type != LiftedOperandType::Register)
            return std::nullopt;
        auto &target = registers[operands[0].value.reg];
        target = Evaluate(*instruction, registers, constants);
        if (!target && operation != LiftedOperation::LOAD && operation != LiftedOperation::MOVE)
            return std::nullopt;
    }
    return std::nullopt;
}

static std::optional<int32_t> LoadedInteger(const LiftedInstruction &instruction) {
    if (instruction.operation != LiftedOperation::LOAD || instruction.operands.size() < 2)
        return std::nullopt;
    const auto &source = instruction.operands[1];
    if (source.type == LiftedOperandType::ImmediateInteger)
        return source.value.imm.n;
    if (source.type == LiftedOperandType::ImmediateConstant && source.value.imm.k >= 0) {
        // numeric constants are folded by the caller's pool lookup; out of range stays unresolved
        return std::nullopt;
    }
    return std::nullopt;
}

// A counted helper loop inlined with a constant bound is unrolled into straight-line loads and
// accumulation. Rebuild the call from the repeated table indices and the callee's loop shape.
static std::optional<Recovery> RecoverUnrolledAccumulation(
    std::span<const LiftedFunction *const> chain, const DeserializedFunction *callee, const LiftedFunction &calleeFunction,
    const std::vector<LiftedInstruction> &instructions, const std::vector<const LiftedInstruction *> &body, int32_t source, int32_t lo, int32_t hi,
    RecoveryState &state
) {
    if (callee->numparams != 2 || body.size() < 5)
        return std::nullopt;
    const auto &calleeBody = calleeFunction.instructions;
    size_t prep = calleeBody.size(), loop = calleeBody.size();
    for (size_t at = 0; at < calleeBody.size(); ++at) {
        if (calleeBody[at].operation == LiftedOperation::FORNPREP && prep == calleeBody.size())
            prep = at;
        else if (calleeBody[at].operation == LiftedOperation::FORNLOOP && prep != calleeBody.size() && loop == calleeBody.size())
            loop = at;
    }
    if (prep + 2 >= loop || loop >= calleeBody.size() || calleeBody[loop].operands.empty())
        return std::nullopt;
    const int32_t controlBase = calleeBody[prep].operands[0].value.reg;
    if (controlBase + 2 >= 256 || calleeBody[prep].operands.size() < 2)
        return std::nullopt;
    // only the canonical `for i = 1, n, 1` window (limit, step=1, index=1) is inferred from repetition count
    const LiftedInstruction *stepInit = nullptr, *indexInit = nullptr;
    for (size_t at = 0; at < prep; ++at) {
        const auto &inst = calleeBody[at];
        if (inst.operands.empty() || inst.operands[0].type != LiftedOperandType::Register)
            continue;
        if (inst.operands[0].value.reg == controlBase + 1)
            stepInit = &inst;
        else if (inst.operands[0].value.reg == controlBase + 2)
            indexInit = &inst;
    }
    if (!stepInit || !indexInit || LoadedInteger(*stepInit) != 1 || LoadedInteger(*indexInit) != 1)
        return std::nullopt;
    // the callee itself must be the single-table accumulation loop this unrolled body stands for
    const LiftedInstruction *calleeLoad = nullptr, *calleeGet = nullptr, *calleeAdd = nullptr;
    for (size_t at = 0; at < prep; ++at)
        if (calleeBody[at].operation == LiftedOperation::LOAD && LoadedInteger(calleeBody[at]) == 0)
            calleeLoad = &calleeBody[at];
    for (size_t at = prep + 1; at < loop; ++at) {
        const auto op = calleeBody[at].operation;
        if (op == LiftedOperation::NOP)
            continue;
        if (op == LiftedOperation::GETTABLE && !calleeGet)
            calleeGet = &calleeBody[at];
        else if (op == LiftedOperation::ADD && !calleeAdd)
            calleeAdd = &calleeBody[at];
        else
            return std::nullopt;
    }
    if (!calleeLoad || !calleeGet || !calleeAdd || calleeBody[loop + 1].operation != LiftedOperation::RETURN)
        return std::nullopt;
    const int32_t accum = calleeLoad->operands[0].value.reg;
    if (calleeAdd->operands.size() < 3 || calleeAdd->operands[0].value.reg != accum || calleeBody[loop + 1].operands[0].value.reg != accum)
        return std::nullopt;

    const int32_t bodyAccum = body.front()->operands[0].value.reg;
    if (LoadedInteger(*body.front()) != 0)
        return std::nullopt;
    size_t at = 1;
    int32_t tableReg = -1;
    int32_t iterations = 0;
    for (; at + 1 < body.size(); at += 2) {
        const auto &get = *body[at];
        const auto &add = *body[at + 1];
        if (get.operation != LiftedOperation::GETTABLEN || add.operation != LiftedOperation::ADD || get.operands.size() < 3 || add.operands.size() < 3)
            break;
        const auto index = get.operands[2].type == LiftedOperandType::ImmediateInteger ? std::optional<int32_t>{get.operands[2].value.imm.n} : std::nullopt;
        if (!index || *index != iterations || get.operands[1].type != LiftedOperandType::Register)
            return std::nullopt;
        if (tableReg < 0)
            tableReg = get.operands[1].value.reg;
        else if (get.operands[1].value.reg != tableReg)
            return std::nullopt;
        const int32_t temp = get.operands[0].value.reg;
        if (add.operands[0].value.reg != bodyAccum || add.operands[1].value.reg != bodyAccum || add.operands[2].value.reg != temp)
            return std::nullopt;
        ++iterations;
    }
    if (iterations == 0 || at + 1 != body.size() || body[at]->operation != LiftedOperation::MOVE || body[at]->operands.size() < 2 ||
        body[at]->operands[0].type != LiftedOperandType::Register || body[at]->operands[1].type != LiftedOperandType::Register ||
        body[at]->operands[1].value.reg != bodyAccum)
        return std::nullopt;
    const int32_t result = body[at]->operands[0].value.reg;
    const auto closure = EnsureClosure(chain, callee, lo, state, true);
    if (!closure)
        return std::nullopt;
    int32_t frame = 0;
    for (const auto &instruction : instructions)
        for (const auto &operand : instruction.operands)
            if (operand.type == LiftedOperandType::Register)
                frame = std::max(frame, static_cast<int32_t>(operand.value.reg) + 1);
    if (frame + 3 > 255)
        return std::nullopt;
    Recovery recovery{lo, hi, source, {}};
    recovery.code.push_back(closure->upvalue ? LiftedInstruction{LiftedOperation::GETUPVAL, -1, {Register(frame), Integer(closure->index)}}
                                             : LiftedInstruction{LiftedOperation::MOVE, -1, {Register(frame), Register(closure->index)}});
    recovery.code.push_back(LiftedInstruction{LiftedOperation::MOVE, -1, {Register(frame + 1), Register(tableReg)}});
    recovery.code.push_back(LiftedInstruction{LiftedOperation::LOAD, -1, {Register(frame + 2), Integer(iterations)}});
    recovery.code.push_back(LiftedInstruction{LiftedOperation::CALL, -1, {Register(frame), Integer(3), Integer(2)}});
    recovery.code.push_back(LiftedInstruction{LiftedOperation::MOVE, -1, {Register(result), Register(frame)}});
    return recovery;
}

static std::optional<Recovery> RecoverRegion(
    const AnalyzedFunction &analyzed, RecoveryCache &cache, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map,
    RecoveryState &state, int32_t source, int32_t lo, int32_t hi, int32_t frame
) {
    const auto &sources = map.sources;
    const auto *callee = sources[source].function;
    const auto liftedCallee = map.lifted.find(callee);
    if (liftedCallee == map.lifted.end() || callee->isvararg)
        return std::nullopt;
    const auto &function = *analyzed.lpLiftedFunction;
    const auto &instructions = function.instructions;

    // a callee that inlines other functions leaves their bodies beside this one as regions of their own, unless recovered as calls
    const auto &calleeScan = CalleeScan(cache, *liftedCallee->second, state, map);
    if (calleeScan.nested)
        return std::nullopt;

    // the jump closing the caller's `if` arm can carry the body's last line, and so can the prep of the loop the call feeds
    const auto leavesBody = [](LiftedOperation operation) {
        return operation == LiftedOperation::JUMP || operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_NEXT ||
               operation == LiftedOperation::FORGPREP_INEXT || operation == LiftedOperation::FORNPREP;
    };
    while (hi >= lo && leavesBody(instructions[hi].operation)) {
        const auto target = JumpTarget(instructions[hi]);
        if (!target || (*target >= lo && *target <= hi + 1))
            break;
        --hi;
    }
    // so can the caller's test of the call's value (`if f(x) then`); padding after the body's last instruction stays with it,
    // since the body's own exits jump past it
    int32_t last = hi;
    while (last > lo && instructions[last].operation == LiftedOperation::NOP)
        --last;
    if (last > lo && (instructions[last].operation == LiftedOperation::JUMPIF || instructions[last].operation == LiftedOperation::JUMPIFNOT ||
                      instructions[last].operation == LiftedOperation::JUMPXEQK))
        if (const auto target = JumpTarget(instructions[last]); target && (*target < lo || *target > hi + 1))
            hi = last - 1;
    if (hi < lo)
        return std::nullopt;

    // `return f()` inlined: the compiler folds each exit's jump to the caller's return into a copy of that return, and the
    // return itself can keep the body's line; no body returns, so a closing return is the caller's
    for (int32_t tail = hi; tail > lo; --tail)
        if (instructions[tail].operation == LiftedOperation::RETURN) {
            hi = tail - 1;
            break;
        } else if (instructions[tail].operation != LiftedOperation::NOP) {
            break;
        }
    int32_t after = hi + 1;
    while (after < static_cast<int32_t>(instructions.size()) && instructions[after].operation == LiftedOperation::NOP)
        ++after;
    const auto *callerReturn = after < static_cast<int32_t>(instructions.size()) && instructions[after].operation == LiftedOperation::RETURN &&
                                       instructions[after].operands.size() > 1
                                   ? &instructions[after]
                                   : nullptr;
    const auto foldedExit = [&](const LiftedInstruction &instruction) {
        return callerReturn && instruction.operation == LiftedOperation::RETURN && instruction.operands.size() > 1 &&
               instruction.instructionIndex >= lo && instruction.instructionIndex <= hi &&
               instruction.operands[0].value.reg == callerReturn->operands[0].value.reg &&
               instruction.operands[1].value.imm.n == callerReturn->operands[1].value.imm.n;
    };

    // a call carries no control: the body is entered at its head, leaves only to the instruction after it, and returns nothing of the caller's
    for (const auto *instruction : cache.control) {
        const auto target = JumpTarget(*instruction);
        const bool inside = instruction->instructionIndex >= lo && instruction->instructionIndex <= hi;
        if (inside && instruction->operation == LiftedOperation::RETURN && !foldedExit(*instruction))
            return instruction->instructionIndex > lo
                       ? RecoverRegion(analyzed, cache, chain, map, state, source, lo, instruction->instructionIndex - 1, frame)
                       : std::nullopt;
        if (target && (inside ? (*target < lo || *target > hi + 1) : (*target > lo && *target <= hi)))
            return std::nullopt;
    }

    // adjacent bodies of one callee share an origin; the first one's returns jump to where the next one begins
    const auto &calleeHead = calleeScan.body;
    for (const auto *exit : cache.control) {
        const auto split = JumpTarget(*exit);
        if (calleeHead.empty() || exit->operation != LiftedOperation::JUMP || exit->instructionIndex < lo || exit->instructionIndex > hi || !split ||
            *split <= exit->instructionIndex ||
            *split > hi || !InlinesAs(calleeHead.front()->operation, instructions[*split].operation))
            continue;
        const bool closed = std::ranges::none_of(cache.control, [&](const LiftedInstruction *jump) {
            const auto target = JumpTarget(*jump);
            const int32_t at = jump->instructionIndex;
            return target && at >= lo && at <= hi && (at < *split ? *target > *split : *target < *split);
        });
        if (closed)
            if (auto recovery = RecoverRegion(analyzed, cache, chain, map, state, source, lo, *split - 1, frame))
                return recovery;
    }

    std::vector<const LiftedInstruction *> body;
    boost::unordered_flat_set<const LiftedInstruction *> inBody;
    for (int32_t pc = lo; pc <= hi; ++pc) {
        inBody.insert(&instructions[pc]);
        if (instructions[pc].operation != LiftedOperation::NOP)
            body.push_back(&instructions[pc]);
    }
    const auto firstBlock =
        std::ranges::lower_bound(cache.blocks, lo, {}, [](const BasicBlock *block) { return block->lpHead->instructionIndex; });
    for (auto at = firstBlock; at != cache.blocks.end() && (*at)->lpHead->instructionIndex <= hi; ++at) {
        const auto &block = **at;
        const bool reentered = std::ranges::any_of(block.predecessors, [&](uint32_t predecessor) {
            const auto *tail = analyzed.basicBlocks[predecessor].lpTail;
            return tail && tail->instructionIndex >= lo && tail->instructionIndex <= hi;
        });
        if (block.lpHead->instructionIndex > lo || reentered)
            for (const auto &phi : block.phiNodes)
                inBody.insert(&phi);
    }

    const auto &calleeBody = calleeScan.body;
    if (auto unrolled = RecoverUnrolledAccumulation(chain, callee, *liftedCallee->second, instructions, body, source, lo, hi, state))
        return unrolled;

    // the inlined body is the callee's code with constant arguments folded and dead arms dropped: align the two by operation
    const size_t m = calleeBody.size(), n = body.size();
    if (n == 0 || m * n > (1u << 18))
        return std::nullopt;
    // intern each operand's literal key once; the alignment would otherwise build it for every cell pair
    std::unordered_map<std::string, int32_t> literalIds;
    const auto literalId = [&](const LiftedInstruction &instruction, size_t index, const DeserializedFunction &owner) {
        const auto key = OperandKey(instruction, index, owner);
        if (!key)
            return int32_t{-1};
        return literalIds.emplace(*key, static_cast<int32_t>(literalIds.size())).first->second;
    };
    std::vector<size_t> calleeLiteralAt(m), bodyLiteralAt(n);
    std::vector<int32_t> calleeLiterals, bodyLiterals;
    for (size_t a = 0; a < m; ++a) {
        calleeLiteralAt[a] = calleeLiterals.size();
        for (size_t index = 0; index < calleeBody[a]->operands.size(); ++index)
            calleeLiterals.push_back(literalId(*calleeBody[a], index, *callee));
    }
    for (size_t b = 0; b < n; ++b) {
        bodyLiteralAt[b] = bodyLiterals.size();
        for (size_t index = 0; index < body[b]->operands.size(); ++index)
            bodyLiterals.push_back(literalId(*body[b], index, *function.lpDeserialized));
    }
    // a literal the callee loads is the same literal inlined, so arms differing only in it align to the right one
    const auto same = [&](size_t a, size_t b) {
        if (foldedExit(*body[b]))
            return false;
        const auto calleeOperation = BaseOperation(calleeBody[a]->operation);
        const auto bodyOperation = BaseOperation(body[b]->operation);
        // `if c then return end` inlined with its result unused is one test jumping out of the body: `if not c then <exit>`
        const auto guardReturn = [&] {
            if (NegatedTest(calleeOperation) != bodyOperation || a + 1 >= m || calleeBody[a + 1]->operation != LiftedOperation::RETURN ||
                JumpTarget(*body[b]) != hi + 1)
                return false;
            const auto target = JumpTarget(*calleeBody[a]);
            return target && *target > calleeBody[a + 1]->instructionIndex && (a + 2 >= m || *target <= calleeBody[a + 2]->instructionIndex);
        };
        if (!(InlinesAs(calleeOperation, bodyOperation) || guardReturn()) || AlignedOperands(*calleeBody[a]) != AlignedOperands(*body[b]))
            return false;
        // `% 9973` inlined stays `% 9973`; the caller's own `% 256` after the body is not the callee's op
        for (size_t index = 0; index < calleeBody[a]->operands.size(); ++index)
            if (calleeBody[a]->operands[index].type == LiftedOperandType::ImmediateConstant)
                if (const auto calleeConstant = calleeLiterals[calleeLiteralAt[a] + index],
                    bodyConstant = bodyLiterals[bodyLiteralAt[b] + index];
                    calleeConstant >= 0 && bodyConstant >= 0 && calleeConstant != bodyConstant)
                    return false;
        // a select's test opcode and literal arms are the callee's own; only a parameter arm can turn into something else
        if (calleeOperation == LiftedOperation::CONDVALUE && calleeBody[a]->operands.size() >= 3)
            for (size_t index = calleeBody[a]->operands.size() - 3; index < calleeBody[a]->operands.size(); ++index)
                if (const auto calleeLiteral = calleeLiterals[calleeLiteralAt[a] + index];
                    calleeLiteral >= 0 && calleeLiteral != bodyLiterals[bodyLiteralAt[b] + index])
                    return false;
        if (calleeOperation != LiftedOperation::LOAD || calleeBody[a]->operands.size() < 2)
            return true;
        const auto calleeLiteral = calleeLiterals[calleeLiteralAt[a] + 1];
        return calleeLiteral < 0 || calleeLiteral == bodyLiterals[bodyLiteralAt[b] + 1];
    };
    std::vector<uint16_t> lengths((m + 1) * (n + 1), 0);
    const auto length = [&](size_t a, size_t b) -> uint16_t & { return lengths[a * (n + 1) + b]; };
    for (size_t a = m; a-- > 0;)
        for (size_t b = n; b-- > 0;)
            length(a, b) = same(a, b) ? static_cast<uint16_t>(length(a + 1, b + 1) + 1) : (std::max)(length(a + 1, b), length(a, b + 1));
    std::vector<int32_t> matchOf(m, -1);
    std::vector<bool> bodyMatched(n, false);
    for (size_t a = 0, b = 0; a < m && b < n;) {
        if (same(a, b) && length(a, b) == length(a + 1, b + 1) + 1) {
            matchOf[a] = static_cast<int32_t>(b);
            bodyMatched[b] = true;
            ++a, ++b;
        } else if (length(a + 1, b) >= length(a, b + 1)) {
            ++a;
        } else {
            ++b;
        }
    }
    // one inlined body runs one path through the callee: aligning instructions from arms that exclude each other is no call
    {
        std::vector<uint8_t> seen;
        std::vector<size_t> work;
        const auto reaches = [&](const auto &code, size_t from, size_t to) {
            const auto indexAt = [&](int32_t pc) {
                return static_cast<size_t>(std::ranges::lower_bound(code, pc, {}, [](const LiftedInstruction *instruction) { return instruction->instructionIndex; }) -
                                           code.begin());
            };
            seen.assign(code.size(), 0);
            work.assign(1, from);
            while (!work.empty()) {
                const size_t at = work.back();
                work.pop_back();
                const auto *instruction = code[at];
                const auto step = [&](size_t next) {
                    if (next == to)
                        return true;
                    if (next < code.size() && !seen[next]) {
                        seen[next] = 1;
                        work.push_back(next);
                    }
                    return false;
                };
                if (const auto target = JumpTarget(*instruction); target && step(indexAt(*target)))
                    return true;
                if (instruction->operation != LiftedOperation::RETURN && instruction->operation != LiftedOperation::JUMP && step(at + 1))
                    return true;
            }
            return false;
        };
        for (size_t a = 0, previous = m; a < m; ++a) {
            if (matchOf[a] < 0)
                continue;
            if (previous < m && !reaches(calleeBody, previous, a) &&
                reaches(body, static_cast<size_t>(matchOf[previous]), static_cast<size_t>(matchOf[a])))
                return std::nullopt;
            previous = a;
        }
    }
    const auto works = Works;
    // unless the line info marks the loads as the callee's: its arguments are then solved back from the constants left
    const bool foldedBody =
        std::ranges::any_of(calleeBody, [&](const LiftedInstruction *instruction) { return works(*instruction); }) &&
        std::ranges::none_of(std::views::iota(size_t{0}, m), [&](size_t a) { return matchOf[a] >= 0 && works(*calleeBody[a]); });
    const auto foldedLoad = [&](const LiftedInstruction *instruction) {
        return instruction->operation == LiftedOperation::LOAD && instruction->operands.size() > 1 &&
               FoldLiteral(instruction->operands[1], function.lpDeserialized->constants).has_value();
    };
    // the caller's fastcall reading the result carries the argument's line
    if (const auto other = std::ranges::find_if_not(body, foldedLoad); foldedBody && other != body.end() && other != body.begin())
        return RecoverRegion(analyzed, cache, chain, map, state, source, lo, (*other)->instructionIndex - 1, frame);
    if (foldedBody && ((!map.hasLineInfo && !cache.folded) || !std::ranges::all_of(body, foldedLoad) ||
                       std::ranges::any_of(calleeBody, [](const LiftedInstruction *instruction) { return JumpTarget(*instruction).has_value(); })))
        return std::nullopt;
    // without line info, callee work a constant argument folded away: straight arithmetic on parameters and literals, and the
    // values the body loads in its place, checked once the arguments are bound
    std::vector<int8_t> constantWork;
    std::vector<std::pair<size_t, FoldValue>> foldedReads;
    // a region found by alignment alone must carry most of the callee's work, and more than one plain operation of it
    if (cache.inferred && !foldedBody) {
        const auto distinctive = [](LiftedOperation operation) {
            switch (operation) {
            case LiftedOperation::CALL:
            case LiftedOperation::CALLFB:
            case LiftedOperation::NAMECALL:
            case LiftedOperation::NEWCLOSURE:
            case LiftedOperation::DUPCLOSURE:
            case LiftedOperation::GETIMPORT:
            case LiftedOperation::GETGLOBAL:
            case LiftedOperation::SETGLOBAL:
            case LiftedOperation::NEWTABLE:
            case LiftedOperation::DUPTABLE:
                return true;
            default:
                return false;
            }
        };
        const bool straight = std::ranges::none_of(calleeBody, [](const LiftedInstruction *instruction) { return JumpTarget(*instruction).has_value(); });
        constantWork.assign(m, -1);
        // std::function: Linux clang 18 crashes in codegen on a capturing deducing-this lambda here
        const std::function<bool(size_t)> constantIn = [&](size_t a) -> bool {
            if (constantWork[a] >= 0)
                return constantWork[a] == 1;
            constantWork[a] = 0;
            const auto &instruction = *calleeBody[a];
            if (!straight || matchOf[a] >= 0 || !Evaluates(instruction.operation) || instruction.operands.empty() ||
                instruction.operands[0].type != LiftedOperandType::Register)
                return false;
            for (size_t index = 1; index < instruction.operands.size(); ++index) {
                if (instruction.operands[index].type != LiftedOperandType::Register || SSABuilder::GetRegisterAccess(instruction, index) != AccessType::Read)
                    continue;
                int32_t reg = instruction.operands[index].value.reg;
                bool resolved = false;
                for (size_t at = a; at-- > 0 && !resolved;) {
                    const auto &writer = *calleeBody[at];
                    if (!Writes(writer).test(reg))
                        continue;
                    if (writer.operation == LiftedOperation::MOVE && writer.operands.size() > 1 && writer.operands[1].type == LiftedOperandType::Register) {
                        reg = writer.operands[1].value.reg;
                        continue;
                    }
                    if (!(writer.operation == LiftedOperation::LOAD && writer.operands.size() > 1 && calleeLiterals[calleeLiteralAt[at] + 1] >= 0) && !constantIn(at))
                        return false;
                    resolved = true;
                }
                if (!resolved && reg >= callee->numparams)
                    return false;
            }
            constantWork[a] = 1;
            return true;
        };
        // every value the callee reads must come from the same place in the region: a parameter bound to one argument, the local
        // an upvalue names, the same literal, or the matched operation
        enum class Kind : uint8_t { Parameter, Local, Literal, Operation, Unknown };
        using Origin = std::tuple<Kind, int32_t, int32_t>;
        const size_t callerLevel = chain.size() - 1;
        const auto calleeLocal = [&](int32_t upvalue) -> Origin {
            for (size_t level = 0; level < chain.size(); ++level)
                if (SoleCreation(*chain[level], callee))
                    if (const auto local = CapturedLocal(chain, level, callee, upvalue))
                        return {Kind::Local, static_cast<int32_t>(local->first), local->second};
            return {Kind::Unknown, 0, 0};
        };
        const auto callerLocal = [&](int32_t upvalue) -> Origin {
            if (callerLevel > 0)
                if (const auto local = CapturedLocal(chain, callerLevel - 1, chain.back()->lpDeserialized, upvalue))
                    return {Kind::Local, static_cast<int32_t>(local->first), local->second};
            return {Kind::Unknown, 0, 0};
        };
        const auto calleeOrigin = [&](size_t at, int32_t reg) -> Origin {
            while (at-- > 0) {
                const auto &writer = *calleeBody[at];
                if (!Writes(writer).test(reg))
                    continue;
                if (writer.operation == LiftedOperation::MOVE && writer.operands.size() > 1 && writer.operands[1].type == LiftedOperandType::Register) {
                    reg = writer.operands[1].value.reg;
                    continue;
                }
                if (writer.operation == LiftedOperation::LOAD && writer.operands.size() > 1 && calleeLiterals[calleeLiteralAt[at] + 1] >= 0)
                    return {Kind::Literal, calleeLiterals[calleeLiteralAt[at] + 1], 0};
                if (writer.operation == LiftedOperation::GETUPVAL && writer.operands.size() > 1)
                    return calleeLocal(writer.operands[1].value.imm.n);
                return {Kind::Operation, static_cast<int32_t>(at), 0};
            }
            return reg < callee->numparams ? Origin{Kind::Parameter, reg, 0} : Origin{Kind::Unknown, 0, 0};
        };
        const auto callerOrigin = [&](size_t at, int32_t reg) -> Origin {
            while (at-- > 0) {
                const auto &writer = *body[at];
                if (!Writes(writer).test(reg))
                    continue;
                if (writer.operation == LiftedOperation::MOVE && writer.operands.size() > 1 && writer.operands[1].type == LiftedOperandType::Register) {
                    reg = writer.operands[1].value.reg;
                    continue;
                }
                if (writer.operation == LiftedOperation::LOAD && writer.operands.size() > 1 && bodyLiterals[bodyLiteralAt[at] + 1] >= 0)
                    return {Kind::Literal, bodyLiterals[bodyLiteralAt[at] + 1], 0};
                if (writer.operation == LiftedOperation::GETUPVAL && writer.operands.size() > 1)
                    return callerLocal(writer.operands[1].value.imm.n);
                return {Kind::Operation, static_cast<int32_t>(at), 0};
            }
            return {Kind::Local, static_cast<int32_t>(callerLevel), reg};
        };
        std::unordered_map<int32_t, Origin> arguments;
        const auto agrees = [&](const Origin &expected, const Origin &found) {
            switch (std::get<0>(expected)) {
            case Kind::Parameter: {
                if (std::get<0>(found) == Kind::Unknown || (std::get<0>(found) == Kind::Operation && bodyMatched[std::get<1>(found)]))
                    return false;
                const auto [entry, inserted] = arguments.emplace(std::get<1>(expected), found);
                return inserted || entry->second == found;
            }
            case Kind::Operation:
                return matchOf[std::get<1>(expected)] >= 0 && found == Origin{Kind::Operation, matchOf[std::get<1>(expected)], 0};
            case Kind::Unknown:
                return false;
            default:
                return expected == found;
            }
        };
        // an upvalue store into the caller's own local inlines as the matched operation writing that local's register
        const auto storesLocal = [&](size_t a) {
            const auto &store = *calleeBody[a];
            if (store.operation != LiftedOperation::SETUPVAL || store.operands.size() < 2 || store.operands[0].type != LiftedOperandType::Register)
                return false;
            const auto local = calleeLocal(store.operands[1].value.imm.n);
            if (std::get<0>(local) != Kind::Local || std::get<1>(local) != static_cast<int32_t>(callerLevel))
                return false;
            int32_t reg = store.operands[0].value.reg;
            for (size_t at = a; at-- > 0;) {
                const auto &writer = *calleeBody[at];
                if (!Writes(writer).test(reg))
                    continue;
                if (writer.operation == LiftedOperation::MOVE && writer.operands.size() > 1 && writer.operands[1].type == LiftedOperandType::Register) {
                    reg = writer.operands[1].value.reg;
                    continue;
                }
                return matchOf[at] >= 0 && Writes(*body[matchOf[at]]).test(std::get<2>(local));
            }
            return false;
        };
        size_t calleeWork = 0, matchedWork = 0, evidence = 0, tolerated = 0, distinct = 0;
        for (size_t a = 0; a < m; ++a) {
            if (!works(*calleeBody[a]))
                continue;
            ++calleeWork;
            // calls and closures never fold away, so a body missing one is another body or none
            if (matchOf[a] < 0 && distinctive(calleeBody[a]->operation) && calleeBody[a]->operation != LiftedOperation::GETIMPORT &&
                calleeBody[a]->operation != LiftedOperation::GETGLOBAL)
                return std::nullopt;
            if (matchOf[a] < 0) {
                const bool missing = constantIn(a) || storesLocal(a);
                matchedWork += missing;
                tolerated += missing;
                continue;
            }
            ++matchedWork;
            distinct += distinctive(calleeBody[a]->operation);
            evidence += distinctive(calleeBody[a]->operation) ? 2 : 1;
        }
        // without line info nothing else shows which work the compiler folded away, so the rest of it must be there; arithmetic
        // alone then reads the same as the caller's own statement, so a call or a constructor must show too
        if (evidence < 2 || matchedWork < calleeWork || (tolerated > 0 && distinct == 0))
            return std::nullopt;
        const auto nextMatchedAt = [&](const auto &code, int32_t pc, const auto &matched) {
            size_t at = static_cast<size_t>(
                std::ranges::lower_bound(code, pc, {}, [](const LiftedInstruction *instruction) { return instruction->instructionIndex; }) - code.begin()
            );
            while (at < code.size() && !matched(at))
                ++at;
            return at;
        };
        for (size_t a = 0; a < m; ++a) {
            if (matchOf[a] < 0)
                continue;
            const auto b = static_cast<size_t>(matchOf[a]);
            const auto calleeTarget = JumpTarget(*calleeBody[a]);
            const auto bodyTarget = JumpTarget(*body[b]);
            if (!calleeTarget || !bodyTarget || BaseOperation(calleeBody[a]->operation) != BaseOperation(body[b]->operation))
                continue;
            const size_t calleeNext = nextMatchedAt(calleeBody, *calleeTarget, [&](size_t at) { return matchOf[at] >= 0; });
            const size_t bodyNext = nextMatchedAt(body, *bodyTarget, [&](size_t at) { return bodyMatched[at]; });
            if (calleeNext < m ? static_cast<int32_t>(bodyNext) != matchOf[calleeNext] : bodyNext < n)
                return std::nullopt;
        }
        for (size_t a = 0; a < m; ++a) {
            if (matchOf[a] < 0)
                continue;
            const auto b = static_cast<size_t>(matchOf[a]);
            const auto &instruction = *calleeBody[a];
            const auto &mapped = *body[b];
            const auto read =[&](int32_t reg, const LiftedOperand &operand, int32_t literal) {
                const Origin found = operand.type == LiftedOperandType::Register ? callerOrigin(b, operand.value.reg)
                                     : literal >= 0                              ? Origin{Kind::Literal, literal, 0}
                                                                                 : Origin{Kind::Unknown, 0, 0};
                const Origin expected = calleeOrigin(a, reg);
                if (std::get<0>(expected) != Kind::Operation || constantWork[std::get<1>(expected)] != 1)
                    return agrees(expected, found);
                // folded work reads as the constant it folded to
                std::optional<FoldValue> value;
                if (operand.type != LiftedOperandType::Register)
                    value = FoldLiteral(operand, function.lpDeserialized->constants);
                else if (std::get<0>(found) == Kind::Literal)
                    for (int32_t from = operand.value.reg, at = static_cast<int32_t>(b); at-- > 0;) {
                        const auto &writer = *body[at];
                        if (!Writes(writer).test(from))
                            continue;
                        if (writer.operation == LiftedOperation::MOVE && writer.operands.size() > 1 && writer.operands[1].type == LiftedOperandType::Register) {
                            from = writer.operands[1].value.reg;
                            continue;
                        }
                        if (writer.operation == LiftedOperation::LOAD && writer.operands.size() > 1)
                            value = FoldLiteral(writer.operands[1], function.lpDeserialized->constants);
                        break;
                    }
                if (!value)
                    return false;
                foldedReads.emplace_back(static_cast<size_t>(std::get<1>(expected)), *value);
                return true;
            };
            for (size_t index = 0; index < instruction.operands.size(); ++index) {
                const auto &operand = instruction.operands[index];
                const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
                if (operand.type == LiftedOperandType::Register && (access == AccessType::Read || access == AccessType::ReadWrite) &&
                    !read(operand.value.reg, SourceOperand(mapped, index), bodyLiterals[bodyLiteralAt[b] + index]))
                    return std::nullopt;
            }
            const auto operation = BaseOperation(instruction.operation);
            if (operation == LiftedOperation::CALL && instruction.operands.size() > 1) {
                const int32_t count = instruction.operands[1].value.imm.n;
                if (count != mapped.operands[1].value.imm.n)
                    return std::nullopt;
                for (int32_t argument = 1; argument < count; ++argument)
                    if (!read(instruction.operands[0].value.reg + argument, Register(mapped.operands[0].value.reg + argument), -1))
                        return std::nullopt;
            }
            if (operation == LiftedOperation::SETUPVAL && instruction.operands.size() > 1 &&
                (std::get<0>(calleeLocal(instruction.operands[1].value.imm.n)) == Kind::Unknown ||
                 calleeLocal(instruction.operands[1].value.imm.n) != callerLocal(mapped.operands[1].value.imm.n)))
                return std::nullopt;
            if (operation == LiftedOperation::GETUPVAL && instruction.operands.size() > 1) {
                const auto local = calleeLocal(instruction.operands[1].value.imm.n);
                const auto source = BaseOperation(mapped.operation) == LiftedOperation::GETUPVAL ? callerLocal(mapped.operands[1].value.imm.n)
                                                                                                 : callerOrigin(b, mapped.operands[1].value.reg);
                if (std::get<0>(local) == Kind::Unknown || local != source)
                    return std::nullopt;
            }
        }
        // a copy or load ahead of the body is argument setup only if the body reads it; otherwise it is the caller's own
        const auto readsRegister = [](const LiftedInstruction &instruction, int32_t reg) {
            for (size_t index = 0; index < instruction.operands.size(); ++index) {
                const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
                if (instruction.operands[index].type == LiftedOperandType::Register && instruction.operands[index].value.reg == reg &&
                    (access == AccessType::Read || access == AccessType::ReadWrite))
                    return true;
            }
            const auto operation = BaseOperation(instruction.operation);
            if (operation != LiftedOperation::CALL || instruction.operands.size() < 2)
                return false;
            const int32_t base = instruction.operands[0].value.reg, count = instruction.operands[1].value.imm.n;
            return reg > base && (count == 0 || reg < base + count);
        };
        for (size_t b = 0; b < n && !bodyMatched[b]; ++b) {
            if (body[b]->operation != LiftedOperation::MOVE && body[b]->operation != LiftedOperation::LOAD)
                continue;
            const int32_t reg = body[b]->operands[0].value.reg;
            bool feeds = false;
            for (size_t c = b + 1; c < n; ++c) {
                if (readsRegister(*body[c], reg)) {
                    feeds = bodyMatched[c] || body[c]->operation == LiftedOperation::MOVE;
                    break;
                }
                if (Writes(*body[c]).test(reg))
                    break;
            }
            if (!feeds)
                return std::nullopt;
        }
    }
    // returns become copies into the call's target and jumps past the body
    size_t matchedEnd = n;
    while (matchedEnd > 0 && !bodyMatched[matchedEnd - 1])
        --matchedEnd;
    // past its last matched operation the callee writes an upvalue only by a SETUPVAL; a copy into a captured local there is the caller's
    std::bitset<256> capturedLocals;
    if (const auto creation = SoleCreation(function, callee))
        for (size_t pc = static_cast<size_t>(*creation) + 1; pc < instructions.size() && instructions[pc].operation == LiftedOperation::CAPTURE; ++pc)
            if (instructions[pc].operands[0].value.imm.n != 2)
                capturedLocals.set(instructions[pc].operands[1].value.reg);
    size_t calleeEnd = m;
    while (calleeEnd > 0 && matchOf[calleeEnd - 1] < 0)
        --calleeEnd;
    const bool tailSetsUpvalue = std::any_of(calleeBody.begin() + static_cast<std::ptrdiff_t>(calleeEnd), calleeBody.end(),
                                             [](const LiftedInstruction *instruction) { return instruction->operation == LiftedOperation::SETUPVAL; });
    const auto callerCopy = [&](size_t b) {
        return b >= matchedEnd && !tailSetsUpvalue && body[b]->operation == LiftedOperation::MOVE && capturedLocals.test(body[b]->operands[0].value.reg);
    };
    // a capture a recovery added to a closure the body creates goes with the body
    const auto addedCapture = [&](size_t b) {
        const auto creation = AddedCaptureCreation(function, static_cast<size_t>(body[b]->instructionIndex), state, map);
        return creation && static_cast<int32_t>(*creation) >= lo;
    };
    for (size_t b = 0; b < n; ++b)
        if (!bodyMatched[b] && !foldedExit(*body[b]) && !addedCapture(b) && (callerCopy(b) || (body[b]->operation != LiftedOperation::MOVE && body[b]->operation != LiftedOperation::JUMP &&
                                                  body[b]->operation != LiftedOperation::LOAD && body[b]->operation != LiftedOperation::LOADNJUMP))) {
            // the caller's own work after an inlined call in the same expression keeps the callee's line; it is not body
            // a call rebuilt from a body nested in this one is this body's own work while the callee still lacks one of its calls
            const auto at = static_cast<size_t>(body[b]->instructionIndex);
            const bool nestedCall = at < function.recoveredCallAt.size() && function.recoveredCallAt[at] >= 0 &&
                                    std::ranges::any_of(std::views::iota(size_t{0}, m), [&](size_t a) {
                                        return matchOf[a] < 0 && (calleeBody[a]->operation == LiftedOperation::CALL || calleeBody[a]->operation == LiftedOperation::CALLFB);
                                    });
            if (b >= matchedEnd && body[b]->instructionIndex > lo && !nestedCall) {
                if (auto recovery = RecoverRegion(analyzed, cache, chain, map, state, source, lo, body[b]->instructionIndex - 1, frame))
                    return recovery;
                // the next body of the same callee can follow on the same line: its argument setup is not this body's return copy
                if (matchedEnd > 0 && matchedEnd < b)
                    return RecoverRegion(analyzed, cache, chain, map, state, source, lo, body[matchedEnd]->instructionIndex - 1, frame);
            }
            return std::nullopt;
        }
    // a callee without branches runs every call it makes: one the body lacks means the body is only part of it
    if (std::ranges::none_of(calleeBody, [](const LiftedInstruction *instruction) { return JumpTarget(*instruction).has_value(); }))
        for (size_t a = 0; a < m; ++a)
            if (matchOf[a] < 0 && calleeBody[a]->operation == LiftedOperation::CALL)
                return std::nullopt;

    const auto &callerConstants = function.lpDeserialized->constants;
    struct Argument {
        std::string key;
        LiftedOperand operand;
    };
    // std::function: Linux clang 18 crashes in codegen on a capturing deducing-this lambda here
    std::function<std::optional<Argument>(const LiftedOperand &)> argumentFrom = [&](const LiftedOperand &operand) -> std::optional<Argument> {
        switch (operand.type) {
        case LiftedOperandType::Register:
            if (const auto *definition = analyzed.GetDefinition(operand); inBody.contains(definition)) {
                // a constant argument the body loads for a register-only operand (`value < low` with `low` = 0)
                if (definition && definition->operation == LiftedOperation::LOAD && definition->operands.size() > 1 &&
                    definition->operands[1].type != LiftedOperandType::Register)
                    return argumentFrom(definition->operands[1]);
                return std::nullopt;
            }
            return Argument{std::format("r{}.{}", operand.value.reg, operand.ssaVersion), Register(operand.value.reg)};
        case LiftedOperandType::ImmediateConstant:
            if (operand.value.imm.k >= 0 && static_cast<size_t>(operand.value.imm.k) < callerConstants.size())
                if (const auto key = ConstantKey(callerConstants[operand.value.imm.k]))
                    return Argument{*key, operand};
            return std::nullopt;
        case LiftedOperandType::ImmediateInteger:
            return Argument{std::format("n{}", static_cast<double>(operand.value.imm.n)), operand};
        case LiftedOperandType::ImmediateBool:
            return Argument{std::format("b{}", operand.value.imm.b), operand};
        case LiftedOperandType::ImmediateNil:
            return Argument{"nil", operand};
        default:
            return std::nullopt;
        }
    };
    // a callee constant the caller can load: an immediate, or an equal entry of the caller's own table
    const auto argumentOf = [&](const LuauConstant &constant) -> std::optional<Argument> {
        const auto key = ConstantKey(constant);
        if (!key)
            return std::nullopt;
        LiftedOperand operand{};
        switch (constant.kType) {
        case LUA_TNIL:
            operand.type = LiftedOperandType::ImmediateNil;
            return Argument{*key, operand};
        case LUA_TBOOLEAN:
            operand.type = LiftedOperandType::ImmediateBool;
            operand.value.imm.b = std::get<bool>(constant.constantData);
            return Argument{*key, operand};
        case LUA_TNUMBER:
            if (const double value = std::get<double>(constant.constantData); std::trunc(value) == value && value >= std::numeric_limits<int16_t>::min() &&
                                                                              value <= std::numeric_limits<int16_t>::max() &&
                                                                              !(value == 0 && std::signbit(value)))
                return Argument{*key, Integer(static_cast<int32_t>(value))};
            break;
        default:
            break;
        }
        for (size_t k = 0; k < callerConstants.size(); ++k)
            if (ConstantKey(callerConstants[k]) == key) {
                operand.type = LiftedOperandType::ImmediateConstant;
                operand.value.imm.k = static_cast<int32_t>(k);
                return Argument{*key, operand};
            }
        return std::nullopt;
    };

    // a copied argument the inliner replaced by loading the constant straight into the register its consumer reads
    const auto loadedInstead = [&](size_t a) -> std::optional<Argument> {
        const int32_t copied = calleeBody[a]->operands[0].value.reg;
        for (size_t c = a + 1; c < m; ++c) {
            const auto &consumer = *calleeBody[c];
            if (BaseOperation(consumer.operation) == LiftedOperation::CALL && consumer.operands.size() > 1 && copied > consumer.operands[0].value.reg) {
                if (matchOf[c] < 0)
                    return std::nullopt;
                const auto &call = *body[matchOf[c]];
                const auto uses = analyzed.implicitUses.find(&call);
                const auto slot = static_cast<size_t>(copied - consumer.operands[0].value.reg - 1);
                if (uses == analyzed.implicitUses.end() || slot >= uses->second.size())
                    return std::nullopt;
                LiftedOperand argument = Register(call.operands[0].value.reg + 1 + static_cast<int32_t>(slot));
                argument.ssaVersion = uses->second[slot];
                return argumentFrom(argument);
            }
            for (size_t index = 0; index < consumer.operands.size(); ++index) {
                const AccessType access = SSABuilder::GetRegisterAccess(consumer, index);
                if (consumer.operands[index].type == LiftedOperandType::Register && consumer.operands[index].value.reg == copied &&
                    (access == AccessType::Read || access == AccessType::ReadWrite))
                    return matchOf[c] >= 0 ? argumentFrom(SourceOperand(*body[matchOf[c]], index)) : std::nullopt;
            }
            if (Writes(consumer).test(copied))
                return std::nullopt;
        }
        return std::nullopt;
    };

    const int32_t parameters = callee->numparams;
    std::vector<std::optional<Argument>> bound(parameters);
    const auto bind = [&](int32_t parameter, const Argument &argument) {
        if (!bound[parameter])
            bound[parameter] = argument;
        return bound[parameter]->key == argument.key;
    };
    // a constant the caller's table lacks (the inliner folded away its only use) is appended for the call to load
    const auto encode = [&](const FoldValue &value) -> std::optional<Argument> {
        LuauConstant constant{value.index() == 0 ? LUA_TNUMBER : LUA_TVECTOR};
        if (const auto *number = std::get_if<double>(&value))
            constant.constantData = *number;
        else
            constant.constantData = LuauVectorConstant(std::get<1>(value)[0], std::get<1>(value)[1], std::get<1>(value)[2], std::get<1>(value)[3]);
        if (value.index() == 0)
            if (auto argument = argumentOf(constant))
                return argument;
        auto &constants = function.lpDeserialized->constants;
        for (size_t k = 0; k < constants.size(); ++k) {
            LiftedOperand existing{};
            existing.type = LiftedOperandType::ImmediateConstant;
            existing.value.imm.k = static_cast<int32_t>(k);
            if (const auto literal = FoldLiteral(existing, constants); literal && SameFold(*literal, value))
                return Argument{std::format("k{}", k), existing};
        }
        if (constants.size() >= (1u << 23))
            return std::nullopt;
        constants.push_back(constant);
        LiftedOperand appended{};
        appended.type = LiftedOperandType::ImmediateConstant;
        appended.value.imm.k = static_cast<int32_t>(constants.size() - 1);
        return Argument{std::format("k{}", constants.size() - 1), appended};
    };
    boost::unordered_flat_set<int32_t> written, folded;
    int32_t maxReturns = 0;
    for (size_t a = 0; a < m; ++a) {
        const auto &instruction = *calleeBody[a];
        if (instruction.operation == LiftedOperation::RETURN && instruction.operands.size() > 1)
            maxReturns = instruction.operands[1].value.imm.n == 0 ? 255 : (std::max)(maxReturns, instruction.operands[1].value.imm.n - 1);
        for (size_t index = 0; index < instruction.operands.size(); ++index) {
            const auto &operand = instruction.operands[index];
            const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
            if (operand.type != LiftedOperandType::Register || operand.value.reg >= parameters || written.contains(operand.value.reg) ||
                (access != AccessType::Read && access != AccessType::ReadWrite))
                continue;
            if (matchOf[a] < 0) {
                if (BaseOperation(instruction.operation) != LiftedOperation::JUMPXEQK && FoldedIntoMatched(calleeBody, matchOf, a)) {
                    folded.insert(operand.value.reg);
                    if (const auto argument = instruction.operation == LiftedOperation::MOVE && index == 1 ? loadedInstead(a) : std::nullopt;
                        argument && !bind(operand.value.reg, *argument))
                        return std::nullopt;
                }
                continue;
            }
            const auto argument = argumentFrom(SourceOperand(*body[matchOf[a]], index));
            if (!argument || !bind(operand.value.reg, *argument))
                return std::nullopt;
        }
        // `if parameter == K` folded away while its arm survived: the argument was K
        if (instruction.operation == LiftedOperation::JUMPXEQK && matchOf[a] < 0 && instruction.operands.size() == 4 &&
            instruction.operands[0].value.reg < parameters && !written.contains(instruction.operands[0].value.reg) &&
            instruction.operands[2].type == LiftedOperandType::ImmediateConstant && instruction.operands[3].value.imm.b) {
            const int32_t target = instruction.instructionIndex + instruction.operands[1].value.imm.n;
            size_t next = a + 1;
            while (next < m && matchOf[next] < 0)
                ++next;
            if (next < m && calleeBody[next]->instructionIndex < target && instruction.operands[2].value.imm.k >= 0 &&
                static_cast<size_t>(instruction.operands[2].value.imm.k) < callee->constants.size()) {
                const auto argument = argumentOf(callee->constants[instruction.operands[2].value.imm.k]);
                if (!argument || !bind(instruction.operands[0].value.reg, *argument))
                    return std::nullopt;
            }
        }
        const auto defined = Writes(instruction);
        for (int32_t reg = 0; reg < 256; ++reg)
            if (defined.test(reg))
                written.insert(reg);
    }
    // `return parameter` in an arm: the inliner puts the argument straight into the result where that arm starts
    for (size_t a = 1; a < m; ++a) {
        const auto &ret = *calleeBody[a];
        if (matchOf[a] >= 0 || ret.operation != LiftedOperation::RETURN || ret.operands.size() < 2 || ret.operands[1].value.imm.n != 2 ||
            ret.operands[0].value.reg >= parameters || bound[ret.operands[0].value.reg] || written.contains(ret.operands[0].value.reg))
            continue;
        size_t c = a;
        while (c-- > 0 && matchOf[c] < 0)
            ;
        if (c >= a)
            continue;
        const auto calleeTarget = JumpTarget(*calleeBody[c]), bodyTarget = JumpTarget(*body[matchOf[c]]);
        if (!calleeTarget || !bodyTarget || JumpsAlways(calleeBody[c]->operation))
            continue;
        size_t entry = n;
        if (*calleeTarget == ret.instructionIndex)
            entry = static_cast<size_t>(std::ranges::find_if(body, [&](const LiftedInstruction *instruction) { return instruction->instructionIndex >= *bodyTarget; }) -
                                        body.begin());
        else if (c + 1 == a)
            entry = static_cast<size_t>(matchOf[c]) + 1;
        if (entry >= n || bodyMatched[entry] || (body[entry]->operation != LiftedOperation::LOAD && body[entry]->operation != LiftedOperation::MOVE) ||
            body[entry]->operands.size() < 2)
            continue;
        if (const auto argument = argumentFrom(body[entry]->operands[1]))
            bind(ret.operands[0].value.reg, *argument);
    }
    // `{ k = parameter }` with a constant argument: the inliner folded the store into the template's value for `k`
    for (size_t a = 0; a < m; ++a) {
        const auto &store = *calleeBody[a];
        if (matchOf[a] >= 0 || store.operation != LiftedOperation::SETTABLEKS || store.operands.size() < 3 ||
            store.operands[0].type != LiftedOperandType::Register || store.operands[0].value.reg >= parameters || bound[store.operands[0].value.reg] ||
            store.operands[2].type != LiftedOperandType::ImmediateConstant)
            continue;
        size_t table = a;
        while (table-- > 0 && !(calleeBody[table]->operation == LiftedOperation::DUPTABLE && calleeBody[table]->operands[0].value.reg == store.operands[1].value.reg))
            ;
        if (table >= a || matchOf[table] < 0)
            continue;
        const auto templateOf = [](const std::vector<LuauConstant> &constants, const LiftedOperand &operand) -> const LuauTable * {
            if (operand.type != LiftedOperandType::ImmediateConstant || operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= constants.size())
                return nullptr;
            return std::get_if<LuauTable>(&constants[operand.value.imm.k].constantData);
        };
        const auto *calleeTemplate = templateOf(callee->constants, calleeBody[table]->operands[1]);
        const auto *bodyTemplate = templateOf(callerConstants, body[matchOf[table]]->operands[1]);
        const auto *key = store.operands[2].value.imm.k >= 0 && static_cast<size_t>(store.operands[2].value.imm.k) < callee->constants.size()
                              ? std::get_if<std::string>(&callee->constants[store.operands[2].value.imm.k].constantData)
                              : nullptr;
        if (!calleeTemplate || !bodyTemplate || !key)
            continue;
        const auto valueOf = [&](const LuauTable &shape) -> int32_t {
            const auto at = std::ranges::find(shape.keys, *key);
            const auto index = static_cast<size_t>(at - shape.keys.begin());
            return at == shape.keys.end() ? -2 : index < shape.valueConstantIndices.size() ? shape.valueConstantIndices[index] : -1;
        };
        if (valueOf(*calleeTemplate) != -1 || valueOf(*bodyTemplate) < 0)
            continue;
        LiftedOperand value{};
        value.type = LiftedOperandType::ImmediateConstant;
        value.value.imm.k = valueOf(*bodyTemplate);
        if (const auto argument = argumentFrom(value))
            bind(store.operands[0].value.reg, *argument);
    }
    // a parameter the callee never reads still had its argument evaluated, into a temporary nothing reads
    const auto calleeReads = [&](int32_t parameter) {
        return std::ranges::any_of(liftedCallee->second->instructions, [&](const LiftedInstruction &instruction) {
            for (size_t index = 0; index < instruction.operands.size(); ++index)
                if (instruction.operands[index].type == LiftedOperandType::Register && instruction.operands[index].value.reg == parameter &&
                    SSABuilder::GetRegisterAccess(instruction, index) != AccessType::Write)
                    return true;
            return false;
        });
    };
    int32_t scan = lo - 1;
    for (int32_t parameter = parameters; parameter-- > 0;) {
        if (bound[parameter] || calleeReads(parameter))
            continue;
        while (scan >= 0 && instructions[scan].operation == LiftedOperation::NOP)
            --scan;
        const auto *evaluated = scan >= 0 && (static_cast<size_t>(scan) >= function.inlineOrigin.size() || function.inlineOrigin[scan] < 0) &&
                                        !instructions[scan].operands.empty() && instructions[scan].operands[0].type == LiftedOperandType::Register &&
                                        SSABuilder::GetRegisterAccess(instructions[scan], 0) == AccessType::Write
                                    ? &instructions[scan]
                                    : nullptr;
        const SSARef value = evaluated ? SSARef{evaluated->operands[0].value.reg, evaluated->operands[0].ssaVersion} : SSARef{};
        if (const auto users = evaluated ? analyzed.users.find(value) : analyzed.users.end();
            evaluated && (users == analyzed.users.end() || users->second.empty())) {
            bound[parameter] = Argument{std::format("r{}.{}", value.regIndex, value.version), Register(value.regIndex)};
            --scan;
        } else {
            LiftedOperand nil{};
            nil.type = LiftedOperandType::ImmediateNil;
            bound[parameter] = Argument{"nil", nil};
        }
    }
    // a parameter read only by work the inliner folded (`r2 = radius * radius` became `0.64`): solve it from that constant
    for (int32_t parameter = 0; !foldedBody && parameter < parameters; ++parameter) {
        if (bound[parameter] || !folded.contains(parameter) ||
            std::ranges::any_of(calleeBody, [&](const LiftedInstruction *instruction) { return Writes(*instruction).test(parameter); }))
            continue;
        std::optional<FoldValue> solved;
        bool consistent = true;
        for (size_t a = 0; a < m && consistent; ++a) {
            const auto &work = *calleeBody[a];
            const auto reads = [&](size_t index) {
                return index < work.operands.size() && work.operands[index].type == LiftedOperandType::Register && work.operands[index].value.reg == parameter &&
                       SSABuilder::GetRegisterAccess(work, index) == AccessType::Read;
            };
            if (!std::ranges::any_of(std::views::iota(size_t{1}, work.operands.size()), reads))
                continue;
            const auto operation = BaseOperation(work.operation);
            consistent = matchOf[a] < 0 && work.operands.size() == 3 && work.operands[0].type == LiftedOperandType::Register &&
                         (operation == LiftedOperation::ADD || operation == LiftedOperation::SUB || operation == LiftedOperation::MUL ||
                          operation == LiftedOperation::DIV);
            if (!consistent)
                break;
            // the constant a matched instruction reads in place of this work's result
            std::optional<FoldValue> expected;
            const int32_t result = work.operands[0].value.reg;
            for (size_t c = a + 1; c < m && !expected; ++c) {
                const auto &consumer = *calleeBody[c];
                for (size_t index = 1; index < consumer.operands.size() && !expected; ++index)
                    if (consumer.operands[index].type == LiftedOperandType::Register && consumer.operands[index].value.reg == result &&
                        SSABuilder::GetRegisterAccess(consumer, index) == AccessType::Read && matchOf[c] >= 0) {
                        auto operand = SourceOperand(*body[matchOf[c]], index);
                        if (operand.type == LiftedOperandType::Register)
                            if (const auto *load = analyzed.GetDefinition(operand); load && load->operation == LiftedOperation::LOAD && load->operands.size() > 1)
                                operand = load->operands[1];
                        expected = FoldLiteral(operand, callerConstants);
                        if (!expected)
                            break;
                    }
                if (Writes(consumer).test(result))
                    break;
            }
            const auto side = [&](size_t index) -> std::optional<FoldValue> {
                if (reads(index))
                    return std::nullopt;
                if (work.operands[index].type == LiftedOperandType::Register)
                    return work.operands[index].value.reg < parameters && bound[work.operands[index].value.reg] &&
                                   bound[work.operands[index].value.reg]->operand.type != LiftedOperandType::Register
                               ? FoldLiteral(bound[work.operands[index].value.reg]->operand, callerConstants)
                               : std::nullopt;
                return FoldLiteral(work.operands[index], callee->constants);
            };
            const double *value = expected ? std::get_if<double>(&*expected) : nullptr;
            const auto left = side(1), right = side(2);
            const double *l = left ? std::get_if<double>(&*left) : nullptr, *r = right ? std::get_if<double>(&*right) : nullptr;
            std::optional<double> candidate;
            if (value && reads(1) && reads(2) && operation == LiftedOperation::MUL && *value >= 0)
                candidate = std::sqrt(*value);
            else if (value && reads(1) && r)
                candidate = operation == LiftedOperation::ADD ? *value - *r : operation == LiftedOperation::SUB ? *value + *r : operation == LiftedOperation::MUL ? *value / *r : *value * *r;
            else if (value && reads(2) && l)
                candidate = operation == LiftedOperation::ADD ? *value - *l : operation == LiftedOperation::SUB ? *l - *value : operation == LiftedOperation::MUL ? *value / *l : *l / *value;
            const auto operand = [&](size_t index) -> std::optional<FoldValue> { return reads(index) ? (candidate ? std::optional<FoldValue>(*candidate) : std::nullopt) : side(index); };
            const auto a1 = operand(1), a2 = operand(2);
            const auto refolded = candidate && a1 && a2 ? FoldBinary(operation, *a1, *a2) : std::nullopt;
            consistent = refolded && SameFold(*refolded, *expected) && Fission::IsFiniteDouble(*candidate) && (!solved || SameFold(*solved, *candidate));
            if (consistent)
                solved = *candidate;
        }
        if (consistent && solved)
            if (const auto argument = encode(*solved))
                bound[parameter] = *argument;
    }
    if (!foldedBody && std::ranges::any_of(bound, [](const auto &argument) { return !argument.has_value(); }))
        return std::nullopt;
    // a read the inliner folded (`m - 1` became `1`) took a constant argument; a register binding came from aligning by shape alone
    if (!foldedBody && std::ranges::any_of(folded, [&](int32_t parameter) { return bound[parameter]->operand.type == LiftedOperandType::Register; }))
        return std::nullopt;
    // folded work recomputed from the bound arguments must give the constants the body holds
    std::vector<std::optional<FoldValue>> computed;
    if (std::ranges::contains(constantWork, int8_t{1})) {
        std::array<std::optional<FoldValue>, 256> registers{};
        for (int32_t parameter = 0; parameter < parameters; ++parameter)
            if (bound[parameter] && bound[parameter]->operand.type != LiftedOperandType::Register)
                registers[parameter] = FoldLiteral(bound[parameter]->operand, callerConstants);
        computed.resize(m);
        for (size_t a = 0; a < m; ++a) {
            const auto &instruction = *calleeBody[a];
            const auto operation = instruction.operation;
            std::optional<FoldValue> result;
            if (!instruction.operands.empty() && instruction.operands[0].type == LiftedOperandType::Register &&
                (constantWork[a] == 1 || operation == LiftedOperation::LOAD || operation == LiftedOperation::MOVE))
                result = Evaluate(instruction, registers, callee->constants);
            if (constantWork[a] == 1 && !result)
                return std::nullopt;
            computed[a] = result;
            const auto writes = Writes(instruction);
            for (int32_t reg = 0; reg < 256; ++reg)
                if (writes.test(reg))
                    registers[reg].reset();
            if (result)
                registers[instruction.operands[0].value.reg] = result;
        }
        for (const auto &[at, value] : foldedReads)
            if (!computed[at] || !SameFold(*computed[at], value))
                return std::nullopt;
    }

    const auto closure = EnsureClosure(chain, callee, lo, state, false);
    if (!closure)
        return std::nullopt;

    // the caller's locals the closure captures are the callee's upvalues: writes to them are the body's effects, not results
    std::bitset<256> captured;
    if (!closure->upvalue)
        if (const auto creation = SoleCreation(function, callee))
            for (size_t pc = *creation + 1; pc < instructions.size() && instructions[pc].operation == LiftedOperation::CAPTURE; ++pc)
                if (instructions[pc].operands[0].value.imm.n != 2)
                    captured.set(instructions[pc].operands[1].value.reg);

    // a value the body defines and code after it reads, directly or through a merge, is a result; the sets below are order-independent
    std::vector<std::pair<const LiftedInstruction *, const std::vector<SSARef> *>> definitions;
    for (const auto *instruction : inBody)
        if (const auto at = cache.definitions.find(instruction); at != cache.definitions.end())
            definitions.emplace_back(instruction, &at->second);
    std::bitset<256> results;
    // breadth-first, so each merge is met first at its least depth: phi webs reconverge, and a walk revisiting them is exponential
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> reached;
    std::vector<std::pair<SSARef, int>> frontier;
    const auto follow = [&](const SSARef &start) {
        reached.clear();
        frontier.assign(1, {start, 0});
        for (size_t next = 0; next < frontier.size(); ++next) {
            const auto [ref, depth] = frontier[next];
            const auto users = analyzed.users.find(ref);
            if (users == analyzed.users.end())
                continue;
            for (const auto *user : users->second) {
                if (inBody.contains(user))
                    continue;
                if (user->operation == LiftedOperation::PHI && !user->operands.empty()) {
                    const SSARef merged{static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion};
                    if (depth < 8 && reached.insert(merged).second)
                        frontier.emplace_back(merged, depth + 1);
                    continue;
                }
                results.set(ref.regIndex);
            }
        }
    };
    // unless the callee returns what it wrote there: the result can land straight in a captured local (`b, a = a, f()`)
    boost::unordered_flat_set<const LiftedInstruction *> returned;
    for (size_t a = 0; a < m; ++a) {
        if (matchOf[a] < 0)
            continue;
        const auto written = Writes(*calleeBody[a]);
        for (size_t next = a + 1; next < m; ++next) {
            const auto &later = *calleeBody[next];
            if (later.operation == LiftedOperation::RETURN && later.operands.size() > 1) {
                const int32_t first = later.operands[0].value.reg, count = later.operands[1].value.imm.n - 1;
                for (int32_t reg = first; count > 0 && reg < first + count; ++reg)
                    if (written.test(reg))
                        returned.insert(body[matchOf[a]]);
                break;
            }
            if ((Writes(later) & written).any() || later.operation == LiftedOperation::SETUPVAL || JumpTarget(later))
                break;
        }
    }
    std::bitset<256> bodyWrites, internal, unread;
    for (const auto &[definition, refs] : definitions)
        for (const auto &ref : *refs)
            if (!captured.test(ref.regIndex) || returned.contains(definition)) {
                follow(ref);
                if (definition->operation != LiftedOperation::PHI)
                    bodyWrites.set(ref.regIndex);
                if (const auto users = analyzed.users.find(ref); users != analyzed.users.end() && !users->second.empty() &&
                                                                 std::ranges::all_of(users->second, [&](const auto *user) { return inBody.contains(user); }))
                    internal.set(ref.regIndex);
                else if (users == analyzed.users.end() || users->second.empty())
                    unread.set(ref.regIndex);
            }

    int32_t base = 0, count = 0;
    if (results.any()) {
        if (bodyWrites.none())
            return std::nullopt;
        // a body local can reuse a dead caller register below the result: a temporary only the body reads, never an unread result slot
        int32_t first = 0;
        while (!results.test(first))
            ++first;
        // an unread body local apart from the results reused a dead caller register too; results are contiguous, so it is no result slot
        const auto apart = [&](int32_t reg) {
            for (int32_t gap = reg + 1; gap < first; ++gap)
                if (!bodyWrites.test(gap))
                    return true;
            return false;
        };
        while (base < 255 && (!bodyWrites.test(base) || (!results.test(base) && (internal.test(base) || (unread.test(base) && base < first && apart(base))))))
            ++base;
        int32_t last = 255;
        while (!results.test(last))
            --last;
        count = last - base + 1;
        // results asked past what the callee returns are nils the inliner loads, as a call adjusted to that many would leave
        const auto padding = [&](int32_t reg) {
            bool loaded = false;
            for (size_t b = 0; b < n; ++b)
                if (Writes(*body[b]).test(reg)) {
                    if (bodyMatched[b] || body[b]->operation != LiftedOperation::LOAD || body[b]->operands.size() < 2 ||
                        body[b]->operands[1].type != LiftedOperandType::ImmediateNil)
                        return false;
                    loaded = true;
                }
            return loaded;
        };
        if (count < 1 || (count > maxReturns && (maxReturns < 1 || !std::ranges::all_of(std::views::iota(base + maxReturns, last + 1), padding))))
            return std::nullopt;

        // a branch-free callee returning a literal in a slot puts that literal there; another one is a different call's
        if (std::ranges::none_of(calleeBody, [](const LiftedInstruction *instruction) { return JumpTarget(*instruction).has_value(); }) &&
            !calleeBody.empty() && calleeBody.back()->operation == LiftedOperation::RETURN && calleeBody.back()->operands.size() > 1)
            for (int32_t slot = 0; slot < count; ++slot) {
                const int32_t returned = calleeBody.back()->operands[0].value.reg + slot;
                const auto calleeWrite = std::find_if(calleeBody.rbegin() + 1, calleeBody.rend(), [&](const LiftedInstruction *instruction) {
                    return Writes(*instruction).test(returned);
                });
                const int32_t written = base + slot;
                const auto bodyWrite = std::find_if(body.rbegin(), body.rend(), [&](const LiftedInstruction *instruction) {
                    return Writes(*instruction).test(written);
                });
                if (calleeWrite != calleeBody.rend() && bodyWrite != body.rend()) {
                    // the slot's value is the callee's for that slot, through a copy the inliner folded away
                    auto source = static_cast<size_t>(calleeBody.rend() - calleeWrite - 1);
                    while (matchOf[source] < 0 && calleeBody[source]->operation == LiftedOperation::MOVE && source > 0) {
                        const int32_t from = calleeBody[source]->operands[1].value.reg;
                        size_t at = source;
                        while (at > 0 && !Writes(*calleeBody[at - 1]).test(from))
                            --at;
                        if (at == 0)
                            break;
                        source = at - 1;
                    }
                    if (source < computed.size() && constantWork[source] == 1) {
                        const auto loaded = (*bodyWrite)->operation == LiftedOperation::LOAD && (*bodyWrite)->operands.size() > 1
                                                ? FoldLiteral((*bodyWrite)->operands[1], callerConstants)
                                                : std::nullopt;
                        if (!loaded || !computed[source] || !SameFold(*loaded, *computed[source]))
                            return std::nullopt;
                    }
                    const auto bodyIndex = static_cast<int32_t>(body.rend() - bodyWrite - 1);
                    int32_t at = bodyIndex;
                    while (at != matchOf[source] && body[at]->operation == LiftedOperation::MOVE) {
                        const int32_t from = body[at]->operands[1].value.reg;
                        int32_t prior = at;
                        while (prior > 0 && !Writes(*body[prior - 1]).test(from))
                            --prior;
                        if (prior == 0)
                            break;
                        at = prior - 1;
                    }
                    if (matchOf[source] >= 0 && std::ranges::find(matchOf, bodyIndex) != matchOf.end() && matchOf[source] != at)
                        return std::nullopt;
                }
                if (calleeWrite == calleeBody.rend() || bodyWrite == body.rend() || (*calleeWrite)->operation != LiftedOperation::LOAD ||
                    (*bodyWrite)->operation != LiftedOperation::LOAD || (*calleeWrite)->operands.size() < 2 || (*bodyWrite)->operands.size() < 2)
                    continue;
                const auto calleeLiteral = LiteralKey((*calleeWrite)->operands[1], callee->constants);
                const auto bodyLiteral = LiteralKey((*bodyWrite)->operands[1], function.lpDeserialized->constants);
                if (calleeLiteral && bodyLiteral && calleeLiteral != bodyLiteral)
                    return std::nullopt;
            }

        // the call writes every target: each must be written on every path through the body, or a caller value would survive it
        const int32_t exit = hi - lo + 1;
        std::vector<std::bitset<256>> reaching(exit + 1);
        std::vector<bool> reached(exit + 1, false);
        reached[0] = true;
        for (bool changed = true; changed;) {
            changed = false;
            for (int32_t pc = lo; pc <= hi; ++pc) {
                if (!reached[pc - lo])
                    continue;
                const auto &instruction = instructions[pc];
                const auto out = reaching[pc - lo] | Writes(instruction);
                const auto flow = [&](int32_t to) {
                    const int32_t at = to - lo;
                    const auto next = reached[at] ? reaching[at] & out : out;
                    if (!reached[at] || next != reaching[at]) {
                        reaching[at] = next;
                        reached[at] = true;
                        changed = true;
                    }
                };
                if (foldedExit(instruction)) {
                    flow(hi + 1);
                    continue;
                }
                const auto target = JumpTarget(instruction);
                if (target)
                    flow(*target);
                if (!target || !JumpsAlways(instruction.operation))
                    flow(pc + 1);
            }
        }
        if (!reached[exit])
            return std::nullopt;
        for (int32_t reg = base; reg <= last; ++reg)
            if (!reaching[exit].test(reg))
                return std::nullopt;
    }

    // any arguments the callee folds to the loaded constants recompile to this body; the loaded values and the callee's literals seed them
    if (foldedBody) {
        if (count < 1)
            return std::nullopt;
        std::vector<FoldValue> loaded;
        for (int32_t slot = 0; slot < count; ++slot) {
            const auto load = std::find_if(body.rbegin(), body.rend(), [&](const LiftedInstruction *instruction) { return Writes(*instruction).test(base + slot); });
            if (load == body.rend())
                return std::nullopt;
            loaded.push_back(*FoldLiteral((*load)->operands[1], callerConstants));
        }
        std::vector<int32_t> unknown;
        for (int32_t parameter = 0; parameter < parameters; ++parameter)
            if (!bound[parameter])
                unknown.push_back(parameter);
        if (unknown.empty() || unknown.size() > 2)
            return std::nullopt;
        std::vector<FoldValue> literals;
        for (size_t k = 0; k < callee->constants.size(); ++k) {
            LiftedOperand constant{};
            constant.type = LiftedOperandType::ImmediateConstant;
            constant.value.imm.k = static_cast<int32_t>(k);
            if (const auto literal = FoldLiteral(constant, callee->constants))
                literals.push_back(*literal);
        }
        for (const auto *instruction : calleeBody)
            if (BaseOperation(instruction->operation) != LiftedOperation::RETURN)
                for (const auto &operand : instruction->operands)
                    if (operand.type == LiftedOperandType::ImmediateInteger)
                        literals.push_back(static_cast<double>(operand.value.imm.n));
        std::vector<FoldValue> candidates;
        const auto offer = [&](const std::optional<FoldValue> &candidate) {
            const bool finite = candidate && std::visit(
                                                 [](const auto &value) {
                                                     if constexpr (std::is_same_v<std::decay_t<decltype(value)>, double>)
                                                         return Fission::IsFiniteDouble(value);
                                                     else
                                                         return std::ranges::all_of(value, [](float lane) { return Fission::IsFiniteDouble(lane); });
                                                 },
                                                 *candidate
                                             );
            if (finite && candidates.size() < 128 && std::ranges::none_of(candidates, [&](const FoldValue &seen) { return SameFold(seen, *candidate); }))
                candidates.push_back(*candidate);
        };
        for (const auto &result : loaded)
            offer(result);
        for (const auto &result : loaded) {
            offer(FoldBinary(LiftedOperation::MUL, result, -1.0));
            for (const auto &literal : literals)
                for (const auto operation : {LiftedOperation::SUB, LiftedOperation::ADD, LiftedOperation::MUL, LiftedOperation::DIV}) {
                    offer(FoldBinary(operation, result, literal));
                    offer(FoldBinary(operation, literal, result));
                }
        }
        std::vector<std::optional<FoldValue>> arguments(parameters);
        for (int32_t parameter = 0; parameter < parameters; ++parameter)
            if (bound[parameter] && bound[parameter]->operand.type != LiftedOperandType::Register)
                arguments[parameter] = FoldLiteral(bound[parameter]->operand, callerConstants);
        const auto matches = [&] {
            const auto returned = FoldCall(calleeBody, callee->constants, arguments, count);
            if (!returned || !std::ranges::equal(*returned, loaded, SameFold))
                return false;
            for (const int32_t parameter : unknown) {
                const auto argument = encode(*arguments[parameter]);
                if (!argument)
                    return false;
                bound[parameter] = *argument;
            }
            return true;
        };
        bool solved = false;
        for (size_t first = 0; first < candidates.size() && !solved; ++first) {
            arguments[unknown[0]] = candidates[first];
            if (unknown.size() == 1)
                solved = matches();
            else
                for (size_t second = 0; second < candidates.size() && !solved; ++second) {
                    arguments[unknown[1]] = candidates[second];
                    solved = matches();
                }
        }
        if (!solved)
            return std::nullopt;
    }

    while (!bound.empty() && bound.back()->operand.type == LiftedOperandType::ImmediateNil)
        bound.pop_back();
    const auto arguments = static_cast<int32_t>(bound.size());
    if (frame + arguments + 1 > 255 || frame + count > 255)
        return std::nullopt;
    EnsureClosure(chain, callee, lo, state, true);

    // an inlined body runs at the stack top: scratch at base+1 means every register from base up is free, so the call can
    // land on its result register directly instead of being copied down from above the frame
    // a phi sits at its block's head
    const auto PositionOf = [&](const LiftedInstruction *definition) {
        if (definition->instructionIndex >= 0)
            return definition->instructionIndex;
        for (const auto &block : analyzed.basicBlocks)
            if (block.lpHead && !block.phiNodes.empty() && definition >= block.phiNodes.data() && definition < block.phiNodes.data() + block.phiNodes.size())
                return block.lpHead->instructionIndex;
        return std::numeric_limits<int32_t>::max();
    };
    // a folded body leaves no scratch: the frame is free when nothing set before the body is read after it there
    const auto freeAbove = [&] {
        if (bodyWrites.test(base + 1))
            return true;
        return foldedBody && std::ranges::none_of(analyzed.definitionMap, [&](const auto &entry) {
                   const auto &[ref, definition] = entry;
                   if (ref.regIndex <= base || ref.regIndex > base + arguments || PositionOf(definition) >= lo)
                       return false;
                   const auto users = analyzed.users.find(ref);
                   return users != analyzed.users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                              return user->operation == LiftedOperation::PHI || user->instructionIndex > hi;
                          });
               });
    };
    // several results land where the locals they open live, unless a closure holds one of those by reference
    const auto capturedResult = [&] {
        for (int32_t reg = base; reg < base + count && reg < 256; ++reg)
            if (cache.referenceCaptured.test(reg))
                return true;
        return false;
    };
    // an argument the inliner evaluated straight into its slot of a frame at the result is already where the call reads it
    const auto placed = [&](int32_t i) {
        const auto &operand = bound[i]->operand;
        return operand.type != LiftedOperandType::Register || operand.value.reg < base || operand.value.reg == base + 1 + i;
    };
    if (count >= 1 && (count == 1 || count > maxReturns || !capturedResult()) && base + arguments + 1 <= 255 && freeAbove() && (closure->upvalue || closure->index < base) &&
        std::ranges::all_of(std::views::iota(0, arguments), placed))
        frame = base;

    Recovery recovery{lo, hi, source, {}};
    auto &code = recovery.code;
    code.push_back(
        closure->upvalue ? LiftedInstruction{LiftedOperation::GETUPVAL, -1, {Register(frame), Integer(closure->index)}}
                         : LiftedInstruction{LiftedOperation::MOVE, -1, {Register(frame), Register(closure->index)}}
    );
    for (int32_t i = 0; i < arguments; ++i) {
        const auto &operand = bound[i]->operand;
        if (operand.type == LiftedOperandType::Register && operand.value.reg == frame + 1 + i)
            continue;
        auto value = operand;
        value.ssaVersion = -1;
        code.push_back(
            LiftedInstruction{operand.type == LiftedOperandType::Register ? LiftedOperation::MOVE : LiftedOperation::LOAD, -1, {Register(frame + 1 + i), value}}
        );
    }
    code.push_back(LiftedInstruction{LiftedOperation::CALL, -1, {Register(frame), Integer(arguments + 1), Integer(count + 1)}});
    for (int32_t j = 0; j < count && frame != base; ++j)
        code.push_back(LiftedInstruction{LiftedOperation::MOVE, -1, {Register(base + j), Register(frame + j)}});
    return recovery;
}

// Replaces each recovered range with its call, renumbering the stream and every pc-keyed table that points into it.
static void Splice(LiftedFunction &function, const std::vector<Recovery> &recoveries) {
    auto &instructions = function.instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    std::vector<int32_t> moved(size + 1, 0);
    std::vector<LiftedInstruction> rebuilt;
    std::vector<int32_t> origins, callAt, lines, sourcePcs;
    rebuilt.reserve(instructions.size());
    auto next = recoveries.begin();
    // the padding a recovered range left behind belongs to whatever encloses the rebuilt call
    std::optional<int32_t> padding;
    for (int32_t pc = 0; pc < size;) {
        if (next != recoveries.end() && next->lo == pc) {
            const auto call = next->source >= 0 ? static_cast<int32_t>(function.recoveredCalls.size()) : -1;
            if (next->source >= 0)
                function.recoveredCalls.push_back(next->source);
            for (int32_t inside = next->lo; inside <= next->hi; ++inside)
                moved[inside] = static_cast<int32_t>(rebuilt.size());
            for (const auto &instruction : next->code) {
                rebuilt.push_back(instruction);
                origins.push_back(next->enclosing);
                callAt.push_back(call);
                lines.push_back(-1);
                sourcePcs.push_back(next->lo > 0 ? next->lo - 1 : next->hi + 1);
            }
            pc = next->hi + 1;
            padding = next->enclosing;
            ++next;
            continue;
        }
        if (instructions[pc].operation != LiftedOperation::NOP)
            padding.reset();
        moved[pc] = static_cast<int32_t>(rebuilt.size());
        rebuilt.push_back(std::move(instructions[pc]));
        origins.push_back(padding ? *padding : pc < static_cast<int32_t>(function.inlineOrigin.size()) ? function.inlineOrigin[pc] : -1);
        callAt.push_back(pc < static_cast<int32_t>(function.recoveredCallAt.size()) ? function.recoveredCallAt[pc] : -1);
        lines.push_back(pc < static_cast<int32_t>(function.inlineLine.size()) ? function.inlineLine[pc] : -1);
        sourcePcs.push_back(pc);
        ++pc;
    }
    moved[size] = static_cast<int32_t>(rebuilt.size());

    for (int32_t at = 0; at < static_cast<int32_t>(rebuilt.size()); ++at) {
        auto &instruction = rebuilt[at];
        if (instruction.instructionIndex >= 0)
            if (const auto target = JumpTarget(instruction); target && *target >= 0 && *target <= size) {
                const auto jump = *ControlFlowAnalyzer::JumpOperand(instruction.operation);
                instruction.operands[jump.first].value.imm.n = moved[*target] - at - jump.second;
            }
    }
    for (int32_t at = 0; at < static_cast<int32_t>(rebuilt.size()); ++at)
        rebuilt[at].instructionIndex = at;

    const auto recoveryAt = [&](int32_t pc) -> const Recovery * {
        const auto found = std::ranges::find_if(recoveries, [&](const Recovery &recovery) { return pc > recovery.lo && pc <= recovery.hi; });
        return found == recoveries.end() ? nullptr : &*found;
    };
    // the body writes only its own frame, so a close below every register it writes ends a local declared around the call
    const auto closesEnclosing = [&](const Recovery &recovery, uint8_t lowest) {
        if (moved[recovery.hi + 1] == moved[recovery.lo])
            return false;
        for (int32_t pc = recovery.lo; pc <= recovery.hi; ++pc) {
            const auto written = Writes(instructions[pc]);
            for (int32_t reg = 0; reg <= lowest; ++reg)
                if (written.test(reg))
                    return false;
        }
        return true;
    };
    std::erase_if(function.upvalueCloses, [&](const auto &close) {
        if (close.first < 0 || close.first >= size)
            return false;
        const auto *recovery = recoveryAt(close.first);
        return recovery && !closesEnclosing(*recovery, close.second);
    });
    for (auto &close : function.upvalueCloses) {
        const auto *recovery = close.first >= 0 && close.first < size ? recoveryAt(close.first) : nullptr;
        close.first = recovery ? moved[recovery->hi + 1] - 1 : moved[std::clamp(close.first, 0, size)];
    }

    // the body's own locals end with it
    auto &locals = function.lpDeserialized->locvars;
    std::erase_if(locals, [&](const LuauLocalVar &local) {
        return std::ranges::any_of(recoveries, [&](const Recovery &recovery) {
            return recovery.hi >= recovery.lo && local.startpc >= recovery.lo && local.endpc <= recovery.hi + 1;
        });
    });
    for (auto &local : locals) {
        local.startpc = moved[std::clamp(local.startpc, 0, size)];
        local.endpc = moved[std::clamp(local.endpc, 0, size)];
    }

    int32_t frame = function.lpDeserialized->maxstacksize;
    for (const auto &recovery : recoveries)
        for (const auto &instruction : recovery.source >= 0 ? recovery.code : std::vector<LiftedInstruction>{})
            for (const auto &operand : instruction.operands)
                if (operand.type == LiftedOperandType::Register)
                    frame = (std::max)(frame, operand.value.reg + 1);
    for (const auto &recovery : recoveries)
        for (const auto &instruction : recovery.code)
            if (instruction.operation == LiftedOperation::CALL)
                frame = (std::max)(frame, instruction.operands[0].value.reg +
                                              (std::max)(instruction.operands[1].value.imm.n, instruction.operands[2].value.imm.n - 1));
    function.lpDeserialized->maxstacksize = static_cast<uint8_t>((std::min)(frame, 255));

    // line info is per pc: re-encode it for the new stream, a rebuilt call on its call site's line
    if (auto &deserialized = *function.lpDeserialized; !deserialized.lineinfo.empty()) {
        std::vector<int> absolute(sourcePcs.size());
        for (size_t at = 0; at < sourcePcs.size(); ++at)
            absolute[at] = SourceLine(deserialized, sourcePcs[at]).value_or(0);
        const size_t absOffset = (absolute.size() + 3) & ~static_cast<size_t>(3);
        std::vector<uint8_t> encoded(absOffset + absolute.size() * sizeof(int), 0);
        std::memcpy(encoded.data() + absOffset, absolute.data(), absolute.size() * sizeof(int));
        deserialized.lineinfo = std::move(encoded);
        deserialized.abslineinfoOffset = absOffset;
        deserialized.linegaplog2 = 0;
    }
    instructions = std::move(rebuilt);
    function.inlineOrigin = std::move(origins);
    function.inlineLine = std::move(lines);
    function.recoveredCallAt = std::move(callAt);
}

static std::vector<int32_t> LiteralIds(const LiftedInstruction &instruction, const DeserializedFunction &owner, RecoveryState &state) {
    std::vector<int32_t> ids;
    ids.reserve(instruction.operands.size());
    for (size_t index = 0; index < instruction.operands.size(); ++index) {
        const auto key = OperandKey(instruction, index, owner);
        ids.push_back(key ? state.literalIds.emplace(*key, static_cast<int32_t>(state.literalIds.size())).first->second : -1);
    }
    return ids;
}

// The callee's work as an alignment must find it in a caller; none when it has no work of its own, which is no evidence of a call anywhere.
static std::optional<RecoveryState::Candidate>
AlignmentCandidate(RecoveryCache &cache, const LiftedFunction &lifted, int32_t source, RecoveryState &state, const InlineSourceMap &map) {
    const auto *callee = lifted.lpDeserialized;
    const auto &body = CalleeScan(cache, lifted, state, map).body;
    RecoveryState::Candidate candidate{source, body, {}, {}, {}};
    const bool straight = std::ranges::none_of(body, [](const LiftedInstruction *instruction) { return JumpTarget(*instruction).has_value(); });
    std::bitset<256> constant;
    for (int32_t parameter = 0; parameter < callee->numparams; ++parameter)
        constant.set(parameter);
    for (const auto *instruction : body) {
        bool known = straight && Evaluates(instruction->operation) && !instruction->operands.empty() &&
                     instruction->operands[0].type == LiftedOperandType::Register;
        for (size_t index = 1; known && index < instruction->operands.size(); ++index)
            known = instruction->operands[index].type != LiftedOperandType::Register || constant.test(instruction->operands[index].value.reg);
        if (Works(*instruction)) {
            candidate.work.push_back(instruction);
            candidate.literals.push_back(LiteralIds(*instruction, *callee, state));
            candidate.foldable.push_back(known || instruction->operation == LiftedOperation::SETUPVAL);
        }
        constant &= ~Writes(*instruction);
        if (known)
            constant.set(instruction->operands[0].value.reg);
    }
    // work that could all fold away is no evidence on its own: then all of it must show
    if (std::ranges::all_of(candidate.foldable, std::identity{}))
        std::ranges::fill(candidate.foldable, false);
    if (candidate.work.empty())
        return std::nullopt;
    return candidate;
}

// The caller's side of aligning callee bodies against it: literal ids and the jumps entering each pc.
struct AlignmentSite {
    const AnalyzedFunction &analyzed;
    RecoveryCache &cache;
    std::span<const LiftedFunction *const> chain;
    const InlineSourceMap &map;
    RecoveryState &state;
    std::vector<std::vector<int32_t>> literals;
    std::vector<std::vector<int32_t>> incoming;
    int32_t frame;

    AlignmentSite(const AnalyzedFunction &analyzed, RecoveryCache &cache, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map,
                  RecoveryState &state)
        : analyzed(analyzed), cache(cache), chain(chain), map(map), state(state) {
        const auto &function = *analyzed.lpLiftedFunction;
        const auto &instructions = function.instructions;
        const auto size = static_cast<int32_t>(instructions.size());
        incoming.resize(static_cast<size_t>(size) + 1);
        for (const auto &instruction : instructions)
            if (const auto target = JumpTarget(instruction); target && *target >= 0 && *target <= size)
                incoming[*target].push_back(instruction.instructionIndex);
        frame = function.lpDeserialized ? function.lpDeserialized->maxstacksize : 255;
        literals.resize(instructions.size());
        for (size_t at = 0; at < instructions.size(); ++at)
            literals[at] = LiteralIds(instructions[at], *function.lpDeserialized, state);
    }

    // as the alignment pairs them: the same operation or the negated test of a guard, with equal literals where both have one
    bool Aligns(const RecoveryState::Candidate &candidate, size_t index, int32_t at) const {
        const auto &instructions = analyzed.lpLiftedFunction->instructions;
        const auto &work = *candidate.work[index];
        const auto calleeOperation = BaseOperation(work.operation), bodyOperation = BaseOperation(instructions[at].operation);
        if (!(InlinesAs(calleeOperation, bodyOperation) || NegatedTest(calleeOperation) == bodyOperation) ||
            AlignedOperands(work) != AlignedOperands(instructions[at]))
            return false;
        for (size_t operand = 0; operand < work.operands.size(); ++operand)
            if (work.operands[operand].type == LiftedOperandType::ImmediateConstant && candidate.literals[index][operand] >= 0 &&
                literals[at][operand] >= 0 && candidate.literals[index][operand] != literals[at][operand])
                return false;
        return true;
    }

    // the first region opening in [start, lo] and ending by `ceiling` that shows all the candidate's work in order and recovers
    std::optional<Recovery> Recover(const RecoveryState::Candidate &candidate, int32_t start, int32_t lo, int32_t ceiling) const {
        const auto &instructions = analyzed.lpLiftedFunction->instructions;
        const auto size = static_cast<int32_t>(instructions.size());
        for (int32_t from = start; from <= lo; ++from) {
            const int32_t limit = (std::min)({size - 1, ceiling, from + 4 * static_cast<int32_t>(candidate.body.size()) + 16});
            size_t next = 0;
            int32_t covered = from;
            // foldable work may be gone; it only needs aligning when present
            const auto required = [&] {
                while (next < candidate.work.size() && candidate.foldable[next] && !Aligns(candidate, next, covered))
                    ++next;
            };
            for (; covered <= limit && next < candidate.work.size(); ++covered) {
                required();
                if (next < candidate.work.size() && Aligns(candidate, next, covered))
                    ++next;
            }
            while (next < candidate.work.size() && candidate.foldable[next])
                ++next;
            if (next < candidate.work.size())
                continue;
            // the tightest region first: a wider one lets the alignment pair the callee with the caller's later code
            const auto [tight, widest] = ClosedEnd(instructions, incoming, from, (std::max)(lo, covered - 1), limit);
            for (const int32_t hi : {tight, widest}) {
                if (hi < lo)
                    continue;
                if (auto recovery = RecoverRegion(analyzed, cache, chain, map, state, candidate.source, from, hi, frame))
                    return recovery;
                if (widest == tight)
                    break;
            }
        }
        return std::nullopt;
    }
};

// the operations an inlined body can open with: its first operations can fold away under constant arguments, so any of its first three
static void ForEachOpening(const RecoveryState::Candidate &candidate, const std::function<void(LiftedOperation)> &visit) {
    for (const auto *instruction : candidate.body | std::views::take(3))
        for (const auto operation : {instruction->operation, LiftedOperation::MOVE, LiftedOperation::GETTABLEN, LiftedOperation::GETTABLEKS,
                                     LiftedOperation::SETTABLEN, LiftedOperation::SETTABLEKS})
            if (InlinesAs(instruction->operation, operation))
                visit(operation);
}

// Without line info no instruction names its callee: a body is found by aligning each dead callee in scope against the code at
// every place one of its first operations appears.
static void InferRecoveries(
    AnalyzedFunction &analyzed, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map, RecoveryState &state,
    std::vector<Recovery> &recoveries
) {
    // unoptimized code inlines nothing
    if (!state.optimized)
        state.optimized = std::ranges::any_of(map.lifted, [](const auto &entry) {
            return std::ranges::any_of(entry.second->instructions, [](const LiftedInstruction &instruction) {
                switch (instruction.operation) {
                case LiftedOperation::GETIMPORT:
                case LiftedOperation::DUPCLOSURE:
                case LiftedOperation::FASTCALL:
                case LiftedOperation::FASTCALL1:
                case LiftedOperation::FASTCALL2:
                case LiftedOperation::FASTCALL2K:
                case LiftedOperation::FASTCALL3:
                    return true;
                default:
                    return false;
                }
            });
        });
    if (!*state.optimized)
        return;
    if (state.sourceOf.empty())
        for (int32_t index = 0; index < static_cast<int32_t>(map.sources.size()); ++index)
            state.sourceOf.emplace(map.sources[index].function, index);
    std::optional<RecoveryCache> built;
    const auto cache = [&]() -> RecoveryCache & {
        if (!built) {
            built.emplace(BuildRecoveryCache(analyzed));
            built->inferred = true;
        }
        return *built;
    };
    std::vector<std::pair<int32_t, int32_t>> folding;
    for (const auto *owner : chain)
        if (const auto callees = state.foldingCallees.find(owner); callees != state.foldingCallees.end())
            for (const auto *callee : callees->second)
                if (const auto source = state.sourceOf.find(callee); source != state.sourceOf.end() && callee != chain.back()->lpDeserialized)
                    folding.emplace_back(source->second, map.lifted.find(callee)->second->instructions.back().operands[1].value.imm.n - 1);
    std::vector<const RecoveryState::CandidateIndex *> indexes;
    for (const auto *owner : chain) {
        const auto dead = state.deadCallees.find(owner);
        if (dead == state.deadCallees.end() || dead->second.empty())
            continue;
        auto &index = state.candidates[owner];
        if (index.generation != state.generation) {
            index = {state.generation, {}, {}};
            for (const auto *callee : dead->second) {
                const auto source = state.sourceOf.find(callee);
                if (source == state.sourceOf.end())
                    continue;
                auto candidate = AlignmentCandidate(cache(), *map.lifted.find(callee)->second, source->second, state, map);
                if (!candidate)
                    continue;
                const size_t at = index.bodies.size();
                index.bodies.push_back(std::move(*candidate));
                ForEachOpening(index.bodies.back(), [&](LiftedOperation operation) {
                    if (auto &opens = index.opening[operation]; opens.empty() || opens.back() != at)
                        opens.push_back(at);
                });
            }
        }
        if (!index.bodies.empty())
            indexes.push_back(&index);
    }
    if (indexes.empty() && folding.empty())
        return;
    const auto &function = *analyzed.lpLiftedFunction;
    const auto &instructions = function.instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    const AlignmentSite site(analyzed, cache(), chain, map, state);
    const int32_t frame = site.frame;
    // a number the caller loads and then computes with as no constant: the compiler folds constant operands, so the value was not one
    const auto numberLoad = [&](const LiftedInstruction *instruction) {
        return instruction && instruction->operation == LiftedOperation::LOAD && instruction->operands.size() > 1 &&
               instruction->operands[0].type == LiftedOperandType::Register && instruction->operands[1].type != LiftedOperandType::Register &&
               instruction->operands[1].type != LiftedOperandType::ImmediateNil && instruction->operands[1].type != LiftedOperandType::ImmediateBool &&
               FoldLiteral(instruction->operands[1], function.lpDeserialized->constants).has_value();
    };
    // instructions a recovered call replaces: their reads are the call's arguments, not the caller's
    std::vector<bool> replaced;
    std::vector<int32_t> lastWrite;
    // a local the function never writes again: the compiler would have folded its reads had it been a constant
    const auto settled = [&](const LiftedInstruction &load) {
        if (lastWrite.empty()) {
            lastWrite.assign(256, -1);
            for (int32_t pc = 0; pc < size; ++pc) {
                const auto written = Writes(instructions[pc]);
                for (int32_t reg = 0; reg < 256; ++reg)
                    if (written.test(reg))
                        lastWrite[reg] = pc;
            }
        }
        const auto users = analyzed.users.find(SSARef{static_cast<uint8_t>(load.operands[0].value.reg), load.operands[0].ssaVersion});
        return lastWrite[load.operands[0].value.reg] == load.instructionIndex &&
               (users == analyzed.users.end() || std::ranges::none_of(users->second, [](const LiftedInstruction *user) {
                    return user->operation == LiftedOperation::PHI || user->operation == LiftedOperation::CAPTURE;
                }));
    };
    const auto foldsAway = [&](int32_t at) {
        const auto &load = instructions[at];
        if (!numberLoad(&load))
            return false;
        const auto users = analyzed.users.find(SSARef{static_cast<uint8_t>(load.operands[0].value.reg), load.operands[0].ssaVersion});
        if (users == analyzed.users.end())
            return false;
        return std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
            if (user->instructionIndex >= 0 && static_cast<size_t>(user->instructionIndex) < replaced.size() && replaced[user->instructionIndex])
                return false;
            const auto operation = user->operation;
            const bool compares = operation == LiftedOperation::JUMPIFEQ || operation == LiftedOperation::JUMPIFLE || operation == LiftedOperation::JUMPIFLT ||
                                  operation == LiftedOperation::JUMPIFNOTEQ || operation == LiftedOperation::JUMPIFNOTLE || operation == LiftedOperation::JUMPIFNOTLT ||
                                  operation == LiftedOperation::JUMPXEQK;
            if (!compares && (!Folds(operation) || operation == LiftedOperation::LOAD || operation == LiftedOperation::MOVE || operation == LiftedOperation::RETURN))
                return false;
            // an expression's temporary sits above the register its consumer writes; a literal one would have folded
            const int32_t target = !compares && user->operands[0].type == LiftedOperandType::Register ? user->operands[0].value.reg : -1;
            for (size_t index = 0; index < user->operands.size(); ++index)
                if (user->operands[index].type == LiftedOperandType::Register && SSABuilder::GetRegisterAccess(*user, index) == AccessType::Read) {
                    const auto definition =
                        analyzed.definitionMap.find(SSARef{static_cast<uint8_t>(user->operands[index].value.reg), user->operands[index].ssaVersion});
                    if (definition == analyzed.definitionMap.end() || !numberLoad(definition->second))
                        return false;
                    if ((target < 0 || definition->second->operands[0].value.reg <= target) && !settled(*definition->second))
                        return false;
                }
            return true;
        });
    };
    for (int32_t lo = 0; lo < size;) {
        bool recovered = false;
        for (size_t owner = 0; owner < indexes.size() && !recovered; ++owner) {
            const auto opens = indexes[owner]->opening.find(instructions[lo].operation);
            if (opens == indexes[owner]->opening.end())
                continue;
            for (const size_t entry : opens->second) {
                const int32_t source = indexes[owner]->bodies[entry].source;
                if (map.sources[source].function == chain.back()->lpDeserialized)
                    continue;
                const auto &candidate = indexes[owner]->bodies[entry];
                // a constant argument bound to a copied or captured parameter is loaded just ahead of the first operation
                const int32_t floor = recoveries.empty() ? 0 : recoveries.back().hi + 1;
                const auto loadsArgument = [&](int32_t at) {
                    const auto operation = instructions[at].operation;
                    return operation == LiftedOperation::LOAD || operation == LiftedOperation::MOVE || operation == LiftedOperation::NOP;
                };
                int32_t start = lo;
                for (int32_t loads = 0; start > floor && loads < map.sources[source].function->numparams && loadsArgument(start - 1); ++loads)
                    --start;
                if (auto recovery = site.Recover(candidate, start, lo, size - 1)) {
                    lo = recovery->hi + 1;
                    recoveries.push_back(std::move(*recovery));
                    recovered = true;
                    break;
                }
            }
        }
        if (!recovered)
            ++lo;
    }
    // only then the literals left outside every recovered body
    if (folding.empty())
        return;
    const size_t found = recoveries.size();
    replaced.assign(static_cast<size_t>(size), false);
    for (const auto &recovery : recoveries)
        for (int32_t pc = recovery.lo; pc <= recovery.hi; ++pc)
            replaced[pc] = true;
    for (int32_t lo = 0, next = 0; lo < size;) {
        while (next < static_cast<int32_t>(found) && recoveries[next].hi < lo)
            ++next;
        if (next < static_cast<int32_t>(found) && recoveries[next].lo <= lo) {
            lo = recoveries[next].hi + 1;
            continue;
        }
        const int32_t bound = next < static_cast<int32_t>(found) ? recoveries[next].lo : size;
        bool recovered = false;
        if (foldsAway(lo)) {
            int32_t run = lo;
            while (run + 1 < bound && foldsAway(run + 1))
                ++run;
            for (const auto &[source, results] : folding) {
                for (int32_t hi = (std::min)(run, lo + results - 1); hi >= lo && !recovered; --hi) {
                    auto &built = cache();
                    built.folded = true;
                    auto recovery = RecoverRegion(analyzed, built, chain, map, state, source, lo, hi, frame);
                    built.folded = false;
                    if (recovery) {
                        lo = recovery->hi + 1;
                        recoveries.push_back(std::move(*recovery));
                        recovered = true;
                    }
                }
                if (recovered)
                    break;
            }
        }
        if (!recovered)
            ++lo;
    }
    std::ranges::inplace_merge(recoveries, recoveries.begin() + static_cast<std::ptrdiff_t>(found), {}, &Recovery::lo);
}

// A function creating a proto nested in another function holds that function's body inlined around the creation. When the body shares
// its source line with other bodies no line names it, so it is found by aligning the creator against the code around each creation.
static void RecoverWitnessedBodies(
    AnalyzedFunction &analyzed, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map, RecoveryState &state,
    std::vector<Recovery> &recoveries
) {
    const auto &function = *analyzed.lpLiftedFunction;
    const auto &instructions = function.instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    if (state.sourceOf.empty())
        for (int32_t index = 0; index < static_cast<int32_t>(map.sources.size()); ++index)
            state.sourceOf.emplace(map.sources[index].function, index);
    std::vector<std::pair<int32_t, int32_t>> witnesses;
    for (const auto &instruction : instructions) {
        const auto *proto = ClosureProto(instruction, function, state, map);
        const auto child = proto ? state.sourceOf.find(proto) : state.sourceOf.end();
        if (child == state.sourceOf.end())
            continue;
        const int32_t parent = map.sources[child->second].parent;
        if (parent < 0)
            continue;
        const auto &source = map.sources[parent];
        // a creator its own lines name recovers by them
        if (source.oneLine || source.lastLine > source.firstLine || source.function->isvararg || !map.lifted.contains(source.function) ||
            std::ranges::any_of(chain, [&](const LiftedFunction *owner) { return owner->lpDeserialized == source.function; }))
            continue;
        witnesses.emplace_back(instruction.instructionIndex, parent);
    }
    if (witnesses.empty())
        return;
    // a region may not swallow another recovery, nor the captures a nested function's recovered calls add to its creation
    std::vector<uint8_t> taken(static_cast<size_t>(size), 0);
    for (const auto &recovery : recoveries)
        for (int32_t pc = (std::max)(recovery.lo, 0); pc <= recovery.hi && pc < size; ++pc)
            taken[pc] = 1;
    if (const auto insertions = state.insertions.find(&function); insertions != state.insertions.end())
        for (const auto &insertion : insertions->second)
            for (const int32_t pc : {insertion.lo - 1, insertion.lo})
                if (pc >= 0 && pc < size)
                    taken[pc] = 1;
    auto cache = BuildRecoveryCache(analyzed);
    cache.inferred = true;
    std::optional<AlignmentSite> site;
    boost::unordered_flat_map<int32_t, std::optional<RecoveryState::Candidate>> candidates;
    const auto loadsArgument = [&](int32_t at) {
        const auto operation = instructions[at].operation;
        return operation == LiftedOperation::LOAD || operation == LiftedOperation::MOVE || operation == LiftedOperation::NOP;
    };
    for (const auto &[witness, parent] : witnesses) {
        if (taken[witness])
            continue;
        auto [found, fresh] = candidates.try_emplace(parent);
        if (fresh)
            found->second = AlignmentCandidate(cache, *map.lifted.find(map.sources[parent].function)->second, parent, state, map);
        if (!found->second)
            continue;
        const auto &candidate = *found->second;
        std::vector<LiftedOperation> opening;
        ForEachOpening(candidate, [&](LiftedOperation operation) { opening.push_back(operation); });
        if (!site)
            site.emplace(analyzed, cache, chain, map, state);
        const int32_t reach = 4 * static_cast<int32_t>(candidate.body.size()) + 16;
        int32_t floor = witness, ceiling = witness;
        while (floor > 0 && !taken[floor - 1] && witness - floor < reach)
            --floor;
        while (ceiling + 1 < size && !taken[ceiling + 1])
            ++ceiling;
        for (int32_t lo = floor; lo <= witness; ++lo) {
            if (!std::ranges::contains(opening, instructions[lo].operation))
                continue;
            int32_t start = lo;
            for (int32_t loads = 0; start > floor && loads < map.sources[parent].function->numparams && loadsArgument(start - 1); ++loads)
                --start;
            if (auto recovery = site->Recover(candidate, start, lo, ceiling)) {
                std::fill(taken.begin() + recovery->lo, taken.begin() + recovery->hi + 1, uint8_t{1});
                recoveries.push_back(std::move(*recovery));
                break;
            }
        }
    }
}

static bool RecoverFunction(AnalyzedFunction &analyzed, std::vector<const LiftedFunction *> &chain, const InlineSourceMap &map, RecoveryState &state) {
    auto &function = *analyzed.lpLiftedFunction;
    chain.push_back(&function);
    if (!map.hasLineInfo) {
        state.deadCallees[&function] = DeadCallees(analyzed, map, state);
        state.foldingCallees[&function] = FoldingCallees(analyzed, map, state);
    }
    bool changed = false;
    for (auto &inner : analyzed.innerFunctions)
        changed = RecoverFunction(inner, chain, map, state) || changed;

    std::vector<Recovery> recoveries;
    const auto &origin = function.inlineOrigin;
    // neighbours are judged by the origins this round started from, not the ones its recoveries rewrote
    const auto initial = origin;
    const auto size = static_cast<int32_t>((std::min)(origin.size(), function.instructions.size()));
    const int32_t frame = function.lpDeserialized ? function.lpDeserialized->maxstacksize : 255;
    // a body encloses another inlined into it when its own function calls that callee or defines it
    const auto encloses = [&](int32_t outer, int32_t inner) {
        if (const auto lifted = map.lifted.find(map.sources[outer].function);
            lifted != map.lifted.end() && std::ranges::contains(lifted->second->recoveredCalls, inner))
            return true;
        for (int32_t at = map.sources[inner].parent, steps = 0; at >= 0 && steps <= static_cast<int32_t>(map.sources.size()); at = map.sources[at].parent, ++steps)
            if (at == outer)
                return true;
        return false;
    };
    // the rest of a region whose recovery stopped short: another body of the same callee, or the caller's trailing work
    bool rest = false;
    int32_t restEnclosing = -1;
    std::optional<RecoveryCache> cache;
    std::vector<uint8_t> prepassed(static_cast<size_t>(size), 0);
    // An inlined body whose own lines were all overwritten by nested inlined calls leaves no source origin behind.
    // Once those nested calls are rebuilt, match an enclosing callee that names one of them in its recovered calls.
    if (map.hasLineInfo && std::ranges::any_of(function.recoveredCallAt, [](int32_t call) { return call >= 0; })) {
        int32_t currentSource = -1;
        for (int32_t index = 0; index < static_cast<int32_t>(map.sources.size()); ++index)
            if (map.sources[index].function == function.lpDeserialized) {
                currentSource = index;
                break;
            }
        auto &built = cache ? *cache : cache.emplace(BuildRecoveryCache(analyzed));
        for (int32_t pc = 0; pc < size;) {
            const int32_t call = pc < static_cast<int32_t>(function.recoveredCallAt.size()) ? function.recoveredCallAt[pc] : -1;
            if (call < 0 || (pc > 0 && function.recoveredCallAt[pc - 1] == call)) {
                ++pc;
                continue;
            }
            const int32_t inner = call < static_cast<int32_t>(function.recoveredCalls.size()) ? function.recoveredCalls[call] : -1;
            bool found = false;
            for (int32_t source = 0; inner >= 0 && source < static_cast<int32_t>(map.sources.size()) && !found; ++source) {
                if (source == inner || map.sources[source].function == function.lpDeserialized || currentSource < 0)
                    continue;
                const auto &span = map.sources[source];
                const auto &currentSpan = map.sources[currentSource];
                const bool lexicallyInside = span.parent == currentSource ||
                                             (currentSpan.firstLine >= 0 && currentSpan.lastLine >= currentSpan.firstLine &&
                                              currentSpan.firstLine <= span.firstLine && span.lastLine <= currentSpan.lastLine);
                if (!lexicallyInside || !(span.lastLine < span.firstLine || (span.lastLine == span.firstLine && !span.oneLine)))
                    continue;
                const auto lifted = map.lifted.find(span.function);
                if (lifted == map.lifted.end() || !std::ranges::contains(lifted->second->recoveredCalls, inner))
                    continue;
                const auto work = static_cast<int32_t>(std::ranges::count_if(lifted->second->instructions, [](const LiftedInstruction &instruction) {
                    return instruction.operation != LiftedOperation::NOP;
                }));
                const int32_t limit = (std::min)(size - 1, pc + 4 * work + 16);
                for (int32_t hi = pc; hi <= limit; ++hi) {
                    if (function.instructions[hi].operation == LiftedOperation::RETURN)
                        break;
                    if (auto recovery = RecoverRegion(analyzed, built, chain, map, state, source, pc, hi, frame)) {
                        if (std::ranges::any_of(std::views::iota(pc, recovery->hi + 1),
                                                [&](int32_t at) { return at < size && origin[at] >= 0; }))
                            break;
                        std::fill(prepassed.begin() + pc, prepassed.begin() + recovery->hi + 1, uint8_t{1});
                        pc = recovery->hi + 1;
                        recoveries.push_back(std::move(*recovery));
                        found = true;
                        break;
                    }
                }
            }
            if (!found)
                ++pc;
        }
    }
    for (int32_t pc = 0; pc < size;) {
        if (prepassed[pc]) {
            ++pc;
            continue;
        }
        if (origin[pc] < 0) {
            ++pc;
            continue;
        }
        int32_t hi = pc;
        while (hi + 1 < size && origin[hi + 1] == origin[pc])
            ++hi;
        const std::array neighbours{pc > 0 ? initial[pc - 1] : -1, hi + 1 < size ? initial[hi + 1] : -1};
        // a body nested at the very start of its encloser is reached before any of the encloser's own work
        const auto opensWithCall = [&](int32_t source) {
            const auto lifted = map.lifted.find(map.sources[source].function);
            if (lifted == map.lifted.end())
                return true;
            const auto &calleeInstructions = lifted->second->instructions;
            for (size_t at = 0; at < calleeInstructions.size(); ++at) {
                const auto operation = calleeInstructions[at].operation;
                if (operation == LiftedOperation::NOP || operation == LiftedOperation::PREPVARARGS)
                    continue;
                if ((at < lifted->second->inlineOrigin.size() && lifted->second->inlineOrigin[at] >= 0) || operation == LiftedOperation::CALL ||
                    operation == LiftedOperation::CALLFB)
                    return true;
                if (operation != LiftedOperation::GETUPVAL && operation != LiftedOperation::MOVE && operation != LiftedOperation::LOAD &&
                    operation != LiftedOperation::GETIMPORT)
                    return false;
            }
            return true;
        };
        // a body split by one inlined into it is a fragment; it recovers once the nested call is rebuilt and rejoins it
        if (!rest && ((neighbours[0] >= 0 && neighbours[0] != origin[pc] && encloses(origin[pc], neighbours[0]) && opensWithCall(origin[pc])) ||
                      (neighbours[1] >= 0 && neighbours[1] != origin[pc] && encloses(origin[pc], neighbours[1])))) {
            pc = hi + 1;
            continue;
        }
        const auto calleeHead = [&] {
            const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
            if (lifted != map.lifted.end())
                for (const auto &instruction : lifted->second->instructions)
                    if (instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::PREPVARARGS)
                        return InlinesAs(instruction.operation, function.instructions[pc].operation);
            return false;
        };
        auto &built = cache ? *cache : cache.emplace(BuildRecoveryCache(analyzed));
        std::optional<Recovery> recovery;
        bool cut = false;
        // another body of the same callee starts where the lines fall back to the callee's first statement; a loop the compiler
        // unrolled repeats them inside one body, so only a callee without loops is cut there, and only once the run's last line was reached
        if (!rest)
            if (const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
                lifted != map.lifted.end() && std::ranges::none_of(lifted->second->instructions, [](const LiftedInstruction &instruction) {
                    const auto target = JumpTarget(instruction);
                    return target && *target <= instruction.instructionIndex;
                })) {
                const auto &callee = *lifted->second;
                int32_t first = -1;
                for (size_t at = 0; at < callee.instructions.size() && at < callee.inlineLine.size(); ++at)
                    if (callee.instructions[at].operation != LiftedOperation::NOP && callee.instructions[at].operation != LiftedOperation::PREPVARARGS) {
                        first = callee.inlineLine[at];
                        break;
                    }
                const auto &lines = function.inlineLine;
                int32_t reached = -1, last = -1;
                for (int32_t at = pc; at <= hi && at < static_cast<int32_t>(lines.size()); ++at)
                    last = (std::max)(last, lines[at]);
                for (int32_t at = pc + 1; first >= 0 && at <= hi && at < static_cast<int32_t>(lines.size()); ++at) {
                    reached = (std::max)(reached, lines[at - 1]);
                    if (lines[at] == first && lines[at - 1] > first && reached == last) {
                        recovery = RecoverRegion(analyzed, built, chain, map, state, origin[pc], pc, at - 1, frame);
                        cut = recovery && recovery->hi == at - 1;
                        break;
                    }
                }
            }
        // the caller's own work between two bodies on one line (`f(x) * 10 + f(1)`) keeps the last body's line; the next body starts
        // where the lines fall back to the callee's first one, and its head can be folded away
        const auto firstLine = [&] {
            const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
            if (lifted != map.lifted.end())
                for (size_t at = 0; at < lifted->second->instructions.size() && at < lifted->second->inlineLine.size(); ++at)
                    if (const auto operation = lifted->second->instructions[at].operation; operation != LiftedOperation::NOP && operation != LiftedOperation::PREPVARARGS)
                        return lifted->second->inlineLine[at];
            return -1;
        };
        if (const auto &lines = function.inlineLine; rest && !calleeHead())
            for (int32_t next = pc + 1, first = firstLine(); first >= 0 && next <= hi && next < static_cast<int32_t>(lines.size()) &&
                                                             !JumpTarget(function.instructions[next - 1]);
                 ++next) {
                if (lines[next] != first || lines[next - 1] <= first)
                    continue;
                if ((recovery = RecoverRegion(analyzed, built, chain, map, state, origin[pc], next, hi, frame))) {
                    std::fill(function.inlineOrigin.begin() + pc, function.inlineOrigin.begin() + next, restEnclosing);
                    pc = next;
                    break;
                }
            }
        if (!recovery && (!rest || calleeHead()))
            recovery = RecoverRegion(analyzed, built, chain, map, state, origin[pc], pc, hi, frame);
        if (!recovery) {
            if (rest)
                std::fill(function.inlineOrigin.begin() + pc, function.inlineOrigin.begin() + hi + 1, restEnclosing);
            rest = false;
            pc = hi + 1;
            continue;
        }
        // the next neighbour encloses a run's last body (a trailing FASTCALL carries its argument's line), an earlier one only if it calls the callee twice
        const bool endsRun = std::all_of(function.instructions.begin() + recovery->hi + 1, function.instructions.begin() + hi + 1, [](const auto &after) {
            const auto operation = after.operation;
            return operation == LiftedOperation::NOP || operation == LiftedOperation::FASTCALL || operation == LiftedOperation::FASTCALL1 ||
                   operation == LiftedOperation::FASTCALL2 || operation == LiftedOperation::FASTCALL2K || operation == LiftedOperation::FASTCALL3;
        });
        const auto trailing = [&](int32_t neighbour, bool last) {
            if (neighbour < 0 || neighbour == origin[pc] || !encloses(neighbour, origin[pc]) || !opensWithCall(neighbour))
                return false;
            const auto lifted = map.lifted.find(map.sources[neighbour].function);
            return last || (lifted != map.lifted.end() && std::ranges::count(lifted->second->recoveredCalls, origin[pc]) > 1);
        };
        if (rest) {
            recovery->enclosing = endsRun && trailing(neighbours[1], true) ? neighbours[1] : restEnclosing;
        } else {
            // a FASTCALL carries its argument's line, so the enclosing body's work can trail the recovered range; of two enclosers
            // the one after holds the call unless it encloses the one before
            const bool before = neighbours[0] >= 0 && neighbours[0] != origin[pc] && encloses(neighbours[0], origin[pc]);
            const bool after = trailing(neighbours[1], endsRun);
            if (before && (!after || neighbours[1] == neighbours[0] || encloses(neighbours[1], neighbours[0])))
                recovery->enclosing = neighbours[0];
            else if (after)
                recovery->enclosing = neighbours[1];
            // a body ending in two nested calls leaves the last one between other bodies: it follows its sibling's
            if (recovery->enclosing < 0 && !recoveries.empty() && recoveries.back().enclosing >= 0 && encloses(recoveries.back().enclosing, origin[pc]) &&
                std::ranges::all_of(function.instructions.begin() + recoveries.back().hi + 1, function.instructions.begin() + pc, [](const auto &between) {
                    return between.operation == LiftedOperation::NOP;
                }))
                recovery->enclosing = recoveries.back().enclosing;
        }
        rest = recovery->hi < hi && !cut;
        restEnclosing = recovery->enclosing;
        pc = recovery->hi + 1;
        // the recovered range drops the padding after its last instruction
        while (rest && pc < hi && function.instructions[pc].operation == LiftedOperation::NOP)
            ++pc;
        recoveries.push_back(std::move(*recovery));
    }
    if (!map.hasLineInfo)
        InferRecoveries(analyzed, chain, map, state, recoveries);
    else
        RecoverWitnessedBodies(analyzed, chain, map, state, recoveries);
    if (const auto insertions = state.insertions.find(&function); insertions != state.insertions.end()) {
        recoveries.insert(recoveries.end(), insertions->second.begin(), insertions->second.end());
        std::ranges::stable_sort(recoveries, [](const Recovery &a, const Recovery &b) { return a.lo != b.lo ? a.lo<b.lo : (a.hi < a.lo)>(b.hi < b.lo); });
    }
    if (!recoveries.empty()) {
        std::ranges::stable_sort(recoveries, [](const Recovery &a, const Recovery &b) { return a.lo < b.lo; });
        Splice(function, recoveries);
        ++state.generation;
        changed = true;
    }
    chain.pop_back();
    return changed;
}

bool RecoverInlinedCalls(AnalyzedFunction &root, const InlineSourceMap &map) {
    std::vector<const LiftedFunction *> chain;
    RecoveryState state;
    return RecoverFunction(root, chain, map, state);
}
