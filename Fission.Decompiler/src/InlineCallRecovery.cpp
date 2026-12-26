//
// Created by Dottik on 1/10/2026.
//

#include "InlineCallRecovery.hpp"
#include "Analysis/InstructionEffects.hpp"
#include "Analysis/ProgramEquivalence.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"

#include "SSABuilder.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cmath>
#include <cstring>
#include <format>
#include <functional>
#include <limits>
#include <list>
#include <map>
#include <ranges>
#include <span>
#include <unordered_map>
#include <utility>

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
    const auto callLine = proto.LineAt(call.instructionIndex);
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
            if (!number || proto.LineAt(instruction.instructionIndex) != callLine)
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

static std::bitset<256> Writes(const LiftedInstruction &instruction);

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
            const size_t skipOperand = guard.operation == LiftedOperation::FASTCALL ? 1 : 2;
            if (!IsFastCall(guard.operation) || guard.operands.size() <= skipOperand)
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
                if (const auto line = function.LineAt(pc))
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
                return instructions[k].instructionIndex >= 0 ? parent.LineAt(instructions[k].instructionIndex) : std::nullopt;
            };
            const auto readsOnLine = [&](size_t from, int32_t reg, int32_t line) {
                for (size_t k = from; k < instructions.size() && lineOf(k) == line; ++k) {
                    const auto &instruction = instructions[k];
                    if (Fission::RegistersRead(instruction).test(static_cast<size_t>(reg)))
                        return true;
                    if (Writes(instruction).test(static_cast<size_t>(reg)))
                        return false;
                }
                return false;
            };
            size_t created = 0;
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
                    // past `local f = function(x) return x end` the line goes on only in a body of `f` inlined right after it
                    if (run.creates && !run.other && operation != LiftedOperation::CAPTURE && operation != LiftedOperation::NOP &&
                        !readsOnLine(end, instructions[created].operands[0].value.reg, *here))
                        break;
                    if (operation == LiftedOperation::NEWCLOSURE || operation == LiftedOperation::DUPCLOSURE)
                        created = end;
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

static std::optional<int32_t> JumpTarget(const LiftedInstruction &instruction);

// a list's SETLIST, the NOP its aux word lifts to and the jump or read of the list behind it keep the stale line of an inlined last item; they belong
// with the constructor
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
                    const auto follows = [&](const LiftedInstruction &each) {
                        return each.operation == LiftedOperation::NOP || each.operation == LiftedOperation::JUMP ||
                               Fission::RegistersRead(each).test(setList.operands[0].value.reg);
                    };
                    for (size_t settle = at; settle < instructions.size() && (settle == at || follows(instructions[settle])); ++settle)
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

static void MarkCallees(LiftedFunction &function, const boost::unordered_flat_set<const DeserializedFunction *> &callees, bool every) {
    function.inlinedElsewhere = every || callees.contains(function.lpDeserialized);
    for (auto &child : function.subfunctions)
        MarkCallees(child, callees, every);
}

void MarkInlinedCallees(LiftedFunction &root, const InlineSourceMap &map) {
    boost::unordered_flat_set<const DeserializedFunction *> callees;
    CollectInlinedCallees(root, map, callees);
    // without lines no origin names a callee before the recovery compares the bodies themselves
    MarkCallees(root, callees, !map.hasLineInfo && !map.singleResultBuiltinsSpread);
}

// the compiler sends a jump to `leave`, which jumps or returns itself, straight on: to where that one goes, or to the return it was made from
static bool LeadsOn(const std::vector<LiftedInstruction> &code, int32_t leave, int32_t target) {
    const auto size = static_cast<int32_t>(code.size());
    if (leave >= size)
        return false;
    const auto &way = code[leave];
    if (way.operation == LiftedOperation::JUMP)
        return target > leave && target == Fission::JumpTargetOf(way, leave);
    while (target < size && code[target].operation == LiftedOperation::NOP)
        ++target;
    return way.operation == LiftedOperation::RETURN && target > leave && target < size && code[target].operation == LiftedOperation::RETURN &&
           code[target].operands[0].value.reg == way.operands[0].value.reg && code[target].operands[1].value.imm.n == way.operands[1].value.imm.n;
}

// An inlined body returns by jumping to its end. Where the caller's own jump stands there, the compiler sent those returns straight on
// to where that one goes; pointed back at it, every way out of the body ends in one place again. A jump to the function's return was
// made a return itself, and those returns go to the one it was.
static void RejoinBodyExits(LiftedFunction &function) {
    auto &code = function.instructions;
    const auto size = static_cast<int32_t>((std::min)(code.size(), function.inlineOrigin.size()));
    // the first jump to each instruction
    std::vector<int32_t> entry(static_cast<size_t>(size) + 1, size);
    for (int32_t at = size - 1; at >= 0; --at)
        if (const auto target = JumpTarget(code[at]); target && *target >= 0 && *target <= size)
            entry[*target] = at;
    for (int32_t first = 0, last = 0; first < size; first = last + 1) {
        last = first;
        if (function.inlineOrigin[first] < 0)
            continue;
        const auto leaves = [&](int32_t at) { return code[at].operation == LiftedOperation::JUMP || code[at].operation == LiftedOperation::RETURN; };
        // the arms of one test can hold two bodies of one function; what skips the first ahead of it enters the second
        while (last + 1 < size && function.inlineOrigin[last + 1] == function.inlineOrigin[first] && !(leaves(last) && entry[last + 1] < first))
            ++last;
        int32_t leave = last;
        if (!leaves(leave))
            for (++leave; leave < size && code[leave].operation == LiftedOperation::NOP;)
                ++leave;
        if (leave >= size || !leaves(leave))
            continue;
        for (int32_t at = first; at < leave; ++at)
            if (const auto target = JumpTarget(code[at]);
                target && *target >= 0 && code[at].operation != LiftedOperation::FORNPREP && LeadsOn(code, leave, *target))
                Fission::PointJumpAt(code[at], at, leave);
    }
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
        const auto line = function.lpDeserialized->LineAt(instruction.instructionIndex);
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
    RejoinBodyExits(function);
}

// a constant loaded in place of a table's field, the table and the field's name kept behind it
static bool StandsForField(const LiftedInstruction &instruction) { return instruction.operation == LiftedOperation::LOAD && instruction.operands.size() == 4; }

// `x or K` in place of a test that jumps over the read of such a field; behind it the table, by register or upvalue, and the field's name
static bool StandsForDefault(const LiftedInstruction &instruction) {
    return (instruction.operation == LiftedOperation::ORK || instruction.operation == LiftedOperation::ANDK) && instruction.operands.size() == 5;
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
           // equality with an argument that is constant names the constant in the test
           ((callee == LiftedOperation::JUMPIFEQ || callee == LiftedOperation::JUMPIFNOTEQ) && caller == LiftedOperation::JUMPXEQK) ||
           (callee == LiftedOperation::NEWCLOSURE && caller == LiftedOperation::DUPCLOSURE) ||
           (callee == LiftedOperation::FASTCALL2 && caller == LiftedOperation::FASTCALL2K) ||
           (callee == LiftedOperation::GETTABLE && (caller == LiftedOperation::GETTABLEN || caller == LiftedOperation::GETTABLEKS)) ||
           (callee == LiftedOperation::SETTABLE && (caller == LiftedOperation::SETTABLEN || caller == LiftedOperation::SETTABLEKS));
}

static LiftedOperation InlineClassOf(LiftedOperation operation) {
    switch (BaseOperation(operation)) {
    case LiftedOperation::GETTABLEN:
    case LiftedOperation::GETTABLEKS:
        return LiftedOperation::GETTABLE;
    case LiftedOperation::SETTABLEN:
    case LiftedOperation::SETTABLEKS:
        return LiftedOperation::SETTABLE;
    case LiftedOperation::DUPCLOSURE:
        return LiftedOperation::NEWCLOSURE;
    case LiftedOperation::FASTCALL2K:
        return LiftedOperation::FASTCALL2;
    case LiftedOperation::JUMPIFNOT:
        return LiftedOperation::JUMPIF;
    case LiftedOperation::JUMPIFNOTEQ:
    case LiftedOperation::JUMPXEQK:
        return LiftedOperation::JUMPIFEQ;
    case LiftedOperation::JUMPIFNOTLE:
        return LiftedOperation::JUMPIFLE;
    case LiftedOperation::JUMPIFNOTLT:
        return LiftedOperation::JUMPIFLT;
    default:
        return BaseOperation(operation);
    }
}

// one operation for all those that can stand for each other when inlined
static LiftedOperation InlineClass(LiftedOperation operation) {
    static const auto classes = [] {
        std::array<LiftedOperation, static_cast<size_t>(LiftedOperation::PHI) + 1> made{};
        for (size_t each = 0; each < made.size(); ++each)
            made[each] = InlineClassOf(static_cast<LiftedOperation>(each));
        return made;
    }();
    return classes[static_cast<size_t>(operation)];
}

// operands the two forms share: DUPCLOSURE also carries its prototype's id, a test against a constant which way it goes
static size_t AlignedOperands(const LiftedInstruction &instruction) {
    return instruction.operation == LiftedOperation::DUPCLOSURE || StandsForField(instruction)   ? 2
           : instruction.operation == LiftedOperation::JUMPXEQK || StandsForDefault(instruction) ? 3
                                                                                                 : instruction.operands.size();
}

static std::optional<std::string> ConstantKey(const LuauConstant &constant) {
    switch (constant.kType) {
    case LUA_TNIL:
        return constant.IsClassShape() ? std::nullopt : std::optional<std::string>{"nil"};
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
    // an import's constant slot is empty; its path is in the auxiliary word
    if (instruction.operation == LiftedOperation::GETIMPORT && index == 1 && instruction.operands.size() > 2) {
        const uint32_t path = instruction.operands[2].value.imm.u;
        std::string key = "i";
        for (uint32_t part = 0; part < path >> 30; ++part) {
            const uint32_t k = path >> (20 - 10 * part) & 1023;
            if (k >= owner.constants.size() || !std::holds_alternative<LuauString>(owner.constants[k].constantData))
                return std::nullopt;
            key += "." + std::get<LuauString>(owner.constants[k].constantData);
        }
        return key;
    }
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
        if (const auto range = SSABuilder::GetImplicitReads(instruction); range && !reads)
            for (int32_t reg = range->first; reg < (range->open ? 256 : (std::min)(256, range->first + range->count)) && !reads; ++reg)
                reads = pending.test(static_cast<size_t>(reg));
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

static bool Tests(LiftedOperation operation) {
    return BaseOperation(operation) == LiftedOperation::JUMPXEQK || NegatedTest(BaseOperation(operation)).has_value();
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
    // instructions whose value, unread otherwise, this call takes for a parameter its callee never reads
    std::vector<int32_t> unread = {};
    // constants the function lacks, by the load in `code` that needs each
    std::vector<std::pair<size_t, LuauConstant>> constants = {};
};

struct RecoveryState {
    // what a function's code does to registers, per pc; dropped once a splice rewrites it
    struct FlowFacts {
        std::vector<std::bitset<256>> changed;
        // the lowest register whose captured variables end there, 256 for none
        std::vector<int32_t> closes;
        // jumps back, as (from, to)
        std::vector<std::pair<int32_t, int32_t>> backward;
        // registers some closure captures by reference
        std::bitset<256> captured;
        // filled on demand: variables captured by reference and still open on some path here, and registers read from here on
        std::vector<std::bitset<256>> open, live;
        // filled on demand: where each register is changed, in order, and whether a list takes the closure made at a place
        std::map<int32_t, std::vector<int32_t>> changedAt;
        boost::unordered_flat_map<int32_t, bool> listed;
    };
    std::unordered_map<const LiftedFunction *, FlowFacts> facts;
    // (function, its upvalue, the closure known not to run) -> whether running the function may store the upvalue
    std::map<std::tuple<const LiftedFunction *, int32_t, const DeserializedFunction *>, bool> stores;
    // captures a recovered call needs in an enclosing function, spliced when that function is processed
    std::map<const LiftedFunction *, std::vector<Recovery>> insertions;
    // (parent, child creation pc, captured from an upvalue, register or upvalue index) -> the child's upvalue index
    std::map<std::tuple<const LiftedFunction *, int32_t, bool, int32_t>, int32_t> added;
    // functions some creator shares another's copy of: what one is given beside its captures the other is not
    std::unordered_set<const DeserializedFunction *> shared;
    // without line info: per function, the local functions it creates whose closure nothing reads, so every call to them was inlined
    std::unordered_map<const LiftedFunction *, std::vector<std::pair<const DeserializedFunction *, bool>>> localCallees;
    // per function, the local functions it creates that are branch-free arithmetic the compiler folds whole under constant arguments
    std::unordered_map<const LiftedFunction *, std::vector<const DeserializedFunction *>> foldingCallees;
    // no call was recovered yet
    bool asCompiled = false;
    // per function, the ones it calls by an upvalue, and whether it calls one it was given
    struct Calls {
        bool unknown = false;
        std::vector<int32_t> known;
    };
    std::unordered_map<int32_t, Calls> calls;
    // per function, the calls of it the compiler left as calls, by the first eight arguments, empty where not constant
    using Constants = std::array<std::string, 8>;
    std::optional<std::unordered_map<int32_t, std::vector<Constants>>> leftCalls;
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
        // work that need not show: what a constant argument folds away, or a store into the caller's local
        std::vector<bool> foldable;
        // the earlier work that computes what each foldable one does with: it folds only where they all do
        std::vector<std::vector<size_t>> needs;
        // the registers each work reads that hold what other foldable work gave them, by how far above its own first register for a call's
        // arguments and by operand for the rest: folded, that work leaves a constant there
        struct Fed {
            int32_t where;
            size_t by;
        };
        std::vector<std::vector<Fed>> fed;
        // the work left out by each way the first few tests of constant arguments can go, the first leaving out nothing, and by any other test
        std::vector<std::vector<bool>> ways;
        std::vector<bool> loose;
        // the instructions of `body` an inlined one can open with
        std::vector<size_t> opening;
        // something other than the calls inlined still reads the function
        bool read = false;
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
    std::map<std::pair<const LiftedFunction *, const DeserializedFunction *>, std::pair<uint64_t, std::vector<int32_t>>> creations;
    std::map<std::pair<const LiftedFunction *, int32_t>, std::pair<uint64_t, std::vector<bool>>> reachedAvoiding;
};

// Where the function creates `function`'s closure: more than once in a loop the compiler unrolled.
static const std::vector<int32_t> &Creations(const LiftedFunction &owner, const DeserializedFunction *function, RecoveryState &state) {
    auto &[generation, creations] = state.creations[{&owner, function}];
    if (generation != state.generation + 1) {
        generation = state.generation + 1;
        creations.clear();
        for (const auto &instruction : owner.instructions)
            if (CreatesClosure(instruction, *owner.lpDeserialized, function))
                creations.push_back(instruction.instructionIndex);
    }
    return creations;
}

// The one place the function creates `function`'s closure, if there is just one.
static std::optional<int32_t> SoleCreation(const LiftedFunction &owner, const DeserializedFunction *function, RecoveryState &state) {
    const auto &creations = Creations(owner, function, state);
    return creations.size() == 1 ? std::optional{creations.front()} : std::nullopt;
}

// Where control may go from `pc`; -1 for nowhere.
static std::array<int32_t, 2> Successors(const std::vector<LiftedInstruction> &instructions, int32_t pc) {
    const auto &instruction = instructions[pc];
    if (instruction.operation == LiftedOperation::RETURN)
        return {-1, -1};
    const auto size = static_cast<int32_t>(instructions.size());
    const auto within = [&](int32_t at) { return at >= 0 && at < size ? at : -1; };
    const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
    if (!jump || instruction.operands.size() <= jump->first)
        return {within(pc + 1), -1};
    return {within(Fission::JumpTargetOf(instruction, pc)), JumpsAlways(instruction.operation) ? -1 : within(pc + 1)};
}

// Every path from the function's entry to `to` passes through `from`.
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
            for (const int32_t next : Successors(instructions, pc))
                if (next >= 0 && next != from && !seen[next]) {
                    seen[next] = true;
                    pending.push_back(next);
                }
        }
    }
    return !seen[static_cast<size_t>(to)];
}

static RecoveryState::FlowFacts &FactsOf(const LiftedFunction &function, RecoveryState &state) {
    auto &facts = state.facts[&function];
    const auto &instructions = function.instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    if (facts.changed.size() == instructions.size())
        return facts;
    facts = {};
    facts.changed.reserve(instructions.size());
    facts.closes.assign(instructions.size(), 256);
    for (int32_t pc = 0; pc < size; ++pc) {
        const auto &instruction = instructions[pc];
        facts.changed.push_back(Fission::RegistersChanged(instruction));
        for (const int32_t next : Successors(instructions, pc))
            if (next >= 0 && next <= pc)
                facts.backward.emplace_back(pc, next);
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && EffectiveCaptureMode(instruction) == LCT_REF)
            facts.captured.set(instruction.operands[1].value.reg);
    }
    for (const auto &[pc, lowest] : function.upvalueCloses)
        if (pc >= 0 && pc < size)
            facts.closes[pc] = (std::min)(facts.closes[pc], static_cast<int32_t>(lowest));
    return facts;
}

// Per pc, the registers holding a variable a closure captured by reference and nothing has closed yet, on some path there.
static const std::vector<std::bitset<256>> &OpenAt(const LiftedFunction &function, RecoveryState &state) {
    auto &facts = FactsOf(function, state);
    if (!facts.open.empty())
        return facts.open;
    const auto &instructions = function.instructions;
    facts.open.resize(instructions.size() + 1);
    std::vector<int32_t> pending;
    for (int32_t pc = 0; pc < static_cast<int32_t>(instructions.size()); ++pc)
        if (instructions[pc].operation == LiftedOperation::CAPTURE)
            pending.push_back(pc);
    while (!pending.empty()) {
        const int32_t pc = pending.back();
        pending.pop_back();
        const auto &instruction = instructions[pc];
        auto open = facts.open[pc];
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && EffectiveCaptureMode(instruction) == LCT_REF)
            open.set(instruction.operands[1].value.reg);
        for (int32_t reg = facts.closes[pc]; reg < 256; ++reg)
            open.reset(static_cast<size_t>(reg));
        for (const int32_t next : Successors(instructions, pc))
            if (next >= 0 && (open & ~facts.open[next]).any()) {
                facts.open[next] |= open;
                pending.push_back(next);
            }
    }
    return facts.open;
}

// Per pc, the registers whose value there is read on some path from it.
static const std::vector<std::bitset<256>> &LiveAt(const LiftedFunction &function, RecoveryState &state) {
    auto &facts = FactsOf(function, state);
    if (!facts.live.empty())
        return facts.live;
    const auto &instructions = function.instructions;
    facts.live.resize(instructions.size() + 1);
    std::vector<std::bitset<256>> read;
    read.reserve(instructions.size());
    for (const auto &instruction : instructions)
        read.push_back(Fission::RegistersRead(instruction));
    for (bool changed = true; changed;) {
        changed = false;
        for (auto pc = static_cast<int32_t>(instructions.size()); pc-- > 0;) {
            std::bitset<256> live;
            for (const int32_t next : Successors(instructions, pc))
                if (next >= 0)
                    live |= facts.live[next];
            live = (live & ~facts.changed[pc]) | read[pc];
            if (live != facts.live[pc]) {
                facts.live[pc] = live;
                changed = true;
            }
        }
    }
    return facts.live;
}

// Whether `reg` may hold something else at `until` than `creation`, which every path there passes, left in it; asked of a captured
// variable, whether it may have ended.
static bool Disturbed(const LiftedFunction &function, int32_t creation, int32_t until, int32_t reg, bool variable, RecoveryState &state) {
    auto &facts = FactsOf(function, state);
    const auto &instructions = function.instructions;
    int32_t end = until;
    for (bool grown = true; grown;) {
        grown = false;
        for (const auto &[from, to] : facts.backward)
            if (from >= end && to > creation && to <= end) {
                end = from + 1;
                grown = true;
            }
    }
    const auto [found, fresh] = facts.changedAt.try_emplace(variable ? -1 - reg : reg);
    auto &places = found->second;
    if (fresh)
        for (int32_t pc = 0; pc < static_cast<int32_t>(instructions.size()); ++pc)
            if (variable ? facts.closes[pc] <= reg : facts.changed[pc].test(static_cast<size_t>(reg)))
                places.push_back(pc);
    std::vector<int32_t> pending(std::ranges::upper_bound(places, creation), std::ranges::lower_bound(places, (std::max)(end, creation + 1)));
    if (pending.empty())
        return false;
    std::vector<bool> seen(instructions.size(), false);
    while (!pending.empty()) {
        const int32_t pc = pending.back();
        pending.pop_back();
        for (const int32_t next : Successors(instructions, pc)) {
            if (next == until)
                return true;
            if (next < 0 || next == creation || seen[next])
                continue;
            seen[next] = true;
            pending.push_back(next);
        }
    }
    return false;
}

// Whether a list takes the closure from the register it is created in, which a function with a name is copied out of.
static bool WrittenInList(const LiftedFunction &function, int32_t creation, RecoveryState &state) {
    const auto [known, fresh] = FactsOf(function, state).listed.try_emplace(creation, false);
    if (!fresh)
        return known->second;
    const int32_t reg = function.instructions[creation].operands[0].value.reg;
    for (auto pc = static_cast<size_t>(creation) + 1; pc < function.instructions.size(); ++pc) {
        const auto &instruction = function.instructions[pc];
        if (instruction.operation == LiftedOperation::SETLIST && Fission::RegistersRead(instruction).test(static_cast<size_t>(reg)))
            return known->second = instruction.operands[0].value.reg != reg;
        if (Writes(instruction).test(static_cast<size_t>(reg)))
            return false;
    }
    return false;
}

// The last place the function creates `function`'s closure whose register surely holds it at `until`: copies of a body create their own.
static std::optional<int32_t> CreationHeld(const LiftedFunction &owner, const DeserializedFunction *function, int32_t until, RecoveryState &state) {
    for (const int32_t creation : Creations(owner, function, state) | std::views::reverse)
        if (creation < until && Dominates(owner, creation, until, state) &&
            !Disturbed(owner, creation, until, owner.instructions[creation].operands[0].value.reg, false, state) && !WrittenInList(owner, creation, state))
            return creation;
    return std::nullopt;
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

static bool StoresUpvalue(const LiftedFunction &function, int32_t upvalue, const DeserializedFunction *except, RecoveryState &state, const InlineSourceMap &map,
                          int32_t depth);

// Whether a closure `function` makes may store what it captures by `mode` from the register or upvalue `index`; `except` is known not to run.
static bool ClosuresStore(const LiftedFunction &function, int32_t mode, int32_t index, const DeserializedFunction *except, RecoveryState &state,
                          const InlineSourceMap &map, int32_t depth = 0) {
    const auto &instructions = function.instructions;
    size_t creation = 0;
    for (size_t pc = 1; pc < instructions.size(); ++pc) {
        const auto &capture = instructions[pc];
        if (capture.operation != LiftedOperation::CAPTURE)
            continue;
        if (instructions[pc - 1].operation != LiftedOperation::CAPTURE)
            creation = pc - 1;
        if (capture.operands.size() < 2 || EffectiveCaptureMode(capture) != mode || capture.operands[1].value.reg != index)
            continue;
        const auto *proto = ClosureProto(instructions[creation], function, state, map);
        const auto child = proto ? map.lifted.find(proto) : map.lifted.end();
        if (child == map.lifted.end() || depth > 16 || StoresUpvalue(*child->second, static_cast<int32_t>(pc - creation - 1), except, state, map, depth + 1))
            return true;
    }
    return false;
}

static bool StoresUpvalue(const LiftedFunction &function, int32_t upvalue, const DeserializedFunction *except, RecoveryState &state, const InlineSourceMap &map,
                          int32_t depth) {
    const auto key = std::make_tuple(&function, upvalue, except);
    // a closure asked about while its own answer is pending counts as storing
    if (const auto [known, fresh] = state.stores.emplace(key, true); !fresh)
        return known->second;
    const bool stores = (function.lpDeserialized != except && std::ranges::any_of(function.instructions,
                                                                                  [&](const LiftedInstruction &instruction) {
                                                                                      return instruction.operation == LiftedOperation::SETUPVAL &&
                                                                                             instruction.operands.size() > 1 &&
                                                                                             instruction.operands[1].value.imm.n == upvalue;
                                                                                  })) ||
                        ClosuresStore(function, LCT_UPVAL, upvalue, except, state, map, depth);
    state.stores[key] = stores;
    return stores;
}

// Whether the closure `creation` makes is only ever called, and only by the function making it.
static bool OnlyCalled(const AnalyzedFunction &analyzed, const LiftedInstruction &creation, const RecoveryState &state) {
    // a call recovered in a nested function captures it once that capture is spliced
    if (const auto added = state.insertions.find(analyzed.lpLiftedFunction);
        added != state.insertions.end() && std::ranges::any_of(added->second, [&](const Recovery &insertion) {
            const auto &capture = insertion.code.front();
            return capture.operands[0].value.imm.n != LCT_UPVAL && capture.operands[1].value.reg == creation.operands[0].value.reg;
        }))
        return false;
    const auto usedBy = [&](const LiftedInstruction &definition, const auto &allowed) {
        const SSARef made{definition.operands[0].value.reg, definition.operands[0].ssaVersion};
        const auto users = analyzed.users.find(made);
        return users == analyzed.users.end() || std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                   const bool calls = (user->operation == LiftedOperation::CALL || user->operation == LiftedOperation::CALLFB) && !user->operands.empty() &&
                                      user->operands[0].value.reg == made.regIndex;
                   return calls || allowed(*user);
               });
    };
    return usedBy(creation, [&](const LiftedInstruction &copy) {
        return copy.operation == LiftedOperation::MOVE && !copy.operands.empty() && usedBy(copy, [](const LiftedInstruction &) { return false; });
    });
}

// A variable a closure captured: the level in the chain declaring it, its register there, and the creation that captured it.
struct CapturedVariable {
    size_t level;
    int32_t reg, creation;
    bool byReference;
};

// The variable `child`'s upvalue names, while every creation of each closure on the way out from `level` captures the same one; there, `made` alone counts.
static std::optional<CapturedVariable> CapturedLocal(
    std::span<const LiftedFunction *const> chain, size_t level, const DeserializedFunction *child, int32_t upvalue, RecoveryState &state,
    std::optional<int32_t> made = {}
) {
    for (;; made.reset()) {
        const auto &owner = *chain[level];
        const auto creations = made ? std::span<const int32_t>{&*made, 1} : std::span<const int32_t>{Creations(owner, child, state)};
        if (creations.empty() || upvalue < 0)
            return std::nullopt;
        const auto captureAt = [&](int32_t creation) -> const LiftedInstruction * {
            const auto at = static_cast<size_t>(creation) + 1 + static_cast<size_t>(upvalue);
            for (size_t pc = static_cast<size_t>(creation) + 1; pc <= at; ++pc)
                if (pc >= owner.instructions.size() || owner.instructions[pc].operation != LiftedOperation::CAPTURE)
                    return nullptr;
            return &owner.instructions[at];
        };
        const auto *first = captureAt(creations.front());
        if (!first)
            return std::nullopt;
        const auto &capture = *first;
        const bool byReference = EffectiveCaptureMode(capture) == LCT_REF;
        for (const int32_t creation : creations | std::views::drop(1))
            if (const auto *other = captureAt(creation);
                !other || other->operands[0].value.imm.n != capture.operands[0].value.imm.n || other->operands[1].value.reg != capture.operands[1].value.reg ||
                (capture.operands[0].value.imm.n != LCT_UPVAL && (!Dominates(owner, creations.front(), creation, state) ||
                                                                  Disturbed(owner, creations.front(), creation, capture.operands[1].value.reg, byReference, state))))
                return std::nullopt;
        if (capture.operands[0].value.imm.n != LCT_UPVAL)
            return CapturedVariable{level, static_cast<int32_t>(capture.operands[1].value.reg), creations.front(), byReference};
        if (level == 0)
            return std::nullopt;
        child = owner.lpDeserialized;
        upvalue = capture.operands[1].value.reg;
        --level;
    }
}

// The variable a capture recovery added to the function at `source` names, where the function around it captures that one in turn.
static std::optional<CapturedVariable>
AddedCapture(std::span<const LiftedFunction *const> chain, int32_t source, int32_t upvalue, RecoveryState &state, const InlineSourceMap &map) {
    const auto *function = map.sources[source].function;
    const int32_t parent = map.sources[source].parent;
    const auto around = parent >= 0 ? map.lifted.find(map.sources[parent].function) : map.lifted.end();
    if (around == map.lifted.end() || upvalue < map.upvalues.at(function))
        return std::nullopt;
    const auto &code = around->second->instructions;
    const auto creation = SoleCreation(*around->second, function, state);
    const auto at = creation ? static_cast<size_t>(*creation) + 1 + static_cast<size_t>(upvalue) : code.size();
    if (at >= code.size() || code[at].operation != LiftedOperation::CAPTURE || code[at].operands[0].value.imm.n != LCT_UPVAL ||
        !std::all_of(code.begin() + *creation + 1, code.begin() + static_cast<std::ptrdiff_t>(at), [](const LiftedInstruction &between) {
            return between.operation == LiftedOperation::CAPTURE;
        }))
        return std::nullopt;
    for (size_t level = chain.size(); level-- > 0;)
        if (!Creations(*chain[level], map.sources[parent].function, state).empty())
            return CapturedLocal(chain, level, map.sources[parent].function, code[at].operands[1].value.reg, state);
    return std::nullopt;
}

// Where `chain.back()` can read the callee's closure at `until`: a register still holding it, or one of its upvalues. When every call was
// inlined the compiler never captured the closure; the capture is then added, but only when `commit` is set.
static std::optional<ClosureAccess> EnsureClosure(std::span<const LiftedFunction *const> chain, const DeserializedFunction *callee, int32_t until,
                                                  RecoveryState &state, const InlineSourceMap &map, bool commit) {
    const auto &function = *chain.back();
    if (const auto creation = CreationHeld(function, callee, until, state)) {
        const int32_t reg = function.instructions[*creation].operands[0].value.reg;
        // the compiler inlines no function whose variable is set again, and such a variable is captured by reference
        for (auto pc = static_cast<size_t>(*creation) + 1;
             FactsOf(function, state).captured.test(static_cast<size_t>(reg)) && pc < function.instructions.size(); ++pc) {
            const auto &next = function.instructions[pc];
            if (Writes(next).test(static_cast<size_t>(reg)))
                break;
            if (next.operation == LiftedOperation::CAPTURE && next.operands[1].value.reg == reg && EffectiveCaptureMode(next) == LCT_REF)
                return std::nullopt;
        }
        if (FactsOf(function, state).captured.test(static_cast<size_t>(reg)) && ClosuresStore(function, LCT_REF, reg, nullptr, state, map))
            return std::nullopt;
        return ClosureAccess{false, reg};
    }
    if (chain.size() < 2 || SoleCreation(function, callee, state))
        return std::nullopt;
    const auto &parent = *chain[chain.size() - 2];
    const auto children = Creations(parent, function.lpDeserialized, state);
    std::optional<ClosureAccess> outer;
    for (const int32_t child : children) {
        if (static_cast<size_t>(child) < parent.inlineOrigin.size() && parent.inlineOrigin[child] >= 0)
            return std::nullopt;
        const auto access = EnsureClosure(chain.first(chain.size() - 1), callee, child, state, map, commit);
        // a closure created into the callee's own register captures itself
        if (!access || (outer && (access->upvalue != outer->upvalue || access->index != outer->index)) ||
            (!access->upvalue && Writes(parent.instructions[child]).test(static_cast<size_t>(access->index))))
            return std::nullopt;
        outer = access;
    }
    if (!outer)
        return std::nullopt;
    const auto endOf = [&](int32_t child) {
        auto pc = static_cast<size_t>(child) + 1;
        while (pc < parent.instructions.size() && parent.instructions[pc].operation == LiftedOperation::CAPTURE)
            ++pc;
        return static_cast<int32_t>(pc);
    };
    const int32_t captures = endOf(children.front()) - children.front() - 1;
    if (std::ranges::any_of(children, [&](int32_t child) { return endOf(child) - child - 1 != captures; }))
        return std::nullopt;
    for (int32_t upvalue = 0; upvalue < captures; ++upvalue)
        if (std::ranges::all_of(children, [&](int32_t child) {
                const auto &capture = parent.instructions[child + 1 + upvalue];
                return (capture.operands[0].value.imm.n == LCT_UPVAL) == outer->upvalue && capture.operands[1].value.reg == outer->index &&
                       EffectiveCaptureMode(capture) != LCT_REF;
            }))
            return ClosureAccess{true, upvalue};
    if (const auto added = state.added.find(std::make_tuple(&parent, children.front(), outer->upvalue, outer->index)); added != state.added.end())
        return ClosureAccess{true, added->second};
    if (state.shared.contains(function.lpDeserialized))
        return std::nullopt;
    // a function under several parents gets its captures from each apart
    const int32_t index = captures + static_cast<int32_t>(std::ranges::count_if(state.added, [&](const auto &added) {
        return std::get<0>(added.first) == &parent && std::get<1>(added.first) == children.front();
    }));
    if (index >= 200)
        return std::nullopt;
    if (commit) {
        LiftedOperand mode{};
        mode.type = LiftedOperandType::ImmediateInteger;
        mode.value.imm.n = outer->upvalue ? LCT_UPVAL : LCT_VAL;
        LiftedOperand captured = Register(outer->index);
        for (const int32_t child : children) {
            state.insertions[&parent].push_back(Recovery{endOf(child), endOf(child) - 1, -1, {LiftedInstruction{LiftedOperation::CAPTURE, -1, {mode, captured}}}});
            state.added.emplace(std::make_tuple(&parent, child, outer->upvalue, outer->index), index);
        }
        auto &upvalues = function.lpDeserialized->nups;
        upvalues = (std::max)(upvalues, static_cast<decltype(function.lpDeserialized->nups)>(index + 1));
    }
    return ClosureAccess{true, index};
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

// Operations folded on constants, choices included.
// gives one of its operands by the truth of the first: with that constant, the compiler leaves only the operand given
static bool Chooses(LiftedOperation operation) {
    const auto base = BaseOperation(operation);
    return base == LiftedOperation::OR || base == LiftedOperation::AND;
}

static bool Evaluates(LiftedOperation operation) { return Folds(operation) || Chooses(operation) || operation == LiftedOperation::CONDVALUE; }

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

// The functions created here that the compiler could have inlined, with whether anything still reads them.
static std::vector<std::pair<const DeserializedFunction *, bool>>
LocalCallees(const AnalyzedFunction &analyzed, const InlineSourceMap &map, RecoveryState &state) {
    std::vector<std::pair<const DeserializedFunction *, bool>> callees;
    const auto &function = *analyzed.lpLiftedFunction;
    const auto &instructions = function.instructions;
    for (const auto &creation : instructions) {
        const auto *proto = ClosureProto(creation, function, state, map);
        if (!proto || proto->isvararg || !map.lifted.contains(proto) || creation.operands.empty())
            continue;
        const auto users = analyzed.users.find(SSARef{static_cast<uint8_t>(creation.operands[0].value.reg), creation.operands[0].ssaVersion});
        // a call is inlined through a local set only once, and a closure captures any other by reference
        if (OpenAt(function, state)[static_cast<size_t>(creation.instructionIndex)].test(static_cast<size_t>(creation.operands[0].value.reg)) ||
            (users != analyzed.users.end() && std::ranges::any_of(users->second, [](const LiftedInstruction *user) {
                 return user->operation == LiftedOperation::CAPTURE && EffectiveCaptureMode(*user) == LCT_REF;
             })))
            continue;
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
        callees.emplace_back(proto, read);
    }
    return callees;
}

// Whether all the work of an inlined `source` sits on lines of the calls inlined into it.
static bool LeavesNoLine(const LiftedFunction &function, int32_t source, const InlineSourceMap &map) {
    return std::ranges::none_of(function.instructions, [&](const LiftedInstruction &instruction) {
        const auto at = static_cast<size_t>(instruction.instructionIndex);
        const int32_t line = at < function.inlineLine.size() ? function.inlineLine[at] : -1;
        switch (instruction.operation) {
        case LiftedOperation::NOP:
        case LiftedOperation::PREPVARARGS:
        case LiftedOperation::MOVE:
        case LiftedOperation::GETUPVAL:
        case LiftedOperation::RETURN:
            return false;
        default:
            return line >= 0 && static_cast<size_t>(line) < map.innermostByLine.size() && map.innermostByLine[static_cast<size_t>(line)] == source;
        }
    });
}

// copies and loads alone are no evidence of a call: the compiler can fold a whole call down to its result
static bool Works(const LiftedInstruction &instruction) {
    const auto operation = instruction.operation;
    return operation != LiftedOperation::MOVE && operation != LiftedOperation::LOAD && operation != LiftedOperation::LOADNJUMP &&
           operation != LiftedOperation::JUMP && operation != LiftedOperation::RETURN && operation != LiftedOperation::GETUPVAL;
}

// work of its own, not a part of the operation next to it
static bool WorksAlone(const LiftedInstruction &instruction) {
    return Works(instruction) && instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::CAPTURE &&
           !IsFastCall(instruction.operation);
}

// a call, or something only made to be used: arithmetic and field accesses read the same wherever they stand
static bool Distinctive(LiftedOperation operation) {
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
}

// The evidence without line info that a region is a body of some callee, by the work of it that shows and that is missing.
struct Evidence {
    size_t shown = 0, missing = 0, distinct = 0;

    void Add(LiftedOperation operation, bool shows) { shown += shows, missing += !shows, distinct += shows && Distinctive(operation); }
    // more than one plain operation, and unless all of it is there a call or a constructor: arithmetic alone reads the same as the caller's own
    // statement; more, and most of the work, for a function whose other uses explain its being there
    bool Suffices(bool read) const {
        return shown + distinct >= (read ? 4 : 2) && ((missing == 0 && !read) || distinct > 0) && (!read || shown >= 2 * missing);
    }
};

// Whether some work of `callee` is bound to show in every inlined body of it, and none of it does in `code`.
static bool HoldsNoBodyOf(const LiftedFunction &callee, std::span<const LiftedInstruction> code) {
    const auto &body = callee.instructions;
    // a builtin's call can fold away, and an arm can be dropped
    if (std::ranges::any_of(body, [](const LiftedInstruction &instruction) { return IsFastCall(instruction.operation) || JumpTarget(instruction); }))
        return false;
    return std::ranges::any_of(body, [&](const LiftedInstruction &instruction) {
        return Works(instruction) && !Evaluates(instruction.operation) &&
               std::ranges::none_of(code, [&](const LiftedInstruction &other) { return InlinesAs(instruction.operation, other.operation); });
    });
}

// the ends past which [lo, end] is entered only at lo and left only to end + 1, likeliest first: the first at or past `minimum`, the last
// ahead of each return and the last within `limit`. A return inside is a way out the compiler made a copy of the caller's own.
static std::vector<int32_t>
ClosedEnds(const std::vector<LiftedInstruction> &instructions, const std::vector<std::vector<int32_t>> &incoming, int32_t lo, int32_t minimum, int32_t limit) {
    std::vector<int32_t> ends;
    int32_t best = -1;
    const auto settle = [&] {
        if (best >= 0 && !std::ranges::contains(ends, best))
            ends.push_back(best);
    };
    // sources past the window that jump into it, and targets past end + 1 that the window jumps to
    std::vector<int32_t> entering, leaving;
    const LiftedInstruction *returned = nullptr;
    const auto returnsAlike = [&](const LiftedInstruction &other) {
        return other.operation == LiftedOperation::RETURN && other.operands[0].value.reg == returned->operands[0].value.reg &&
               other.operands[1].value.imm.n == returned->operands[1].value.imm.n;
    };
    for (int32_t hi = lo; hi <= limit; ++hi) {
        const auto &instruction = instructions[hi];
        if (instruction.operation == LiftedOperation::RETURN) {
            settle();
            if (returned && !returnsAlike(instruction))
                return ends;
            returned = &instruction;
        }
        std::erase(entering, hi);
        if (hi > lo)
            for (const int32_t from : incoming[hi]) {
                if (from < lo) {
                    settle();
                    return ends;
                }
                if (from > hi)
                    entering.push_back(from);
            }
        if (const auto target = JumpTarget(instruction)) {
            if (*target < lo) {
                settle();
                return ends;
            }
            leaving.push_back(*target);
        }
        std::erase_if(leaving, [&](int32_t target) { return target <= hi + 1; });
        if (!entering.empty() || hi < minimum || instruction.operation == LiftedOperation::RETURN)
            continue;
        if (returned || !leaving.empty()) {
            size_t leave = static_cast<size_t>(hi) + 1;
            while (leave < instructions.size() && instructions[leave].operation == LiftedOperation::NOP)
                ++leave;
            if (leave == instructions.size() || (returned && !returnsAlike(instructions[leave])) ||
                !std::ranges::all_of(leaving, [&](int32_t target) { return LeadsOn(instructions, static_cast<int32_t>(leave), target); }))
                continue;
        }
        best = hi;
        if (ends.empty())
            settle();
    }
    settle();
    return ends;
}

// While it lives, the ways out of [lo, hi] the compiler sent past the instruction after it lead there again.
struct RejoinedExits {
    std::vector<std::pair<LiftedInstruction *, int32_t>> moved;

    RejoinedExits(std::vector<LiftedInstruction> &code, int32_t lo, int32_t hi) {
        int32_t leave = hi + 1;
        while (leave < static_cast<int32_t>(code.size()) && code[leave].operation == LiftedOperation::NOP)
            ++leave;
        for (int32_t at = lo; at <= hi; ++at)
            if (const auto target = JumpTarget(code[at]); target && *target > hi + 1 && LeadsOn(code, leave, *target)) {
                moved.emplace_back(&code[at], *target);
                Fission::PointJumpAt(code[at], at, hi + 1);
            }
    }
    ~RejoinedExits() {
        for (const auto &[jump, target] : moved)
            Fission::PointJumpAt(*jump, jump->instructionIndex, target);
    }
    RejoinedExits(const RejoinedExits &) = delete;
    RejoinedExits &operator=(const RejoinedExits &) = delete;
};

// Lookups shared by every region of one function; its instructions, blocks and SSA map are only rewritten by Splice, after the region loop.
struct RecoveryCache {
    struct Callee {
        bool nested = false;
        std::vector<const LiftedInstruction *> body;
        // per instruction of the body, the text it formats, if any
        std::vector<const std::string *> texts;
        // where the body first writes each register
        std::array<size_t, 256> firstWrite;
    };

    // instructions that are a RETURN or carry a jump target, in stream order
    std::vector<const LiftedInstruction *> control;
    std::vector<const BasicBlock *> blocks;
    boost::unordered_flat_map<const LiftedInstruction *, std::vector<SSARef>> definitions;
    std::unordered_map<const LiftedFunction *, Callee> callees;
    // registers some closure captures by reference
    std::bitset<256> referenceCaptured;
    // what the function's own upvalues name, and, per register and closure known not to run, whether another closure may store it
    std::optional<std::vector<std::optional<CapturedVariable>>> own;
    std::map<std::pair<int32_t, const DeserializedFunction *>, bool> stored;
    // the region was found by aligning a callee without line info, so it must show the callee's own work, not shape alone
    bool inferred = false;
    // that callee is also read elsewhere, so its being there is no sign that it was inlined
    bool read = false;
    // the region is a literal the caller reads where no source constant could stand, so the callee folded under constant arguments
    bool folded = false;
    // while one region is tried, the ends no shorter region that opens with it may have
    boost::unordered_flat_set<int32_t> refusedEnds;
    bool trying = false;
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

static const std::string *TextOf(const LiftedOperand &operand, const std::vector<LuauConstant> &constants) {
    if (operand.type != LiftedOperandType::ImmediateConstant || operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= constants.size())
        return nullptr;
    return std::get_if<LuauString>(&constants[operand.value.imm.k].constantData);
}

static std::optional<size_t> LastWriter(const std::vector<const LiftedInstruction *> &code, size_t before, int32_t reg) {
    while (before-- > 0)
        if (Writes(*code[before]).test(static_cast<size_t>(reg)))
            return before;
    return std::nullopt;
}

// The text the call at `at` formats, `("..."):format(...)`, which is how an interpolated string compiles.
static const std::string *FormatText(const std::vector<const LiftedInstruction *> &code, const std::vector<LuauConstant> &constants, size_t at) {
    if (BaseOperation(code[at]->operation) != LiftedOperation::CALL)
        return nullptr;
    const auto method = LastWriter(code, at, code[at]->operands[0].value.reg);
    if (!method || code[*method]->operation != LiftedOperation::NAMECALL || code[*method]->operands.size() < 3)
        return nullptr;
    const auto &operands = code[*method]->operands;
    const auto *name = TextOf(operands[2], constants);
    const auto load = name && *name == "format" ? LastWriter(code, *method, operands[1].value.reg) : std::nullopt;
    return load && code[*load]->operation == LiftedOperation::LOAD ? TextOf(code[*load]->operands[1], constants) : nullptr;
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
    scan.firstWrite.fill(scan.body.size());
    for (size_t at = scan.body.size(); at-- > 0;)
        for (const auto written = Writes(*scan.body[at]); const size_t reg : std::views::iota(size_t{0}, scan.firstWrite.size()))
            if (written.test(reg))
                scan.firstWrite[reg] = at;
    for (size_t at = 0; at < scan.body.size(); ++at)
        scan.texts.push_back(FormatText(scan.body, callee.lpDeserialized->constants, at));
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

static bool IsFinite(const FoldValue &value) {
    if (const auto *number = std::get_if<double>(&value))
        return Fission::IsFiniteDouble(*number);
    return std::ranges::all_of(std::get<1>(value), [](float lane) { return Fission::IsFiniteDouble(lane); });
}

static FoldValue Negate(const FoldValue &value) {
    if (const auto *number = std::get_if<double>(&value))
        return -*number;
    auto lanes = std::get<1>(value);
    for (auto &lane : lanes)
        lane = -lane;
    return lanes;
}

static std::optional<FoldValue> FoldConstant(const LuauConstant &constant) {
    if (constant.kType == LUA_TNUMBER)
        return std::get<double>(constant.constantData);
    if (const auto *vector = std::get_if<LuauVectorConstant>(&constant.constantData); vector && constant.kType == LUA_TVECTOR)
        if (const auto *components = std::get_if<LuauVectorConstant::Float>(&vector->components))
            return *components;
    return std::nullopt;
}

static std::optional<FoldValue> FoldLiteral(const LiftedOperand &operand, const std::vector<LuauConstant> &constants) {
    if (operand.type == LiftedOperandType::ImmediateInteger)
        return static_cast<double>(operand.value.imm.n);
    if (operand.type != LiftedOperandType::ImmediateConstant || operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= constants.size())
        return std::nullopt;
    return FoldConstant(constants[operand.value.imm.k]);
}

// Stands among the characters of a text for a value formatted with `%*`.
static constexpr int32_t kFormatted = 256;

// The characters a `string.format` text writes out; none when it asks for a conversion other than `%*`.
static std::optional<std::vector<int32_t>> FormatSymbols(std::string_view text) {
    std::vector<int32_t> symbols;
    for (size_t at = 0; at < text.size(); ++at) {
        if (text[at] != '%') {
            symbols.push_back(static_cast<unsigned char>(text[at]));
            continue;
        }
        if (++at == text.size() || (text[at] != '%' && text[at] != '*'))
            return std::nullopt;
        symbols.push_back(text[at] == '%' ? '%' : kFormatted);
    }
    return symbols;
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
        return operand ? std::optional{Negate(*operand)} : std::nullopt;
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

static std::optional<double> FoldNumbers(int32_t builtin, std::span<const double> x);

// The first `count` returns of a branch-free callee run on constant arguments, folded the way the compiler folds an inlined call.
static std::optional<std::vector<FoldValue>>
FoldCall(const LiftedFunction &callee, const InlineSourceMap &map, std::span<const std::optional<FoldValue>> arguments, int32_t count, int32_t depth = 0) {
    const auto &constants = callee.lpDeserialized->constants;
    std::array<std::optional<FoldValue>, 256> registers{};
    std::ranges::copy(arguments, registers.begin());
    int32_t shortcut = -1, builtin = -1;
    // the first result of a call to a builtin, or to a function whose inlined body was rebuilt into that call
    const auto called = [&](const LiftedInstruction &call) -> std::optional<FoldValue> {
        const int32_t base = call.operands[0].value.reg, given = call.operands[1].value.imm.n - 1;
        if (given < 0 || base + given > 255 || call.operands[2].value.imm.n != 2)
            return std::nullopt;
        const auto passed = std::span(registers).subspan(static_cast<size_t>(base) + 1, static_cast<size_t>(given));
        const auto at = static_cast<size_t>(call.instructionIndex);
        if (call.instructionIndex == shortcut) {
            std::vector<double> numbers;
            for (const auto &argument : passed)
                if (const auto *number = argument ? std::get_if<double>(&*argument) : nullptr)
                    numbers.push_back(*number);
            const auto made = numbers.size() == passed.size() ? FoldNumbers(builtin, numbers) : std::nullopt;
            return made ? std::optional<FoldValue>{*made} : std::nullopt;
        }
        if (at >= callee.recoveredCallAt.size() || callee.recoveredCallAt[at] < 0 || depth >= 8)
            return std::nullopt;
        const auto nested = map.lifted.find(map.sources[callee.recoveredCalls[callee.recoveredCallAt[at]]].function);
        const auto made = nested == map.lifted.end() || nested->first->numparams != given ? std::nullopt : FoldCall(*nested->second, map, passed, 1, depth + 1);
        return made ? std::optional{made->front()} : std::nullopt;
    };
    for (const auto &instruction : callee.instructions) {
        const auto &operands = instruction.operands;
        const auto operation = BaseOperation(instruction.operation);
        if (operation == LiftedOperation::NOP || operation == LiftedOperation::PREPVARARGS)
            continue;
        if (IsFastCall(instruction.operation)) {
            const size_t skip = instruction.operation == LiftedOperation::FASTCALL ? 1 : 2;
            if (operands.size() <= skip)
                return std::nullopt;
            shortcut = instruction.instructionIndex + 1 + static_cast<int32_t>(operands[skip].value.imm.n);
            builtin = static_cast<int32_t>(operands[0].value.imm.n);
            continue;
        }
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
        // what a call names
        if (operation == LiftedOperation::GETUPVAL || operation == LiftedOperation::GETIMPORT) {
            target.reset();
            continue;
        }
        target = operation != LiftedOperation::CALL ? Evaluate(instruction, registers, constants) : operands.size() > 2 ? called(instruction) : std::nullopt;
        if (!target && operation != LiftedOperation::LOAD && operation != LiftedOperation::MOVE)
            return std::nullopt;
    }
    return std::nullopt;
}

// A value a rebuilt call passes. `value` is set for a constant the caller's table lacks; the operand then names none.
struct InlineArgument {
    std::string key;
    LiftedOperand operand;
    std::optional<LuauConstant> value = {};
};

// The constant as the caller loads it: an immediate, an equal entry of the caller's own table, or an entry to add.
static std::optional<InlineArgument> ArgumentOf(const LuauConstant &constant, const std::vector<LuauConstant> &callerConstants) {
    const auto key = ConstantKey(constant);
    if (!key)
        return std::nullopt;
    LiftedOperand operand{};
    switch (constant.kType) {
    case LUA_TNIL:
        operand.type = LiftedOperandType::ImmediateNil;
        return InlineArgument{*key, operand};
    case LUA_TBOOLEAN:
        operand.type = LiftedOperandType::ImmediateBool;
        operand.value.imm.b = std::get<bool>(constant.constantData);
        return InlineArgument{*key, operand};
    case LUA_TNUMBER:
        if (const double value = std::get<double>(constant.constantData);
            Fission::IsFiniteDouble(value) && value >= std::numeric_limits<int16_t>::min() && value <= std::numeric_limits<int16_t>::max() &&
            Fission::SameNumber(static_cast<double>(static_cast<int32_t>(value)), value))
            return InlineArgument{*key, Integer(static_cast<int32_t>(value))};
        break;
    default:
        break;
    }
    for (size_t k = 0; k < callerConstants.size(); ++k)
        if (ConstantKey(callerConstants[k]) == key) {
            operand.type = LiftedOperandType::ImmediateConstant;
            operand.value.imm.k = static_cast<int32_t>(k);
            return InlineArgument{*key, operand};
        }
    operand.type = LiftedOperandType::ImmediateConstant;
    operand.value.imm.k = -1;
    return InlineArgument{*key, operand, constant};
}

static LuauConstant ConstantFor(const FoldValue &value) {
    LuauConstant constant{value.index() == 0 ? LUA_TNUMBER : LUA_TVECTOR};
    if (const auto *number = std::get_if<double>(&value))
        constant.constantData = *number;
    else
        constant.constantData = LuauVectorConstant(std::get<1>(value)[0], std::get<1>(value)[1], std::get<1>(value)[2], std::get<1>(value)[3]);
    return constant;
}

static InlineArgument ArgumentFor(const FoldValue &value, const std::vector<LuauConstant> &callerConstants) {
    if (value.index() == 0)
        return *ArgumentOf(ConstantFor(value), callerConstants);
    LiftedOperand operand{};
    operand.type = LiftedOperandType::ImmediateConstant;
    for (size_t k = 0; k < callerConstants.size(); ++k) {
        operand.value.imm.k = static_cast<int32_t>(k);
        if (const auto literal = FoldLiteral(operand, callerConstants); literal && SameFold(*literal, value))
            return InlineArgument{std::format("k{}", k), operand};
    }
    operand.value.imm.k = -1;
    std::string key = "v";
    for (const float lane : std::get<1>(value))
        key += std::format(".{}", std::bit_cast<uint32_t>(lane));
    return InlineArgument{std::move(key), operand, ConstantFor(value)};
}

// Tables built with constant fields, of which the program does nothing but read a field. The compiler folds such a read, but not in the bodies
// it inlines.
class ConstantTables {
    struct Table {
        boost::unordered_flat_map<std::string_view, const LuauConstant *> fields;
        bool escapes = false;
    };
    using Held = std::vector<Table *>;

    const InlineSourceMap &m_map;
    std::list<Table> m_tables;
    boost::unordered_flat_map<const LiftedInstruction *, Table *> m_made;
    boost::unordered_flat_map<LiftedFunction *, Held> m_captured;

    Table *TableOf(const LiftedFunction &function, const LiftedInstruction &instruction) {
        const auto [at, added] = m_made.emplace(&instruction, nullptr);
        if (!added)
            return at->second;
        const auto &constants = function.lpDeserialized->constants;
        const auto &shape = std::get<LuauTable>(constants[instruction.operands[1].value.imm.k].constantData);
        auto &table = m_tables.emplace_back();
        for (size_t field = 0; field < shape.keys.size() && field < shape.valueConstantIndices.size(); ++field)
            if (const int32_t value = shape.valueConstantIndices[field];
                value >= 0 && static_cast<size_t>(value) < constants.size() && !shape.keys[field].empty())
                table.fields[shape.keys[field]] = &constants[value];
        return at->second = &table;
    }

    template <typename Visit> void Walk(LiftedFunction &function, const Held &upvalues, Visit &&read) {
        std::array<Table *, 256> held{};
        auto &code = function.instructions;
        std::vector<std::pair<LiftedFunction *, Held>> children;
        for (size_t pc = 0; pc < code.size(); ++pc) {
            auto &instruction = code[pc];
            const auto operation = instruction.operation;
            const bool reads = operation == LiftedOperation::GETTABLEKS;
            Table *made = nullptr;
            if (operation == LiftedOperation::GETUPVAL) {
                if (const auto index = static_cast<size_t>(instruction.operands[1].value.imm.n); index < upvalues.size())
                    made = upvalues[index];
            } else if (operation == LiftedOperation::SETUPVAL) {
                if (const auto index = static_cast<size_t>(instruction.operands[1].value.imm.n); index < upvalues.size() && upvalues[index])
                    upvalues[index]->escapes = true;
            } else if (operation == LiftedOperation::DUPTABLE) {
                made = TableOf(function, instruction);
            } else if (reads) {
                if (auto *table = held[instruction.operands[1].value.reg])
                    read(function, instruction, *table);
            } else if (operation == LiftedOperation::NEWCLOSURE || operation == LiftedOperation::DUPCLOSURE) {
                Held captured;
                for (size_t at = pc + 1; at < code.size() && code[at].operation == LiftedOperation::CAPTURE; ++at) {
                    const auto &operands = code[at].operands;
                    if (operands[0].value.imm.n != 2)
                        captured.push_back(held[operands[1].value.reg]);
                    else if (const auto index = static_cast<size_t>(operands[1].value.imm.n); index < upvalues.size())
                        captured.push_back(upvalues[index]);
                    else
                        captured.push_back(nullptr);
                }
                if (auto *child = Child(function, instruction))
                    children.emplace_back(child, std::move(captured));
            }
            if (!reads && operation != LiftedOperation::CAPTURE && operation != LiftedOperation::GETTABLE && operation != LiftedOperation::GETTABLEN)
                if (const auto read = Fission::RegistersRead(instruction); read.any())
                    for (size_t reg = 0; reg < held.size(); ++reg)
                        if (held[reg] && read.test(reg))
                            held[reg]->escapes = true;
            const auto changed = Fission::RegistersChanged(instruction);
            for (size_t reg = 0; reg < held.size(); ++reg)
                if (changed.test(reg))
                    held[reg] = nullptr;
            if (made)
                held[instruction.operands[0].value.reg] = made;
        }
        for (auto &[child, captured] : children) {
            const auto [at, added] = m_captured.emplace(child, captured);
            // made in two places of different variables
            if (!added && at->second != captured)
                for (const auto &variables : {at->second, captured})
                    for (auto *table : variables)
                        if (table)
                            table->escapes = true;
        }
        for (auto &child : function.subfunctions)
            if (const auto captured = m_captured.find(&child); captured != m_captured.end())
                Walk(child, Held(captured->second), read);
    }

    LiftedFunction *Child(LiftedFunction &function, const LiftedInstruction &instruction) const {
        const DeserializedFunction *proto = nullptr;
        const auto &owner = *function.lpDeserialized;
        const int32_t k = instruction.operands[1].value.imm.k;
        if (instruction.operation == LiftedOperation::NEWCLOSURE)
            proto = k >= 0 && static_cast<size_t>(k) < owner.subfunctions.size() ? owner.subfunctions[k] : nullptr;
        else if (k >= 0 && static_cast<size_t>(k) < owner.constants.size() && std::holds_alternative<LuauProto>(owner.constants[k].constantData))
            proto = std::get<LuauProto>(owner.constants[k].constantData);
        const auto child = std::ranges::find(function.subfunctions, proto, &LiftedFunction::lpDeserialized);
        return proto && child != function.subfunctions.end() ? &*child : nullptr;
    }

    // Whether the function the instruction was inlined from reads that field on its line itself, by its name or by a value it was given.
    bool ReadAsWritten(const LiftedFunction &function, size_t pc, const Table &table) const {
        const auto callee = m_map.lifted.find(m_map.sources[function.inlineOrigin[pc]].function);
        if (callee == m_map.lifted.end())
            return true;
        const auto &body = *callee->second;
        const auto named = [](const LiftedFunction &owner, const LiftedInstruction &instruction) -> std::string_view {
            return std::get<std::string>(owner.lpDeserialized->constants[instruction.operands[2].value.imm.k].constantData);
        };
        // on that line, in order: the reads by a value, those by a name, and the literals
        struct Written {
            enum : uint8_t { ByValue, Named, Literal } kind;
            std::string text;
        };
        std::vector<Written> written;
        for (size_t at = 0; at < body.instructions.size() && at < body.inlineLine.size(); ++at) {
            const auto &instruction = body.instructions[at];
            if (body.inlineLine[at] != function.inlineLine[pc])
                continue;
            if (instruction.operation == LiftedOperation::GETTABLEKS)
                written.push_back({Written::Named, std::string(named(body, instruction))});
            else if (instruction.operation == LiftedOperation::GETTABLE)
                written.push_back({Written::ByValue, {}});
            else
                for (const auto &operand : instruction.operands)
                    if (auto literal = LiteralKey(operand, body.lpDeserialized->constants))
                        written.push_back({Written::Literal, std::move(*literal)});
        }
        if (std::ranges::none_of(written, [name = named(function, function.instructions[pc])](const Written &one) {
                return one.kind == Written::ByValue || (one.kind == Written::Named && one.text == name);
            }))
            return false;
        size_t first = pc, next = 0;
        while (first > 0 && function.inlineOrigin[first - 1] == function.inlineOrigin[pc] && function.inlineLine[first - 1] == function.inlineLine[pc])
            --first;
        for (size_t at = first; at <= pc; ++at) {
            const auto &instruction = function.instructions[at];
            const bool field = instruction.operation == LiftedOperation::GETTABLEKS;
            if (!field && instruction.operation != LiftedOperation::GETTABLE && instruction.operation != LiftedOperation::GETTABLEN)
                continue;
            const auto name = field ? named(function, instruction) : std::string_view{};
            const auto value = field ? table.fields.find(name) : table.fields.end();
            const auto literal = value == table.fields.end() ? std::nullopt : ConstantKey(*value->second);
            while (next < written.size() && written[next].kind != Written::ByValue &&
                   !(field && written[next].kind == Written::Named && written[next].text == name) &&
                   !(written[next].kind == Written::Literal && written[next].text == literal))
                ++next;
            if (at == pc)
                return next >= written.size() || written[next].kind != Written::Literal;
            ++next;
        }
        return true;
    }

  public:
    explicit ConstantTables(const InlineSourceMap &map) : m_map(map) {}

    void Fold(LiftedFunction &root) {
        Walk(root, {}, [](LiftedFunction &, LiftedInstruction &, Table &) {});
        if (m_tables.empty() || std::ranges::all_of(m_tables, &Table::escapes))
            return;
        std::vector<std::pair<LiftedFunction *, LiftedInstruction *>> folded;
        std::vector<LuauConstant> values;
        Walk(root, {}, [&](LiftedFunction &function, LiftedInstruction &instruction, Table &table) {
            const auto pc = static_cast<size_t>(&instruction - function.instructions.data());
            if (table.escapes || pc >= function.inlineOrigin.size() || function.inlineOrigin[pc] < 0)
                return;
            const std::string_view name = std::get<std::string>(function.lpDeserialized->constants[instruction.operands[2].value.imm.k].constantData);
            if (const auto field = table.fields.find(name); field != table.fields.end() && !ReadAsWritten(function, pc, table)) {
                folded.emplace_back(&function, &instruction);
                values.push_back(*field->second);
            }
        });
        for (size_t at = 0; at < folded.size(); ++at) {
            auto &[function, instruction] = folded[at];
            auto &constants = function->lpDeserialized->constants;
            auto loaded = ArgumentOf(values[at], constants);
            if (!loaded)
                continue;
            if (loaded->value) {
                loaded->operand.value.imm.k = static_cast<int32_t>(constants.size());
                constants.push_back(std::move(values[at]));
            }
            instruction->operation = LiftedOperation::LOAD;
            instruction->operands = {instruction->operands[0], loaded->operand, instruction->operands[1], instruction->operands[2]};
            JoinDefault(*function, static_cast<int32_t>(instruction - function->instructions.data()));
        }
    }

  private:
    // `x or T.field` tests x and jumps over the read; with the constant known it is one instruction
    static void JoinDefault(LiftedFunction &function, int32_t read) {
        auto &code = function.instructions;
        auto &load = code[read];
        const auto &target = load.operands[0];
        const bool upvalue = read > 0 && code[read - 1].operation == LiftedOperation::GETUPVAL && code[read - 1].operands[0].value.reg == target.value.reg;
        const int32_t at = read - (upvalue ? 2 : 1);
        if (at < 0 || (code[at].operation != LiftedOperation::JUMPIF && code[at].operation != LiftedOperation::JUMPIFNOT) ||
            code[at].operands[0].value.reg != target.value.reg || function.inlineOrigin[at] != function.inlineOrigin[read])
            return;
        int32_t next = read + 1;
        while (next < static_cast<int32_t>(code.size()) && code[next].operation == LiftedOperation::NOP)
            ++next;
        const auto past = JumpTarget(code[at]);
        if (!past || *past <= read || (*past > next && !LeadsOn(code, next, *past)))
            return;
        auto constant = load.operands[1];
        if (constant.type != LiftedOperandType::ImmediateConstant) {
            auto &constants = function.lpDeserialized->constants;
            const bool truth = constant.type == LiftedOperandType::ImmediateBool;
            LuauConstant value{truth ? LUA_TBOOLEAN : LUA_TNUMBER};
            if (truth)
                value.constantData = constant.value.imm.b;
            else
                value.constantData = static_cast<double>(constant.value.imm.n);
            const auto held = std::ranges::find(constants, ConstantKey(value), ConstantKey);
            constant.type = LiftedOperandType::ImmediateConstant;
            constant.value.imm.k = static_cast<int32_t>(held - constants.begin());
            if (held == constants.end())
                constants.push_back(std::move(value));
        }
        load.operation = code[at].operation == LiftedOperation::JUMPIF ? LiftedOperation::ORK : LiftedOperation::ANDK;
        load.operands = {target, target, constant, upvalue ? code[read - 1].operands[1] : load.operands[2], load.operands[3]};
        for (int32_t gone = at; gone < read; ++gone) {
            code[gone].operation = LiftedOperation::NOP;
            code[gone].operands.clear();
        }
    }
};

void FoldTableFields(LiftedFunction &root, const InlineSourceMap &map) {
    if (map.hasLineInfo)
        ConstantTables(map).Fold(root);
}

bool RestoreTableReads(LiftedFunction &root) {
    auto &code = root.instructions;
    bool jumps = false;
    for (int32_t at = 0; at < static_cast<int32_t>(code.size()); ++at) {
        auto &instruction = code[at];
        if (StandsForField(instruction)) {
            instruction.operation = LiftedOperation::GETTABLEKS;
            instruction.operands.erase(instruction.operands.begin() + 1);
        } else if (StandsForDefault(instruction)) {
            const auto target = instruction.operands[0], table = instruction.operands[3], name = instruction.operands[4];
            const int32_t slots = table.type == LiftedOperandType::Register ? 1 : 2;
            if (at < slots ||
                std::any_of(code.begin() + at - slots, code.begin() + at, [](const auto &slot) { return slot.operation != LiftedOperation::NOP; })) {
                instruction.operands.resize(3);
                continue;
            }
            auto &test = code[at - slots];
            test.operation = instruction.operation == LiftedOperation::ORK ? LiftedOperation::JUMPIF : LiftedOperation::JUMPIFNOT;
            test.operands = {target, Integer(0)};
            Fission::PointJumpAt(test, at - slots, at + 1);
            if (slots == 2) {
                code[at - 1].operation = LiftedOperation::GETUPVAL;
                code[at - 1].operands = {target, table};
            }
            instruction.operation = LiftedOperation::GETTABLEKS;
            instruction.operands = {target, slots == 2 ? target : table, name};
            jumps = true;
        }
    }
    for (auto &child : root.subfunctions)
        jumps = RestoreTableReads(child) || jumps;
    return jumps;
}

// What the compiler folds a builtin of numbers to, for the ones giving a number.
static std::optional<double> FoldNumbers(int32_t builtin, std::span<const double> x) {
    constexpr double kRadDeg = 3.14159265358979323846 / 180.0;
    const auto within = [&](double limit) { return std::ranges::all_of(x, [&](double each) { return std::fabs(each) < limit; }); };
    if (x.empty())
        return std::nullopt;
    if (x.size() == 1)
        switch (builtin) {
        case LBF_MATH_ABS:
            return std::fabs(x[0]);
        case LBF_MATH_ACOS:
            return std::acos(x[0]);
        case LBF_MATH_ASIN:
            return std::asin(x[0]);
        case LBF_MATH_ATAN:
            return std::atan(x[0]);
        case LBF_MATH_CEIL:
            return std::ceil(x[0]);
        case LBF_MATH_COSH:
            return std::cosh(x[0]);
        case LBF_MATH_COS:
            return std::cos(x[0]);
        case LBF_MATH_DEG:
            return x[0] / kRadDeg;
        case LBF_MATH_EXP:
            return std::exp(x[0]);
        case LBF_MATH_FLOOR:
            return std::floor(x[0]);
        case LBF_MATH_LOG10:
            return std::log10(x[0]);
        case LBF_MATH_LOG:
            return std::log(x[0]);
        case LBF_MATH_RAD:
            return x[0] * kRadDeg;
        case LBF_MATH_SINH:
            return std::sinh(x[0]);
        case LBF_MATH_SIN:
            return std::sin(x[0]);
        case LBF_MATH_SQRT:
            return std::sqrt(x[0]);
        case LBF_MATH_TANH:
            return std::tanh(x[0]);
        case LBF_MATH_TAN:
            return std::tan(x[0]);
        case LBF_MATH_SIGN:
            return x[0] > 0.0 ? 1.0 : x[0] < 0.0 ? -1.0 : 0.0;
        case LBF_MATH_ROUND:
            return std::round(x[0]);
        default:
            break;
        }
    if (x.size() == 2)
        switch (builtin) {
        case LBF_MATH_ATAN2:
            return std::atan2(x[0], x[1]);
        case LBF_MATH_FMOD:
            return std::fmod(x[0], x[1]);
        case LBF_MATH_LDEXP:
            return within(2147483648.0) ? std::optional{std::ldexp(x[0], static_cast<int>(x[1]))} : std::nullopt;
        case LBF_MATH_LOG:
            return Fission::SameNumber(x[1], 2.0)    ? std::log2(x[0])
                   : Fission::SameNumber(x[1], 10.0) ? std::log10(x[0])
                                                     : std::log(x[0]) / std::log(x[1]);
        case LBF_MATH_POW:
            return std::pow(x[0], x[1]);
        default:
            break;
        }
    if (x.size() == 3 && builtin == LBF_MATH_CLAMP)
        return x[1] <= x[2] ? std::optional{std::clamp(x[0], x[1], x[2])} : std::nullopt;
    if (x.size() == 3 && builtin == LBF_MATH_LERP)
        return Fission::SameNumber(x[2], 1.0) ? x[1] : x[0] + (x[1] - x[0]) * x[2];
    if (builtin == LBF_MATH_MAX)
        return std::ranges::max(x);
    if (builtin == LBF_MATH_MIN)
        return std::ranges::min(x);

    if (!within(9007199254740992.0))
        return std::nullopt;
    const auto bits = [&](size_t index) { return static_cast<uint32_t>(static_cast<int64_t>(x[index])); };
    // an amount past any shift or field where the number is no int
    const auto whole = [&](size_t index) { return std::fabs(x[index]) < 2147483648.0 ? static_cast<int32_t>(x[index]) : std::numeric_limits<int32_t>::max(); };
    const auto all = [&](const auto &merge) {
        uint32_t merged = bits(0);
        for (size_t index = 1; index < x.size(); ++index)
            merged = merge(merged, bits(index));
        return static_cast<double>(merged);
    };
    const auto field = [](int32_t from, int32_t width) { return from >= 0 && width > 0 && width <= 32 && from <= 32 - width; };
    switch (builtin) {
    case LBF_BIT32_BAND:
        return all([](uint32_t a, uint32_t b) { return a & b; });
    case LBF_BIT32_BOR:
        return all([](uint32_t a, uint32_t b) { return a | b; });
    case LBF_BIT32_BXOR:
        return all([](uint32_t a, uint32_t b) { return a ^ b; });
    case LBF_BIT32_BNOT:
        return x.size() == 1 ? std::optional{static_cast<double>(~bits(0))} : std::nullopt;
    case LBF_BIT32_LSHIFT:
        return x.size() == 2 && whole(1) >= 0 && whole(1) < 32 ? std::optional{static_cast<double>(bits(0) << whole(1))} : std::nullopt;
    case LBF_BIT32_RSHIFT:
        return x.size() == 2 && whole(1) >= 0 && whole(1) < 32 ? std::optional{static_cast<double>(bits(0) >> whole(1))} : std::nullopt;
    case LBF_BIT32_ARSHIFT:
        return x.size() == 2 && whole(1) >= 0 && whole(1) < 32
                   ? std::optional{static_cast<double>(static_cast<uint32_t>(static_cast<int32_t>(bits(0)) >> whole(1)))}
                   : std::nullopt;
    case LBF_BIT32_LROTATE:
        return x.size() == 2 && std::fabs(x[1]) < 2147483648.0 ? std::optional{static_cast<double>(std::rotl(bits(0), whole(1) & 31))} : std::nullopt;
    case LBF_BIT32_RROTATE:
        return x.size() == 2 && std::fabs(x[1]) < 2147483648.0 ? std::optional{static_cast<double>(std::rotr(bits(0), whole(1) & 31))} : std::nullopt;
    case LBF_BIT32_EXTRACT: {
        const int32_t width = x.size() == 3 ? whole(2) : 1;
        if (x.size() < 2 || x.size() > 3 || !field(whole(1), width))
            return std::nullopt;
        return static_cast<double>((bits(0) >> whole(1)) & (0xffffffffu >> (32 - width)));
    }
    case LBF_BIT32_REPLACE: {
        const int32_t width = x.size() == 4 ? whole(3) : 1;
        if (x.size() < 3 || x.size() > 4 || !field(whole(2), width))
            return std::nullopt;
        const uint32_t mask = 0xffffffffu >> (32 - width);
        return static_cast<double>((bits(0) & ~(mask << whole(2))) | ((bits(1) & mask) << whole(2)));
    }
    default:
        return std::nullopt;
    }
}

// Runs a callee on the arguments a recovery bound beside the code its call would replace, both symbolically and in step. It holds only when
// every path does the same work on the same values in the same order and leaves the same results; what it cannot follow proves nothing.
class InlinedCallProof {
  public:
    InlinedCallProof(const LiftedFunction &callee, const LiftedFunction &caller, int32_t lo, int32_t hi, RecoveryState &state, const InlineSourceMap &map)
        : m_code{&callee, &caller}, m_facts{&FactsOf(callee, state), &FactsOf(caller, state)}, m_first{0, lo},
          m_last{static_cast<int32_t>(callee.instructions.size()) - 1, hi}, m_state(state), m_map(map) {
        m_terms.resize(1);
        for (auto &entry : m_entry)
            entry = Fresh();
    }

    // a register the region reads as it was on entry, holding a literal loaded ahead of the region
    void EnterWith(int32_t reg, const LiftedOperand &literal) {
        if (const int32_t term = LiteralOf(literal, m_code[kRegion]->lpDeserialized->constants); term != kUnknown)
            m_entry[reg] = term;
    }

    // An upvalue of the region's function nothing stores to, and a register holding it on entry.
    void Fixes(int32_t upvalue) { m_fixed.set(static_cast<size_t>(upvalue)); }
    void EnterWithUpvalue(int32_t reg, int32_t upvalue) {
        if (m_fixed.test(static_cast<size_t>(upvalue)))
            m_entry[reg] = FixedUpvalue(upvalue);
    }

    // The variable the callee's `upvalue` names, held in a register of the region's function or in one of its own upvalues. `shared` when
    // code out of sight may store it.
    void Shares(int32_t upvalue, bool regionUpvalue, int32_t index, bool byReference, bool shared) {
        const auto kind = regionUpvalue ? Place::Kind::Upvalue : Place::Kind::Register;
        const int32_t value = !regionUpvalue ? kUnknown : byReference ? Fresh() : FixedUpvalue(index);
        m_cells.push_back(Cell{{Place{Place::Kind::Upvalue, upvalue, value}, Place{kind, index, value}}, byReference, shared, false});
    }

    // a variable of the caller some closure holds by reference and the callee does not name
    void Keeps(int32_t reg, bool shared) {
        m_cells.push_back(Cell{{Place{Place::Kind::Closed, reg, kUnknown}, Place{Place::Kind::Register, reg, kUnknown}}, true, shared, false});
    }

    // the lowest register closed inside the region that ends a variable older than it; 256 for none
    int32_t EndsVariablesFrom() const { return m_endsFrom; }

    // Whether the call leaves in [base, base + count) what the region does, as far as `needed` has the register.
    bool Holds(std::span<const InlineArgument> arguments, int32_t base, int32_t count, const std::bitset<256> &needed) {
        m_base = base, m_count = count, m_needed = needed;
        m_points.clear();
        m_steps = 0, m_endsFrom = 256;
        std::vector<Pair> pending;
        pending.push_back(Start(arguments));
        for (int32_t walked = 0; !pending.empty(); ++walked) {
            if (walked >= kMaxPairs)
                return false;
            Pair pair = std::move(pending.back());
            pending.pop_back();
            Stop called, inlined;
            bool meets = false;
            const auto look = [&] {
                called = Advance(pair, kCallee), inlined = Advance(pair, kRegion);
                if (called.kind == Stop::Kind::Lost || inlined.kind == Stop::Kind::Lost)
                    return false;
                meets = Meets(pair, called, inlined);
                return true;
            };
            if (!look() || !DropClosed(pair))
                return false;
            if (!meets && (StepsAlone(pair, kCallee, called, inlined) || StepsAlone(pair, kRegion, inlined, called))) {
                pending.push_back(std::move(pair));
                continue;
            }
            if (meets && called.kind == Stop::Kind::End) {
                if (!Ends(pair, *called.at, inlined.at))
                    return false;
                continue;
            }
            const auto arrival = Join(pair);
            if (arrival == Arrival::Broken || (arrival == Arrival::Merged && !look()))
                return false;
            if (arrival == Arrival::Known)
                continue;
            if (!meets) {
                // a test only one side makes: whichever way it goes, the rest must agree
                const int32_t side = Pure(called) ? kCallee : kRegion;
                const auto &test = side == kCallee ? called : inlined;
                if (!Pure(test))
                    return false;
                for (const bool outcome : {true, false}) {
                    Pair arm = pair;
                    Learn(arm, test.a, outcome);
                    Take(arm, side, test, outcome);
                    pending.push_back(std::move(arm));
                }
            } else if (called.kind == Stop::Kind::Test) {
                const bool pure = Pure(called);
                if (!pure) {
                    if (!pair.presets.empty() || !Observe(pair))
                        return false;
                    RunOutside(pair);
                }
                for (const bool outcome : {true, false}) {
                    Pair arm = pair;
                    if (pure)
                        Learn(arm, called.a, outcome);
                    Take(arm, kCallee, called, outcome);
                    Take(arm, kRegion, inlined, outcome);
                    pending.push_back(std::move(arm));
                }
            } else if (called.kind == Stop::Kind::Latch) {
                const auto read = *Operands(pair, kCallee, called);
                const auto sum = FoldTerms(LiftedOperation::ADD, read[2], read[1]);
                const int32_t next = sum ? *sum : Node(Shape::Sum, read[2], read[1]);
                for (const bool runs : {true, false}) {
                    Pair arm = pair;
                    for (const int32_t side : {kCallee, kRegion}) {
                        auto &machine = arm.machines[side];
                        machine.registers[(side == kCallee ? called : inlined).at->operands[0].value.reg + 2] = next;
                        machine.pc = LoopArm(side, machine.pc, runs);
                    }
                    pending.push_back(std::move(arm));
                }
            } else if (!Perform(pair, called, inlined, pending)) {
                return false;
            }
        }
        return true;
    }

  private:
    // the term equal to nothing, itself included
    static constexpr int32_t kUnknown = 0;
    static constexpr int32_t kCallee = 0, kRegion = 1;
    static constexpr int32_t kMaxSteps = 1 << 16, kMaxPairs = 1 << 12;

    enum class Shape : uint8_t { Leaf, Literal, Import, Not, And, Or, Equals, Sum, Result };
    // a value; `a` and `b` are terms, but for a Result's `b`, the slot of the event `a` it came from
    struct Term {
        Shape shape = Shape::Leaf;
        int32_t a = kUnknown, b = kUnknown;
        // the point where paths met that named it, and whether what it means depends on such a point
        int32_t owner = -1;
        bool moves = false;
        // the value a variable of the region's function had until outside code could store this one
        int32_t before = kUnknown;
        // of a literal; monostate is nil
        std::variant<std::monostate, bool, FoldValue, std::string> value{};
    };
    // where a side keeps a captured variable; an upvalue and a closed variable hold their value here
    struct Place {
        enum class Kind : uint8_t { Register, Upvalue, Closed } kind;
        int32_t index, value;
    };
    struct Cell {
        std::array<Place, 2> at;
        // whether it can change once captured, whether code out of sight may store it, and whether the body made it
        bool byReference, shared, opened;
    };
    // a field the region's table template holds and the callee is yet to store
    struct Preset {
        int32_t table, key, value;
        bool operator==(const Preset &) const = default;
    };
    struct Machine {
        std::array<int32_t, 256> registers{};
        int32_t pc = 0;
        // an open list of results: those below `top` sit in registers, `tail` names the rest
        int32_t top = 0, tail = kUnknown;
        // the call the last FASTCALL stands for, and the builtin it names
        int32_t fastCall = -1, builtin = 0;
        // globals read since outside code last ran
        std::vector<int32_t> imports{};
    };
    struct Pair {
        std::array<Machine, 2> machines{};
        std::vector<Cell> cells{};
        std::vector<Preset> presets{};
        // tests this path has seen decided
        std::vector<std::pair<int32_t, bool>> facts{};
        // renewed whenever outside code runs, which can store any global
        int32_t epoch = kUnknown;
    };
    // where a side next does something the other must answer for
    struct Stop {
        enum class Kind : uint8_t { Lost, Work, Test, Latch, End } kind = Kind::Lost;
        const LiftedInstruction *at = nullptr;
        LiftedOperation operation = LiftedOperation::NOP;
        // a test's operands: the truth of `a` alone for a JUMPIF, which runs no code, else two values compared
        int32_t a = kUnknown, b = kUnknown;
        int32_t onTrue = 0, onFalse = 0;
        // the register a test fills instead of jumping
        int32_t target = -1, whenTrue = kUnknown, whenFalse = kUnknown;
    };
    struct Captured {
        enum class Kind : uint8_t { Itself, Value, Variable, Opens } kind;
        int32_t id;
    };
    enum class Arrival : uint8_t { New, Known, Merged, Broken };
    struct Point {
        int32_t id;
        Pair pair;
    };

    std::array<const LiftedFunction *, 2> m_code;
    std::array<const RecoveryState::FlowFacts *, 2> m_facts;
    std::array<int32_t, 2> m_first, m_last;
    RecoveryState &m_state;
    const InlineSourceMap &m_map;
    std::array<int32_t, 256> m_entry{};
    std::vector<Cell> m_cells;
    std::bitset<256> m_fixed;
    int32_t m_base = 0, m_count = 0, m_steps = 0, m_endsFrom = 256;
    bool m_readsLate = false; // whether what was compared last matched only by what the caller's local held before
    std::bitset<256> m_needed;
    std::vector<Term> m_terms;
    std::unordered_map<std::string, int32_t> m_named;
    std::map<std::tuple<Shape, int32_t, int32_t>, int32_t> m_nodes;
    std::unordered_map<uint64_t, Point> m_points;

    // --- terms

    int32_t Fresh(int32_t owner = -1) {
        Term term;
        term.owner = owner;
        term.moves = owner >= 0;
        m_terms.push_back(std::move(term));
        return static_cast<int32_t>(m_terms.size()) - 1;
    }
    int32_t Named(const std::string &key, Term term) {
        const auto [at, fresh] = m_named.emplace(key, static_cast<int32_t>(m_terms.size()));
        if (fresh)
            m_terms.push_back(std::move(term));
        return at->second;
    }
    int32_t Literal(const std::string &key, std::variant<std::monostate, bool, FoldValue, std::string> value) {
        Term term;
        term.shape = Shape::Literal;
        term.value = std::move(value);
        return Named(key, std::move(term));
    }
    int32_t FixedUpvalue(int32_t upvalue) { return Named(std::format("u.{}", upvalue), Term{}); }
    int32_t Nil() { return Literal("nil", std::monostate{}); }
    int32_t Boolean(bool value) { return Literal(value ? "true" : "false", value); }
    int32_t Text(const std::string &value) { return Literal("s" + value, value); }
    int32_t Constant(const FoldValue &value) {
        std::string key = "n";
        if (const auto *number = std::get_if<double>(&value))
            key += std::format("{}", std::bit_cast<uint64_t>(*number));
        else
            for (const float lane : std::get<1>(value))
                key += std::format(".{}", std::bit_cast<uint32_t>(lane));
        return Literal(key, value);
    }
    int32_t LiteralOf(const LiftedOperand &operand, const std::vector<LuauConstant> &constants) {
        switch (operand.type) {
        case LiftedOperandType::ImmediateInteger:
            return Constant(static_cast<double>(operand.value.imm.n));
        case LiftedOperandType::ImmediateBool:
            return Boolean(operand.value.imm.b);
        case LiftedOperandType::ImmediateNil:
            return Nil();
        case LiftedOperandType::ImmediateConstant:
            return ConstantAt(operand.value.imm.k, constants);
        default:
            return kUnknown;
        }
    }
    int32_t ConstantAt(int32_t index, const std::vector<LuauConstant> &constants) {
        return index < 0 || static_cast<size_t>(index) >= constants.size() ? kUnknown : TermOf(constants[index]);
    }
    int32_t TermOf(const LuauConstant &constant) {
        switch (constant.kType) {
        case LUA_TNIL:
            return constant.IsClassShape() ? kUnknown : Nil();
        case LUA_TBOOLEAN:
            return Boolean(std::get<bool>(constant.constantData));
        case LUA_TNUMBER:
            return Constant(std::get<double>(constant.constantData));
        case LUA_TSTRING:
            return Text(std::get<std::string>(constant.constantData));
        case LUA_TVECTOR:
            if (const auto *vector = std::get_if<LuauVectorConstant>(&constant.constantData)) {
                if (const auto *lanes = std::get_if<LuauVectorConstant::Float>(&vector->components))
                    return Constant(*lanes);
                std::string key = "w";
                for (const double lane : std::get<LuauVectorConstant::Double>(vector->components))
                    key += std::format(".{}", std::bit_cast<uint64_t>(lane));
                return Named(key, Term{});
            }
            return kUnknown;
        default:
            return kUnknown;
        }
    }
    int32_t Node(Shape shape, int32_t a, int32_t b = kUnknown) {
        const bool binary = shape != Shape::Not && shape != Shape::Result;
        if (a == kUnknown || (binary && b == kUnknown))
            return kUnknown;
        const auto [at, fresh] = m_nodes.emplace(std::make_tuple(shape, a, b), static_cast<int32_t>(m_terms.size()));
        if (fresh) {
            Term term;
            term.shape = shape, term.a = a, term.b = b;
            term.moves = m_terms[a].moves || (binary && m_terms[b].moves);
            m_terms.push_back(std::move(term));
        }
        return at->second;
    }
    // `string.format`, as a string's own method finds it
    int32_t FormatMethod() { return Named("m.format", Term{}); }
    bool IsLiteral(int32_t term) const { return m_terms[term].shape == Shape::Literal; }
    const FoldValue *FoldOf(int32_t term) const { return IsLiteral(term) ? std::get_if<FoldValue>(&m_terms[term].value) : nullptr; }
    const std::string *TextOf(int32_t term) const { return IsLiteral(term) ? std::get_if<std::string>(&m_terms[term].value) : nullptr; }
    // the term's number, where it is one arithmetic on which is exact to follow
    std::optional<double> NumberOf(int32_t term) const {
        const auto *value = FoldOf(term);
        const auto *number = value ? std::get_if<double>(value) : nullptr;
        return number && Fission::IsFiniteDouble(*number) ? std::optional{*number} : std::nullopt;
    }
    std::optional<int32_t> FoldTerms(LiftedOperation operation, int32_t a, int32_t b) {
        const auto *left = FoldOf(a), *right = FoldOf(b);
        if (!left || !right || !IsFinite(*left) || !IsFinite(*right))
            return std::nullopt;
        const auto folded = FoldBinary(operation, *left, *right);
        return folded && IsFinite(*folded) ? std::optional{Constant(*folded)} : std::nullopt;
    }
    bool LiteralsEqual(int32_t a, int32_t b) const {
        const auto *left = FoldOf(a), *right = FoldOf(b);
        if (!left || !right || left->index() != right->index())
            return a == b;
        const auto equal = [](double x, double y) {
            return !Fission::IsNaNDouble(x) && !Fission::IsNaNDouble(y) && (Fission::SameNumber(x, y) || (!(x < y) && !(y < x)));
        };
        if (const auto *number = std::get_if<double>(left))
            return equal(*number, std::get<double>(*right));
        return std::ranges::equal(std::get<1>(*left), std::get<1>(*right), equal);
    }

    // what this path knows of a value's truth
    std::optional<bool> Truth(const Pair &pair, int32_t term, int32_t depth = 0) const {
        const auto &value = m_terms[term];
        if (value.shape == Shape::Literal) {
            const auto *boolean = std::get_if<bool>(&value.value);
            return boolean ? *boolean : !std::holds_alternative<std::monostate>(value.value);
        }
        for (const auto &[known, truth] : pair.facts)
            if (known == term)
                return truth;
        if (depth > 8 || (value.shape != Shape::Not && value.shape != Shape::And && value.shape != Shape::Or))
            return std::nullopt;
        const auto left = Truth(pair, value.a, depth + 1);
        if (value.shape == Shape::Not)
            return left ? std::optional{!*left} : std::nullopt;
        // the outcome either operand settles alone
        const bool settles = value.shape == Shape::Or;
        const auto right = Truth(pair, value.b, depth + 1);
        if ((left && *left == settles) || (right && *right == settles))
            return settles;
        return left && right ? std::optional{!settles} : std::nullopt;
    }
    void Learn(Pair &pair, int32_t term, bool truth, int32_t depth = 0) const {
        if (depth > 64 || std::ranges::contains(pair.facts, term, &std::pair<int32_t, bool>::first))
            return;
        pair.facts.emplace_back(term, truth);
        const auto &value = m_terms[term];
        if (value.shape == Shape::Not) {
            Learn(pair, value.a, !truth, depth + 1);
        } else if (value.shape == (truth ? Shape::And : Shape::Or)) {
            Learn(pair, value.a, truth, depth + 1);
            Learn(pair, value.b, truth, depth + 1);
        }
    }
    // the value itself where this path has settled which one a choice takes
    int32_t Resolve(const Pair &pair, int32_t term) {
        while (!pair.facts.empty()) {
            const auto shape = m_terms[term].shape;
            if (shape == Shape::And || shape == Shape::Or) {
                const auto left = Truth(pair, m_terms[term].a);
                if (!left)
                    return term;
                term = *left == (shape == Shape::And) ? m_terms[term].b : m_terms[term].a;
                continue;
            }
            if (shape == Shape::Not || shape == Shape::Equals)
                if (const auto truth = Truth(pair, term))
                    return Boolean(*truth);
            return term;
        }
        return term;
    }
    bool Same(const Pair &pair, int32_t a, int32_t b) {
        a = Resolve(pair, a), b = Resolve(pair, b);
        return a != kUnknown && a == b;
    }

    // Whether the region works on what the callee does. A caller's local is read in its register where the callee loaded its upvalue
    // earlier, so with `x.k = f()` the inlined body finds what `f` left in `x`; the lines tell it is the callee's all the same.
    bool Stands(const Pair &pair, int32_t called, int32_t inlined) {
        for (int32_t value = Resolve(pair, inlined); value != kUnknown; value = m_terms[value].before)
            if (value == Resolve(pair, called)) {
                m_readsLate |= value != Resolve(pair, inlined);
                return true;
            }
        return false;
    }
    // whether all the callee does from loading an upvalue to reading it at `reader` is part of what `reader` works on; a statement there
    // has the upvalue in a local of the callee's
    bool ReadsInPlace(const LiftedInstruction &reader) const {
        const auto &instructions = m_code[kCallee]->instructions;
        auto direct = Fission::RegistersRead(reader), wanted = direct;
        bool whole = true;
        for (int32_t pc = reader.instructionIndex - 1; pc >= 0 && direct.any(); --pc) {
            const auto &instruction = instructions[static_cast<size_t>(pc)];
            if (instruction.operation == LiftedOperation::NOP || JumpTarget(instruction))
                continue;
            const auto written = Writes(instruction);
            if (!whole && instruction.operation == LiftedOperation::GETUPVAL && (written & direct).any())
                return false;
            whole &= (written & wanted).any();
            direct &= ~written;
            wanted = (wanted & ~written) | Fission::RegistersRead(instruction);
        }
        return true;
    }

    Pair Start(std::span<const InlineArgument> arguments) {
        Pair pair;
        const auto &constants = m_code[kRegion]->lpDeserialized->constants;
        auto &parameters = pair.machines[kCallee].registers;
        for (size_t parameter = 0; parameter < m_code[kCallee]->lpDeserialized->numparams; ++parameter) {
            if (parameter >= arguments.size()) {
                parameters[parameter] = Nil();
                continue;
            }
            const auto &argument = arguments[parameter];
            parameters[parameter] = argument.value                                         ? TermOf(*argument.value)
                                    : argument.operand.type == LiftedOperandType::Register ? m_entry[argument.operand.value.reg]
                                                                                           : LiteralOf(argument.operand, constants);
        }
        pair.machines[kRegion].registers = m_entry;
        pair.machines[kRegion].pc = m_first[kRegion];
        pair.cells = m_cells;
        for (auto &cell : pair.cells)
            if (const auto &place = cell.at[kRegion]; place.kind == Place::Kind::Register)
                cell.at[kCallee].value = m_entry[place.index];
        pair.epoch = Fresh();
        return pair;
    }

    // --- captured variables

    static int32_t ValueOf(const Pair &pair, const Cell &cell, int32_t side) {
        const auto &place = cell.at[side];
        return place.kind == Place::Kind::Register ? pair.machines[side].registers[place.index] : place.value;
    }
    static void Store(Pair &pair, Cell &cell, int32_t side, int32_t value) {
        auto &place = cell.at[side];
        (place.kind == Place::Kind::Register ? pair.machines[side].registers[place.index] : place.value) = value;
    }
    static std::optional<size_t> CellAt(const Pair &pair, int32_t side, Place::Kind kind, int32_t index) {
        for (size_t at = 0; at < pair.cells.size(); ++at)
            if (const auto &place = pair.cells[at].at[side]; place.kind == kind && place.index == index)
                return at;
        return std::nullopt;
    }
    void RunOutside(Pair &pair) {
        pair.epoch = Fresh();
        for (auto &cell : pair.cells)
            if (cell.shared) {
                const int32_t value = Fresh();
                if (m_map.hasLineInfo && cell.at[kRegion].kind == Place::Kind::Register)
                    m_terms[value].before = Resolve(pair, ValueOf(pair, cell, kRegion));
                Store(pair, cell, kCallee, value);
                Store(pair, cell, kRegion, value);
            }
    }
    // a variable the region leaves open is as good as closed when nothing touches its register before the close
    bool ClosesUntouched(int32_t reg) const {
        const auto &instructions = m_code[kRegion]->instructions;
        const auto &facts = *m_facts[kRegion];
        for (auto pc = static_cast<size_t>(m_last[kRegion]) + 1; pc < instructions.size(); ++pc) {
            const auto &instruction = instructions[pc];
            if (instruction.operation == LiftedOperation::RETURN)
                return true;
            if (JumpTarget(instruction) || facts.changed[pc].test(static_cast<size_t>(reg)) ||
                Fission::RegistersRead(instruction).test(static_cast<size_t>(reg)))
                return false;
            if (facts.closes[pc] <= reg)
                return true;
        }
        return false;
    }
    // Whether outside code running here finds the same variables and globals from either side; `leaving` at the region's end, where the
    // call's results are stored next.
    bool Observe(Pair &pair, bool leaving = false) {
        for (const auto &cell : pair.cells) {
            if (!cell.byReference)
                continue;
            if (const auto &place = cell.at[kRegion]; leaving && place.kind == Place::Kind::Register) {
                if (cell.opened && !ClosesUntouched(place.index))
                    return false;
                if (place.index >= m_base && place.index < m_base + m_count) {
                    if (cell.opened || !m_needed.test(static_cast<size_t>(place.index)))
                        return false;
                    continue;
                }
            }
            if (!Same(pair, ValueOf(pair, cell, kCallee), ValueOf(pair, cell, kRegion)))
                return false;
        }
        if (pair.machines[kCallee].imports != pair.machines[kRegion].imports)
            return false;
        for (auto &machine : pair.machines)
            machine.imports.clear();
        return true;
    }
    // a variable both sides closed is reached only through closures made alike: equal now, equal from here on
    bool DropClosed(Pair &pair) {
        for (size_t at = 0; at < pair.cells.size();) {
            const auto &cell = pair.cells[at];
            if (cell.at[kCallee].kind != Place::Kind::Closed || cell.at[kRegion].kind != Place::Kind::Closed) {
                ++at;
                continue;
            }
            if (!Same(pair, cell.at[kCallee].value, cell.at[kRegion].value))
                return false;
            pair.cells.erase(pair.cells.begin() + static_cast<std::ptrdiff_t>(at));
        }
        return true;
    }

    // --- one side

    void Next(Pair &pair, int32_t side) {
        auto &machine = pair.machines[side];
        if (const int32_t lowest = m_facts[side]->closes[machine.pc]; lowest < 256)
            for (auto &cell : pair.cells)
                if (auto &place = cell.at[side]; cell.byReference && place.kind == Place::Kind::Register && place.index >= lowest) {
                    if (!cell.opened)
                        m_endsFrom = (std::min)(m_endsFrom, lowest);
                    place = Place{Place::Kind::Closed, place.index, machine.registers[place.index]};
                }
        ++machine.pc;
    }
    void Take(Pair &pair, int32_t side, const Stop &stop, bool outcome) const {
        auto &machine = pair.machines[side];
        if (stop.target >= 0)
            machine.registers[stop.target] = outcome ? stop.whenTrue : stop.whenFalse;
        machine.pc = outcome ? stop.onTrue : stop.onFalse;
    }
    static bool Pure(const Stop &stop) { return stop.kind == Stop::Kind::Test && stop.operation == LiftedOperation::JUMPIF; }

    int32_t ValueAt(const Machine &machine, int32_t side, const LiftedInstruction &instruction, size_t index) {
        if (index >= instruction.operands.size())
            return kUnknown;
        const auto operand = SourceOperand(instruction, index);
        return operand.type == LiftedOperandType::Register ? machine.registers[operand.value.reg] : LiteralOf(operand, m_code[side]->lpDeserialized->constants);
    }
    // whether a counted loop with these bounds runs from here, when constants say
    std::optional<bool> Runs(const Machine &machine, int32_t control) const {
        if (control > 253)
            return std::nullopt;
        const auto limit = NumberOf(machine.registers[control]), step = NumberOf(machine.registers[control + 1]);
        const auto index = NumberOf(machine.registers[control + 2]);
        if (!limit || !step || !index)
            return std::nullopt;
        return *step > 0 ? *index <= *limit : *limit <= *index;
    }
    // where the loop instruction at `pc` goes
    int32_t LoopArm(int32_t side, int32_t pc, bool runs) const {
        const auto &instructions = m_code[side]->instructions;
        const auto &loop = instructions[pc];
        const int32_t target = Fission::JumpTargetOf(loop, pc);
        if (loop.operation != LiftedOperation::FORNPREP)
            return runs ? target : pc + 1;
        if (runs)
            return pc + 1;
        const bool latch = target >= 0 && static_cast<size_t>(target) < instructions.size() && instructions[target].operation == LiftedOperation::FORNLOOP &&
                           instructions[target].operands[0].value.reg == loop.operands[0].value.reg;
        return latch ? target + 1 : target;
    }

    // the forms of one operation the compiler picks by its operands
    static LiftedOperation Generic(LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::GETTABLEKS:
        case LiftedOperation::GETTABLEN:
            return LiftedOperation::GETTABLE;
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETTABLEN:
            return LiftedOperation::SETTABLE;
        case LiftedOperation::DUPCLOSURE:
            return LiftedOperation::NEWCLOSURE;
        default:
            return BaseOperation(operation);
        }
    }

    Stop TestAt(const Pair &pair, int32_t side, const LiftedInstruction &instruction) {
        const auto &machine = pair.machines[side];
        const auto &operands = instruction.operands;
        const bool selects = instruction.operation == LiftedOperation::CONDVALUE;
        if (operands.size() < (selects ? 6u : 2u))
            return Stop{};
        const size_t from = selects ? 1 : 0;
        const auto branch = selects ? static_cast<LiftedOperation>(operands[operands.size() - 3].value.imm.n) : instruction.operation;
        const auto value = [&](size_t index) { return ValueAt(machine, side, instruction, index); };
        Stop stop{Stop::Kind::Test, &instruction};
        stop.a = value(from);
        if (branch != LiftedOperation::JUMPIF && branch != LiftedOperation::JUMPIFNOT)
            stop.b = value(from + 2);
        bool jumpsOn = true;
        switch (branch) {
        case LiftedOperation::JUMPIFNOT:
            jumpsOn = false;
            [[fallthrough]];
        case LiftedOperation::JUMPIF:
            stop.operation = LiftedOperation::JUMPIF;
            break;
        case LiftedOperation::JUMPXEQK:
            if (operands.size() <= from + 3)
                return Stop{};
            jumpsOn = !operands[from + 3].value.imm.b;
            stop.operation = LiftedOperation::JUMPIFEQ;
            break;
        case LiftedOperation::JUMPIFNOTEQ:
            jumpsOn = false;
            [[fallthrough]];
        case LiftedOperation::JUMPIFEQ:
            stop.operation = LiftedOperation::JUMPIFEQ;
            break;
        case LiftedOperation::JUMPIFNOTLT:
            jumpsOn = false;
            [[fallthrough]];
        case LiftedOperation::JUMPIFLT:
            stop.operation = LiftedOperation::JUMPIFLT;
            break;
        case LiftedOperation::JUMPIFNOTLE:
            jumpsOn = false;
            [[fallthrough]];
        case LiftedOperation::JUMPIFLE:
            stop.operation = LiftedOperation::JUMPIFLE;
            break;
        default:
            return Stop{};
        }
        if (stop.a == kUnknown || (stop.operation != LiftedOperation::JUMPIF && stop.b == kUnknown))
            return Stop{};
        const int32_t next = machine.pc + 1;
        if (selects) {
            const int32_t jumped = value(operands.size() - 2), fell = value(operands.size() - 1);
            stop.target = operands[0].value.reg;
            stop.whenTrue = jumpsOn ? jumped : fell, stop.whenFalse = jumpsOn ? fell : jumped;
            stop.onTrue = stop.onFalse = next;
        } else {
            const int32_t target = Fission::JumpTargetOf(instruction, machine.pc);
            stop.onTrue = jumpsOn ? target : next, stop.onFalse = jumpsOn ? next : target;
        }
        if (stop.operation == LiftedOperation::JUMPIFEQ) {
            // `==` with a constant runs no code, whichever side the constant is on
            if (IsLiteral(stop.a))
                std::swap(stop.a, stop.b);
            if (IsLiteral(stop.b)) {
                stop.a = IsLiteral(stop.a) ? Boolean(LiteralsEqual(stop.a, stop.b)) : Node(Shape::Equals, stop.a, stop.b);
                stop.operation = LiftedOperation::JUMPIF;
            }
        } else if (stop.operation != LiftedOperation::JUMPIF) {
            if (const auto left = NumberOf(stop.a), right = NumberOf(stop.b); left && right) {
                stop.a = Boolean(stop.operation == LiftedOperation::JUMPIFLT ? *left < *right : *left <= *right);
                stop.operation = LiftedOperation::JUMPIF;
            }
        }
        while (Pure(stop) && m_terms[stop.a].shape == Shape::Not) {
            stop.a = m_terms[stop.a].a;
            std::swap(stop.onTrue, stop.onFalse);
            std::swap(stop.whenTrue, stop.whenFalse);
        }
        return stop;
    }

    // runs what neither raises nor shows outside, up to the next instruction that does; `pc` stays on it
    Stop Advance(Pair &pair, int32_t side) {
        auto &machine = pair.machines[side];
        const auto &function = *m_code[side];
        while (true) {
            if (side == kRegion && machine.pc == m_last[kRegion] + 1)
                return Stop{Stop::Kind::End};
            if (machine.pc < m_first[side] || machine.pc > m_last[side] || ++m_steps > kMaxSteps)
                return Stop{};
            const auto &instruction = function.instructions[machine.pc];
            const auto &operands = instruction.operands;
            const auto operation = Generic(instruction.operation);
            const auto value = [&](size_t index) { return ValueAt(machine, side, instruction, index); };
            const auto write = [&](int32_t term) { machine.registers[operands[0].value.reg] = term; };
            const Stop work{Stop::Kind::Work, &instruction, operation};
            switch (operation) {
            case LiftedOperation::NOP:
            case LiftedOperation::PREPVARARGS:
            case LiftedOperation::FASTPCALL:
                break;
            case LiftedOperation::LOAD:
            case LiftedOperation::MOVE:
                write(value(1));
                break;
            case LiftedOperation::LOADNJUMP:
                write(value(1));
                machine.pc = Fission::JumpTargetOf(instruction, machine.pc);
                continue;
            case LiftedOperation::JUMP:
                machine.pc = Fission::JumpTargetOf(instruction, machine.pc);
                continue;
            case LiftedOperation::GETUPVAL: {
                const auto cell = CellAt(pair, side, Place::Kind::Upvalue, operands[1].value.imm.n);
                const auto fixed = side == kRegion && m_fixed.test(static_cast<size_t>(operands[1].value.imm.n));
                write(cell ? ValueOf(pair, pair.cells[*cell], side) : fixed ? FixedUpvalue(operands[1].value.imm.n) : kUnknown);
                break;
            }
            case LiftedOperation::SETUPVAL: {
                const auto cell = CellAt(pair, side, Place::Kind::Upvalue, operands[1].value.imm.n);
                if (!cell || !pair.cells[*cell].byReference)
                    return Stop{};
                Store(pair, pair.cells[*cell], side, value(0));
                break;
            }
            case LiftedOperation::GETIMPORT: {
                const auto path = OperandKey(instruction, 1, *function.lpDeserialized);
                // what these answer depends on the frames below them
                if (!path || (side == kCallee && (*path == "i.debug" || path->starts_with("i.debug.") || *path == "i.getfenv" || *path == "i.setfenv")))
                    return Stop{};
                Term global;
                global.shape = Shape::Import;
                global.a = pair.epoch;
                global.moves = m_terms[pair.epoch].moves;
                global.value = *path;
                const int32_t term = Named(std::format("{}@{}", *path, pair.epoch), std::move(global));
                write(term);
                machine.imports.push_back(term);
                break;
            }
            case LiftedOperation::GETGLOBAL:
                if (const auto *name = TextOf(value(1)); side == kCallee && (!name || *name == "debug" || *name == "getfenv" || *name == "setfenv"))
                    return Stop{};
                return work;
            case LiftedOperation::NOT: {
                const int32_t operand = value(1);
                const auto truth = Truth(pair, operand);
                write(truth ? Boolean(!*truth) : Node(Shape::Not, operand));
                break;
            }
            case LiftedOperation::AND:
            case LiftedOperation::OR: {
                const int32_t left = value(1), right = value(2);
                const auto truth = Truth(pair, left);
                write(truth ? *truth == (operation == LiftedOperation::AND) ? right : left
                            : Node(operation == LiftedOperation::AND ? Shape::And : Shape::Or, left, right));
                break;
            }
            case LiftedOperation::ADD:
            case LiftedOperation::SUB:
            case LiftedOperation::MUL:
            case LiftedOperation::DIV:
            case LiftedOperation::IDIV:
            case LiftedOperation::MOD:
            case LiftedOperation::POW: {
                const auto folded = FoldTerms(operation, value(1), value(2));
                if (!folded)
                    return work;
                write(*folded);
                break;
            }
            case LiftedOperation::MINUS: {
                const auto *operand = FoldOf(value(1));
                if (!operand || !IsFinite(*operand))
                    return work;
                write(Constant(Negate(*operand)));
                break;
            }
            case LiftedOperation::LENGTH: {
                const auto *text = TextOf(value(1));
                if (!text)
                    return work;
                write(Constant(static_cast<double>(text->size())));
                break;
            }
            case LiftedOperation::CONCAT: {
                std::string joined;
                for (int32_t reg = operands[1].value.reg; reg <= operands[2].value.reg; ++reg) {
                    const auto *text = TextOf(machine.registers[reg]);
                    if (!text)
                        return work;
                    joined += *text;
                }
                write(Text(joined));
                break;
            }
            case LiftedOperation::GETTABLE: {
                const int32_t object = value(1), field = value(2);
                const auto *table = FoldOf(object);
                const auto *key = TextOf(field);
                if (!table || table->index() != 1 || !key || key->size() != 1 || key->front() < 'x' || key->front() > 'z')
                    return work;
                write(Constant(static_cast<double>(std::get<1>(*table)[static_cast<size_t>(key->front() - 'x')])));
                break;
            }
            case LiftedOperation::FASTCALL:
            case LiftedOperation::FASTCALL1:
            case LiftedOperation::FASTCALL2:
            case LiftedOperation::FASTCALL2K:
            case LiftedOperation::FASTCALL3: {
                const size_t skip = operation == LiftedOperation::FASTCALL ? 1 : 2;
                if (operands.size() <= skip)
                    return Stop{};
                machine.fastCall = machine.pc + 1 + operands[skip].value.imm.n;
                machine.builtin = operands[0].value.imm.n;
                break;
            }
            case LiftedOperation::JUMPIF:
            case LiftedOperation::JUMPIFNOT:
            case LiftedOperation::JUMPIFEQ:
            case LiftedOperation::JUMPIFNOTEQ:
            case LiftedOperation::JUMPXEQK:
            case LiftedOperation::JUMPIFLT:
            case LiftedOperation::JUMPIFNOTLT:
            case LiftedOperation::JUMPIFLE:
            case LiftedOperation::JUMPIFNOTLE:
            case LiftedOperation::CONDVALUE: {
                const Stop stop = TestAt(pair, side, instruction);
                const auto truth = Pure(stop) ? Truth(pair, stop.a) : std::nullopt;
                if (!truth)
                    return stop;
                Take(pair, side, stop, *truth);
                continue;
            }
            case LiftedOperation::FORNPREP: {
                const auto runs = Runs(machine, operands[0].value.reg);
                if (!runs)
                    return work;
                machine.pc = LoopArm(side, machine.pc, *runs);
                continue;
            }
            case LiftedOperation::FORNLOOP:
                return Stop{Stop::Kind::Latch, &instruction, operation};
            case LiftedOperation::RETURN:
                return operands.size() > 1 ? Stop{Stop::Kind::End, &instruction} : Stop{};
            case LiftedOperation::NAMECALL: {
                const int32_t object = value(1);
                const auto *name = TextOf(value(2));
                if (!TextOf(object) || !name || *name != "format" || operands[0].value.reg > 254)
                    return work;
                write(FormatMethod());
                machine.registers[operands[0].value.reg + 1] = object;
                break;
            }
            case LiftedOperation::SETGLOBAL:
            case LiftedOperation::SETTABLE:
            case LiftedOperation::SETLIST:
            case LiftedOperation::CALL:
            case LiftedOperation::NEWTABLE:
            case LiftedOperation::DUPTABLE:
            case LiftedOperation::NEWCLOSURE:
            case LiftedOperation::FORGPREP:
            case LiftedOperation::FORGPREP_INEXT:
            case LiftedOperation::FORGPREP_NEXT:
            case LiftedOperation::FORGLOOP:
                return work;
            default:
                return Stop{};
            }
            Next(pair, side);
        }
    }

    // what the compiler left in place of a call rebuilt here, where the constants it is given fold the function's whole body
    std::optional<int32_t> FoldRebuilt(const Machine &machine, int32_t side, int32_t base, int32_t count) {
        const auto &function = *m_code[side];
        const auto at = static_cast<size_t>(machine.pc);
        if (at >= function.recoveredCallAt.size() || function.recoveredCallAt[at] < 0)
            return std::nullopt;
        const auto called = m_map.lifted.find(m_map.sources[function.recoveredCalls[function.recoveredCallAt[at]]].function);
        std::vector<std::optional<FoldValue>> arguments;
        for (int32_t slot = 0; slot < count; ++slot) {
            const auto *argument = FoldOf(machine.registers[base + 1 + slot]);
            if (!argument)
                return std::nullopt;
            arguments.emplace_back(*argument);
        }
        const auto made = called == m_map.lifted.end() || called->first->numparams != count ? std::nullopt : FoldCall(*called->second, m_map, arguments, 1);
        return made && IsFinite(made->front()) ? std::optional{Constant(made->front())} : std::nullopt;
    }

    // what the compiler left in place of a builtin called on constants
    std::optional<int32_t> FoldBuiltin(int32_t builtin, std::span<const int32_t> arguments) {
        std::vector<double> numbers;
        for (const int32_t argument : arguments) {
            if (!IsLiteral(argument))
                return std::nullopt;
            if (const auto number = NumberOf(argument))
                numbers.push_back(*number);
        }
        if ((builtin == LBF_TYPE || builtin == LBF_TYPEOF) && arguments.size() == 1) {
            const auto &value = m_terms[arguments[0]].value;
            if (const auto *constant = std::get_if<FoldValue>(&value))
                return constant->index() == 0 ? std::optional{Text("number")}
                       : builtin == LBF_TYPE  ? std::optional{Text("vector")}
                                              : std::nullopt;
            return Text(std::holds_alternative<std::monostate>(value) ? "nil" : std::holds_alternative<bool>(value) ? "boolean" : "string");
        }
        const auto whole = [&](size_t index) {
            return index < numbers.size() && std::fabs(numbers[index]) < 2147483648.0 ? std::optional{static_cast<int32_t>(numbers[index])} : std::nullopt;
        };
        if (const auto *text = arguments.empty() ? nullptr : TextOf(arguments[0]); text && numbers.size() + 1 == arguments.size()) {
            const auto size = static_cast<int32_t>((std::min)(text->size(), static_cast<size_t>(std::numeric_limits<int32_t>::max())));
            if (builtin == LBF_STRING_LEN && numbers.empty())
                return Constant(static_cast<double>(size));
            if (builtin == LBF_STRING_BYTE && numbers.size() <= 1) {
                const auto at = numbers.empty() ? std::optional{1} : whole(0);
                if (!at || *at < 1 || *at > size)
                    return std::nullopt;
                return Constant(static_cast<double>(static_cast<unsigned char>((*text)[static_cast<size_t>(*at) - 1])));
            }
            if (builtin == LBF_STRING_SUB && (numbers.size() == 1 || numbers.size() == 2)) {
                const auto first = whole(0), last = numbers.size() == 2 ? whole(1) : std::optional{size};
                if (!first || !last)
                    return std::nullopt;
                const int32_t from = (std::max)(*first < 0 ? *first + size + 1 : *first, 1), to = (std::min)(*last < 0 ? *last + size + 1 : *last, size);
                return Text(from <= to ? text->substr(static_cast<size_t>(from) - 1, static_cast<size_t>(to - from) + 1) : std::string{});
            }
            return std::nullopt;
        }
        if (numbers.size() != arguments.size())
            return std::nullopt;
        if (builtin == LBF_STRING_CHAR && numbers.size() < 128) {
            std::string text;
            for (size_t index = 0; index < numbers.size(); ++index) {
                const auto code = whole(index);
                if (!code || *code < 0 || *code > 255)
                    return std::nullopt;
                text.push_back(static_cast<char>(*code));
            }
            return Text(text);
        }
        if (builtin == LBF_VECTOR && numbers.size() >= 2 && numbers.size() <= 4) {
            std::array<float, 4> lanes{};
            std::ranges::transform(numbers, lanes.begin(), [](double number) { return static_cast<float>(number); });
            return Constant(lanes);
        }
        if (builtin == LBF_BIT32_BTEST) {
            const auto shared = FoldNumbers(LBF_BIT32_BAND, numbers);
            return shared ? std::optional{Boolean(*shared > 0)} : std::nullopt;
        }
        const auto folded = FoldNumbers(builtin, numbers);
        return folded && Fission::IsFiniteDouble(*folded) ? std::optional{Constant(*folded)} : std::nullopt;
    }

    // Work one side does and the other needs not: what constants decide, and a store into a field a template already holds.
    bool StepsAlone(Pair &pair, int32_t side, const Stop &stop, const Stop &other) {
        auto &machine = pair.machines[side];
        if (stop.kind != Stop::Kind::Work && stop.kind != Stop::Kind::Latch)
            return false;
        const auto &operands = stop.at->operands;
        const int32_t base = operands[0].value.reg;
        if (stop.kind == Stop::Kind::Latch) {
            if (!Runs(machine, base))
                return false;
            const auto next = FoldTerms(LiftedOperation::ADD, machine.registers[base + 2], machine.registers[base + 1]);
            if (!next)
                return false;
            machine.registers[base + 2] = *next;
            machine.pc = LoopArm(side, machine.pc, Runs(machine, base).value_or(false));
            return true;
        }
        if (stop.operation == LiftedOperation::CALL) {
            const int32_t count = operands[1].value.imm.n - 1, results = operands[2].value.imm.n - 1;
            const bool formats = machine.registers[base] == FormatMethod();
            if (const auto folded = results == 1 && count >= 0 && base + count < 256 ? FoldRebuilt(machine, side, base, count) : std::nullopt) {
                std::fill(machine.registers.begin() + base, machine.registers.end(), kUnknown);
                machine.registers[base] = *folded;
                machine.tail = kUnknown;
                Next(pair, side);
                return true;
            }
            if ((machine.fastCall != machine.pc && !formats) || count < 0 || results < 0 || base + count > 255 || base + results > 256)
                return false;
            const auto folded =
                formats ? Formatted(pair, side, stop)
                        : FoldBuiltin(machine.builtin, std::span(machine.registers).subspan(static_cast<size_t>(base) + 1, static_cast<size_t>(count)));
            if (!folded)
                return false;
            const auto named = std::find(machine.imports.rbegin(), machine.imports.rend(), machine.registers[base]);
            if (named != machine.imports.rend())
                machine.imports.erase(std::next(named).base());
            else if (m_terms[machine.registers[base]].shape == Shape::Import)
                return false;
            std::fill(machine.registers.begin() + base, machine.registers.end(), kUnknown);
            for (int32_t slot = 0; slot < results; ++slot)
                machine.registers[base + slot] = slot == 0 ? *folded : Nil();
            machine.tail = kUnknown;
            Next(pair, side);
            return true;
        }
        if (side != kCallee)
            return false;
        if (stop.operation == LiftedOperation::SETTABLE) {
            const auto stored = std::ranges::find_if(pair.presets, [&](const Preset &preset) {
                return Same(pair, ValueAt(machine, side, *stop.at, 1), preset.table) && Same(pair, ValueAt(machine, side, *stop.at, 2), preset.key) &&
                       Same(pair, ValueAt(machine, side, *stop.at, 0), preset.value);
            });
            if (stored == pair.presets.end())
                return false;
            pair.presets.erase(stored);
            Next(pair, side);
            return true;
        }
        // the compiler drops a closure nothing takes; matching nothing of the region's, it can reach no work they share
        if (stop.operation == LiftedOperation::NEWCLOSURE && !Pure(other)) {
            machine.registers[base] = Fresh();
            Next(pair, side);
            SkipCaptures(machine, side);
            return true;
        }
        return false;
    }
    // the text a format call makes when nothing in it is left to the run
    std::optional<int32_t> Formatted(const Pair &pair, int32_t side, const Stop &stop) {
        const auto read = Operands(pair, side, stop);
        const auto *text = read && read->size() == 3 ? TextOf((*read)[1]) : nullptr;
        const auto symbols = text ? FormatSymbols(*text) : std::nullopt;
        if (!symbols || std::ranges::contains(*symbols, kFormatted))
            return std::nullopt;
        std::string made;
        std::ranges::transform(*symbols, std::back_inserter(made), [](int32_t symbol) { return static_cast<char>(symbol); });
        return Text(made);
    }
    // Writes the strings a format call is given into its text, where the compiler puts the ones it knows.
    void WriteIn(std::vector<int32_t> &read) {
        const auto *text = read.size() > 2 && read[0] == FormatMethod() ? TextOf(read[1]) : nullptr;
        const auto symbols = text ? FormatSymbols(*text) : std::nullopt;
        if (!symbols || static_cast<size_t>(std::ranges::count(*symbols, kFormatted)) > read.size() - 3)
            return;
        std::string joined;
        std::vector<int32_t> kept{read[0], kUnknown};
        size_t next = 2;
        const auto spell = [&](char symbol) { joined.append(symbol == '%' ? 2 : 1, symbol); };
        for (const int32_t symbol : *symbols) {
            if (symbol != kFormatted) {
                spell(static_cast<char>(symbol));
            } else if (const int32_t argument = read[next++]; const auto *given = TextOf(argument)) {
                std::ranges::for_each(*given, spell);
            } else {
                joined += "%*";
                kept.push_back(argument);
            }
        }
        kept.insert(kept.end(), read.begin() + static_cast<std::ptrdiff_t>(next), read.end());
        kept[1] = Text(joined);
        read = std::move(kept);
    }
    void SkipCaptures(Machine &machine, int32_t side) const {
        const auto &instructions = m_code[side]->instructions;
        while (static_cast<size_t>(machine.pc) < instructions.size() && instructions[machine.pc].operation == LiftedOperation::CAPTURE)
            ++machine.pc;
    }

    // --- both sides

    // every value the instruction works on, in one order; none when one is unknown
    std::optional<std::vector<int32_t>> Operands(const Pair &pair, int32_t side, const Stop &stop) {
        const auto &machine = pair.machines[side];
        const auto &operands = stop.at->operands;
        const int32_t base = operands[0].value.reg;
        std::vector<int32_t> read;
        const auto take = [&](int32_t term) { read.push_back(Resolve(pair, term)); };
        const auto value = [&](size_t index) { take(ValueAt(machine, side, *stop.at, index)); };
        // `count` registers, or those up to the top and the open list from there
        const auto range = [&](int32_t first, int32_t count) {
            const int32_t end = count < 0 ? machine.top : first + count;
            if (end < first || end > 256) {
                take(kUnknown);
                return;
            }
            for (int32_t reg = first; reg < end; ++reg)
                take(machine.registers[reg]);
            take(count < 0 ? machine.tail : Nil());
        };
        switch (stop.operation) {
        case LiftedOperation::ADD:
        case LiftedOperation::MUL:
            value(1), value(2);
            // where types make both numbers the compiler puts a constant second
            if (m_map.hasLineInfo && !std::ranges::contains(read, kUnknown) && IsLiteral(read[0]) && !IsLiteral(read[1]))
                std::swap(read[0], read[1]);
            break;
        case LiftedOperation::SUB:
        case LiftedOperation::DIV:
        case LiftedOperation::IDIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::GETTABLE:
        case LiftedOperation::NAMECALL:
            value(1), value(2);
            break;
        case LiftedOperation::MINUS:
        case LiftedOperation::LENGTH:
        case LiftedOperation::GETGLOBAL:
            value(1);
            break;
        case LiftedOperation::SETTABLE:
            value(1), value(2), value(0);
            break;
        case LiftedOperation::SETGLOBAL:
            value(1), value(0);
            break;
        case LiftedOperation::CONCAT:
            for (int32_t reg = operands[1].value.reg; reg <= operands[2].value.reg; ++reg)
                take(machine.registers[reg]);
            // strings joined last are one string wherever the compiler joined them
            while (read.size() > 1 && TextOf(read[read.size() - 2]) && TextOf(read.back())) {
                const auto joined = *TextOf(read[read.size() - 2]) + *TextOf(read.back());
                read.pop_back();
                read.back() = Text(joined);
            }
            break;
        case LiftedOperation::CALL:
            take(machine.registers[base]);
            range(base + 1, operands[1].value.imm.n - 1);
            WriteIn(read);
            break;
        case LiftedOperation::SETLIST:
            take(machine.registers[base]);
            value(3);
            range(operands[1].value.reg, operands[2].value.imm.n - 1);
            break;
        case LiftedOperation::NEWTABLE:
            take(Constant(static_cast<double>(operands[1].value.imm.n)));
            take(Constant(static_cast<double>(operands[2].value.imm.n)));
            break;
        case LiftedOperation::FORGLOOP:
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
            if (base > 253)
                return std::nullopt;
            for (int32_t reg = base; reg < base + 3; ++reg)
                take(machine.registers[reg]);
            if (stop.operation == LiftedOperation::FORGLOOP)
                value(2);
            break;
        default:
            return std::nullopt;
        }
        if (std::ranges::contains(read, kUnknown))
            return std::nullopt;
        return read;
    }

    bool Meets(const Pair &pair, const Stop &called, const Stop &inlined) {
        m_readsLate = false;
        return WorksAlike(pair, called, inlined) && (!m_readsLate || !called.at || ReadsInPlace(*called.at));
    }
    bool WorksAlike(const Pair &pair, const Stop &called, const Stop &inlined) {
        if (called.kind != inlined.kind || called.operation != inlined.operation)
            return false;
        if (called.kind == Stop::Kind::End)
            return true;
        if (called.kind == Stop::Kind::Test)
            return Stands(pair, called.a, inlined.a) && (Pure(called) || Stands(pair, called.b, inlined.b));
        if (called.operation == LiftedOperation::NEWCLOSURE)
            return Opened(pair, called, inlined).has_value();
        if (called.operation == LiftedOperation::DUPTABLE)
            return Presets(called, inlined).has_value();
        const auto stands = [&](int32_t left, int32_t right) { return Stands(pair, left, right); };
        const auto read = Operands(pair, kCallee, called), found = Operands(pair, kRegion, inlined);
        if (read && found && std::ranges::equal(*read, *found, stands))
            return true;
        if (const auto parameters = called.operation == LiftedOperation::CALL ? RebuiltParameters(inlined) : std::nullopt) {
            const auto given = PassedTo(pair, kCallee, called, *parameters), taken = PassedTo(pair, kRegion, inlined, *parameters);
            return given && taken && std::ranges::equal(*given, *taken, stands);
        }
        return false;
    }

    // The results a call rebuilt on both sides has whatever its function does besides: the compiler put those in place of reading them.
    std::vector<int32_t> ReturnedLiterals(const Pair &pair, const Stop &called, const Stop &inlined) {
        const auto rebuilt = [&](int32_t side, const Stop &stop) {
            const auto &function = *m_code[side];
            const auto at = static_cast<size_t>(stop.at->instructionIndex);
            const int32_t call = at < function.recoveredCallAt.size() ? function.recoveredCallAt[at] : -1;
            return call >= 0 ? function.recoveredCalls[call] : -1;
        };
        const int32_t source = rebuilt(kCallee, called);
        const auto lifted = source < 0 || source != rebuilt(kRegion, inlined) ? m_map.lifted.end() : m_map.lifted.find(m_map.sources[source].function);
        if (lifted == m_map.lifted.end() || lifted->second->lpDeserialized->isvararg)
            return {};
        const auto &function = *lifted->second->lpDeserialized;
        const auto given = PassedTo(pair, kCallee, called, function.numparams);
        if (!given)
            return {};
        std::array<int32_t, 256> registers{};
        std::copy(given->begin() + 1, given->end(), registers.begin());
        for (const auto &instruction : lifted->second->instructions) {
            const auto &operands = instruction.operands;
            const auto operation = Generic(instruction.operation);
            const auto value = [&](size_t index) {
                return operands[index].type == LiftedOperandType::Register ? registers[operands[index].value.reg]
                                                                           : LiteralOf(operands[index], function.constants);
            };
            if (operation == LiftedOperation::RETURN) {
                const int32_t count = operands[1].value.imm.n - 1;
                return count < 0 ? std::vector<int32_t>{}
                                 : std::vector<int32_t>(registers.begin() + operands[0].value.reg, registers.begin() + operands[0].value.reg + count);
            }
            if (JumpTarget(instruction) && !IsFastCall(operation))
                return {};
            int32_t made = kUnknown;
            if (operation == LiftedOperation::LOAD || operation == LiftedOperation::MOVE)
                made = value(1);
            else if ((operation == LiftedOperation::OR || operation == LiftedOperation::AND) && IsLiteral(value(1)))
                made = value(*Truth(pair, value(1)) == (operation == LiftedOperation::AND) ? 2 : 1);
            else if (Folds(operation) && operands.size() == 3)
                made = FoldTerms(operation, value(1), value(2)).value_or(kUnknown);
            const auto written = Writes(instruction);
            for (size_t reg = 0; reg < registers.size(); ++reg)
                if (written.test(reg))
                    registers[reg] = kUnknown;
            if (made != kUnknown)
                registers[operands[0].value.reg] = made;
        }
        return {};
    }

    // how many parameters the function of a call rebuilt in the region has, unless it takes any number
    std::optional<int32_t> RebuiltParameters(const Stop &inlined) const {
        const auto &function = *m_code[kRegion];
        const auto at = static_cast<size_t>(inlined.at->instructionIndex);
        const int32_t call = at < function.recoveredCallAt.size() ? function.recoveredCallAt[at] : -1;
        const auto *callee = call >= 0 ? m_map.sources[function.recoveredCalls[call]].function : nullptr;
        return callee && !callee->isvararg ? std::optional<int32_t>{callee->numparams} : std::nullopt;
    }

    // the function a call names, and the value each of its `parameters` gets
    std::optional<std::vector<int32_t>> PassedTo(const Pair &pair, int32_t side, const Stop &stop, int32_t parameters) {
        const auto &machine = pair.machines[side];
        const int32_t base = stop.at->operands[0].value.reg, count = stop.at->operands[1].value.imm.n - 1;
        if (count < 0 && (machine.top <= base || machine.tail == kUnknown))
            return std::nullopt;
        std::vector<int32_t> read{Resolve(pair, machine.registers[base])};
        for (int32_t slot = 0; slot < parameters; ++slot) {
            const int32_t reg = base + 1 + slot;
            const bool listed = count < 0 ? reg < machine.top : slot < count;
            read.push_back(Resolve(pair, listed ? machine.registers[reg] : count < 0 ? Node(Shape::Result, machine.tail, reg - machine.top) : Nil()));
        }
        return std::ranges::contains(read, kUnknown) ? std::nullopt : std::optional{std::move(read)};
    }

    std::optional<Captured> CapturedBy(const Pair &pair, int32_t side, const Stop &stop, int32_t upvalue) const {
        const auto &machine = pair.machines[side];
        const auto &instructions = m_code[side]->instructions;
        const auto at = static_cast<size_t>(machine.pc) + 1 + static_cast<size_t>(upvalue);
        if (at >= instructions.size() || instructions[at].operation != LiftedOperation::CAPTURE || instructions[at].operands.size() < 2)
            return std::nullopt;
        const int32_t mode = instructions[at].operands[0].value.imm.n, index = instructions[at].operands[1].value.reg;
        const auto cell = mode == LCT_VAL ? std::nullopt : CellAt(pair, side, mode == LCT_REF ? Place::Kind::Register : Place::Kind::Upvalue, index);
        if (cell)
            return pair.cells[*cell].byReference ? Captured{Captured::Kind::Variable, static_cast<int32_t>(*cell)}
                                                 : Captured{Captured::Kind::Value, ValueOf(pair, pair.cells[*cell], side)};
        if (mode == LCT_UPVAL)
            return std::nullopt;
        if (mode == LCT_REF)
            return Captured{Captured::Kind::Opens, index};
        return index == stop.at->operands[0].value.reg ? Captured{Captured::Kind::Itself, 0} : Captured{Captured::Kind::Value, machine.registers[index]};
    }

    // The registers, callee's and region's, two closures made alike turn into variables they share; none when the closures differ.
    std::optional<std::vector<std::pair<int32_t, int32_t>>> Opened(const Pair &pair, const Stop &called, const Stop &inlined) {
        const auto *proto = ClosureProto(*called.at, *m_code[kCallee], m_state, m_map);
        const auto compiled = proto ? m_map.upvalues.find(proto) : m_map.upvalues.end();
        if (compiled == m_map.upvalues.end() || ClosureProto(*inlined.at, *m_code[kRegion], m_state, m_map) != proto)
            return std::nullopt;
        std::vector<std::pair<int32_t, int32_t>> opened;
        for (int32_t upvalue = 0; upvalue < compiled->second; ++upvalue) {
            const auto left = CapturedBy(pair, kCallee, called, upvalue), right = CapturedBy(pair, kRegion, inlined, upvalue);
            if (!left || !right || left->kind != right->kind)
                return std::nullopt;
            switch (left->kind) {
            case Captured::Kind::Itself:
                break;
            case Captured::Kind::Value:
                if (!Same(pair, left->id, right->id))
                    return std::nullopt;
                break;
            case Captured::Kind::Variable:
                if (left->id != right->id)
                    return std::nullopt;
                break;
            case Captured::Kind::Opens: {
                const bool itself = left->id == called.at->operands[0].value.reg;
                if (itself != (right->id == inlined.at->operands[0].value.reg) ||
                    (!itself && !Same(pair, pair.machines[kCallee].registers[left->id], pair.machines[kRegion].registers[right->id])))
                    return std::nullopt;
                opened.emplace_back(left->id, right->id);
                break;
            }
            }
        }
        return opened;
    }

    // The fields, key and value, only the region's table template holds; none when the templates differ otherwise.
    std::optional<std::vector<std::pair<int32_t, int32_t>>> Presets(const Stop &called, const Stop &inlined) {
        const auto templateOf = [&](int32_t side, const LiftedInstruction &instruction) -> const LuauTable * {
            const auto &constants = m_code[side]->lpDeserialized->constants;
            const int32_t k = instruction.operands[1].value.imm.k;
            return k >= 0 && static_cast<size_t>(k) < constants.size() ? std::get_if<LuauTable>(&constants[k].constantData) : nullptr;
        };
        const auto keyOf = [&](int32_t side, const LuauTable &table, size_t field) {
            if (field < table.nonStringKeyConstants.size() && table.nonStringKeyConstants[field] >= 0)
                return ConstantAt(table.nonStringKeyConstants[field], m_code[side]->lpDeserialized->constants);
            return Text(table.keys[field]);
        };
        const auto valueOf = [&](int32_t side, const LuauTable &table, size_t field) -> std::optional<int32_t> {
            if (field >= table.valueConstantIndices.size() || table.valueConstantIndices[field] < 0)
                return std::nullopt;
            return ConstantAt(table.valueConstantIndices[field], m_code[side]->lpDeserialized->constants);
        };
        const auto *mine = templateOf(kCallee, *called.at), *theirs = templateOf(kRegion, *inlined.at);
        if (!mine || !theirs || mine->keys.size() != theirs->keys.size())
            return std::nullopt;
        std::vector<std::pair<int32_t, int32_t>> presets;
        for (size_t field = 0; field < mine->keys.size(); ++field) {
            const int32_t key = keyOf(kCallee, *mine, field);
            const auto held = valueOf(kCallee, *mine, field), given = valueOf(kRegion, *theirs, field);
            if (key == kUnknown || key != keyOf(kRegion, *theirs, field) || held.value_or(-1) == kUnknown || given.value_or(-1) == kUnknown)
                return std::nullopt;
            if (held == given)
                continue;
            if (held)
                return std::nullopt;
            presets.emplace_back(key, *given);
        }
        return presets;
    }

    // whether the work leaves alone every table still missing fields on the callee's side, but to store its other fields
    bool SparesPresets(const Pair &pair, const std::vector<int32_t> &read, LiftedOperation operation) const {
        return std::ranges::all_of(pair.presets, [&](const Preset &preset) {
            if (operation == LiftedOperation::SETTABLE && read[0] == preset.table && read[2] != preset.table && IsLiteral(read[1]) && read[1] != preset.key)
                return true;
            return !std::ranges::contains(read, preset.table) &&
                   (!Fission::RunsUserCode(operation) ||
                    std::ranges::none_of(pair.cells, [&](const Cell &cell) { return ValueOf(pair, cell, kCallee) == preset.table; }));
        });
    }

    // Both sides do the same work: what it gives is one new value, and the outside code it runs may change what that code can reach.
    bool Perform(Pair &pair, const Stop &called, const Stop &inlined, std::vector<Pair> &pending) {
        const auto operation = called.operation;
        std::vector<int32_t> read;
        std::vector<std::pair<int32_t, int32_t>> opened, given;
        if (operation == LiftedOperation::NEWCLOSURE) {
            opened = *Opened(pair, called, inlined);
            const auto *proto = ClosureProto(*called.at, *m_code[kCallee], m_state, m_map);
            for (int32_t upvalue = 0; upvalue < m_map.upvalues.at(proto); ++upvalue)
                if (const auto taken = CapturedBy(pair, kCallee, called, upvalue); taken && taken->kind != Captured::Kind::Itself)
                    read.push_back(taken->kind == Captured::Kind::Value      ? taken->id
                                   : taken->kind == Captured::Kind::Variable ? ValueOf(pair, pair.cells[taken->id], kCallee)
                                                                             : pair.machines[kCallee].registers[taken->id]);
        } else if (operation == LiftedOperation::DUPTABLE) {
            given = *Presets(called, inlined);
        } else {
            read = *Operands(pair, kCallee, called);
        }
        if (!SparesPresets(pair, read, operation) || (Fission::MayRaise(operation) && !Observe(pair)))
            return false;
        const auto returned = operation == LiftedOperation::CALL ? ReturnedLiterals(pair, called, inlined) : std::vector<int32_t>{};
        if (Fission::RunsUserCode(operation))
            RunOutside(pair);
        const int32_t made = Fresh();
        std::array<int32_t, 3> control{};
        if (operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT ||
            operation == LiftedOperation::FORGPREP_NEXT)
            for (size_t index = 0; index < control.size(); ++index)
                control[index] = operation == LiftedOperation::FORNPREP && NumberOf(read[index]) ? read[index] : Fresh();
        for (const int32_t side : {kCallee, kRegion}) {
            const auto &operands = (side == kCallee ? called : inlined).at->operands;
            auto &machine = pair.machines[side];
            auto &registers = machine.registers;
            const int32_t base = operands[0].value.reg;
            switch (operation) {
            case LiftedOperation::SETTABLE:
            case LiftedOperation::SETGLOBAL:
            case LiftedOperation::SETLIST:
                break;
            case LiftedOperation::NAMECALL:
                if (base > 254)
                    return false;
                registers[base] = made;
                registers[base + 1] = read[0];
                break;
            case LiftedOperation::CALL: {
                const int32_t results = operands[2].value.imm.n - 1;
                std::fill(registers.begin() + base, registers.end(), kUnknown);
                for (int32_t slot = 0; slot < results && base + slot < 256; ++slot) {
                    const int32_t known = static_cast<size_t>(slot) < returned.size() ? returned[slot] : kUnknown;
                    registers[base + slot] = IsLiteral(known) ? known : Node(Shape::Result, made, slot);
                }
                machine.top = base, machine.tail = results < 0 ? made : kUnknown;
                break;
            }
            case LiftedOperation::FORNPREP:
            case LiftedOperation::FORGPREP:
            case LiftedOperation::FORGPREP_INEXT:
            case LiftedOperation::FORGPREP_NEXT:
                std::ranges::copy(control, registers.begin() + base);
                break;
            case LiftedOperation::FORGLOOP: {
                const int32_t variables = operands[2].value.imm.n & 255;
                std::fill(registers.begin() + base + 2, registers.end(), kUnknown);
                registers[base + 2] = Node(Shape::Result, made, -1);
                for (int32_t slot = 0; slot < variables && base + 3 + slot < 256; ++slot)
                    registers[base + 3 + slot] = Node(Shape::Result, made, slot);
                break;
            }
            default:
                registers[base] = made;
                break;
            }
        }
        for (const auto &[key, value] : given)
            pair.presets.push_back(Preset{made, key, value});
        for (const auto &[mine, theirs] : opened)
            if (!CellAt(pair, kCallee, Place::Kind::Register, mine))
                pair.cells.push_back(Cell{{Place{Place::Kind::Register, mine, kUnknown}, Place{Place::Kind::Register, theirs, kUnknown}}, true, true, true});

        const bool loops = operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGLOOP;
        const bool prepares = operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT ||
                              operation == LiftedOperation::FORGPREP_NEXT;
        if (!loops) {
            for (const int32_t side : {kCallee, kRegion}) {
                auto &machine = pair.machines[side];
                if (prepares) {
                    machine.pc = Fission::JumpTargetOf(m_code[side]->instructions[machine.pc], machine.pc);
                    continue;
                }
                Next(pair, side);
                if (operation == LiftedOperation::NEWCLOSURE)
                    SkipCaptures(machine, side);
            }
            pending.push_back(std::move(pair));
            return true;
        }
        for (const bool runs : {true, false}) {
            Pair arm = pair;
            for (const int32_t side : {kCallee, kRegion})
                arm.machines[side].pc = LoopArm(side, arm.machines[side].pc, runs);
            pending.push_back(std::move(arm));
        }
        return true;
    }

    // The callee returns by `returns`, the region runs off its end or leaves by the caller's own `exit`.
    bool Ends(Pair &pair, const LiftedInstruction &returns, const LiftedInstruction *exit) {
        if (!pair.presets.empty() || !Observe(pair, true))
            return false;
        const auto &called = pair.machines[kCallee], &region = pair.machines[kRegion];
        const int32_t first = returns.operands[0].value.reg, returned = returns.operands[1].value.imm.n - 1;
        const auto resultAt = [&](int32_t slot) -> int32_t {
            if (returned >= 0 && slot >= returned)
                return Nil();
            const int32_t reg = first + slot;
            if (returned < 0 && reg >= called.top)
                return called.top < first ? kUnknown : Node(Shape::Result, called.tail, reg - called.top);
            return reg < 256 ? called.registers[reg] : kUnknown;
        };
        for (int32_t slot = 0; slot < m_count && m_base + slot < 256; ++slot)
            if (m_needed.test(static_cast<size_t>(m_base + slot)) && !Same(pair, resultAt(slot), region.registers[m_base + slot]))
                return false;
        if (!exit)
            return true;
        const int32_t leaves = exit->operands[0].value.reg, count = exit->operands[1].value.imm.n - 1;
        if (count < 0)
            return false;
        for (int32_t reg = leaves; reg < leaves + count && reg < 256; ++reg) {
            if (reg >= m_base && reg < m_base + m_count) {
                if (!m_needed.test(static_cast<size_t>(reg)))
                    return false;
            } else if (!Same(pair, region.registers[reg], m_entry[reg]) && !CellAt(pair, kRegion, Place::Kind::Register, reg)) {
                return false;
            }
        }
        return true;
    }

    // --- where paths meet

    // whether a term means something else each time the point is passed
    bool MovesAt(int32_t term, int32_t point, int32_t depth = 0) const {
        const auto &value = m_terms[term];
        if (!value.moves)
            return false;
        if (value.owner >= 0)
            return value.owner == point;
        if (depth > 8)
            return true;
        const bool binary = value.shape == Shape::And || value.shape == Shape::Or || value.shape == Shape::Equals || value.shape == Shape::Sum;
        return MovesAt(value.a, point, depth + 1) || (binary && MovesAt(value.b, point, depth + 1));
    }
    // Folds what this path knows into what earlier ones brought here: a place holding different values gets a name of its own, shared by
    // every place holding the same two.
    Arrival Join(Pair &pair) {
        // imports both sides made alike are settled, seen from outside yet or not
        auto &mineImports = pair.machines[kCallee].imports, &theirImports = pair.machines[kRegion].imports;
        const auto [mine, theirs] = std::ranges::mismatch(mineImports, theirImports);
        mineImports.erase(mineImports.begin(), mine);
        theirImports.erase(theirImports.begin(), theirs);
        if (!pair.facts.empty()) {
            for (auto &machine : pair.machines) {
                for (auto &term : machine.registers)
                    term = Resolve(pair, term);
                machine.tail = Resolve(pair, machine.tail);
            }
            for (auto &cell : pair.cells)
                for (auto &place : cell.at)
                    place.value = Resolve(pair, place.value);
        }
        const uint64_t key = static_cast<uint64_t>(pair.machines[kCallee].pc) << 32 | static_cast<uint32_t>(pair.machines[kRegion].pc);
        const auto known = m_points.find(key);
        if (known == m_points.end()) {
            m_points.emplace(key, Point{static_cast<int32_t>(m_points.size()), pair});
            return Arrival::New;
        }
        auto &held = known->second.pair;
        const int32_t point = known->second.id;
        const auto steady = [&](int32_t term) { return !MovesAt(term, point); };
        if (held.cells.size() != pair.cells.size() || held.presets != pair.presets ||
            !std::ranges::all_of(held.presets, [&](const Preset &preset) { return steady(preset.table); }))
            return Arrival::Broken;
        for (size_t side = 0; side < 2; ++side)
            if (held.machines[side].imports != pair.machines[side].imports || !std::ranges::all_of(held.machines[side].imports, steady))
                return Arrival::Broken;

        bool changed = false;
        std::map<std::pair<int32_t, int32_t>, int32_t> names;
        boost::unordered_flat_set<int32_t> kept;
        const auto meet = [&](int32_t &mine, int32_t other) {
            if (mine == kUnknown || (mine == other && steady(mine)))
                return;
            int32_t joined = kUnknown;
            if (other != kUnknown) {
                const std::pair both{mine, other};
                if (const auto named = names.find(both); named != names.end()) {
                    joined = named->second;
                } else {
                    joined = m_terms[mine].owner == point && kept.insert(mine).second ? mine : Fresh(point);
                    names.emplace(both, joined);
                }
            }
            changed = changed || joined != mine;
            mine = joined;
        };
        for (size_t side = 0; side < 2; ++side) {
            auto &mine = held.machines[side];
            const auto &other = pair.machines[side];
            for (size_t reg = 0; reg < mine.registers.size(); ++reg)
                meet(mine.registers[reg], other.registers[reg]);
            meet(mine.tail, mine.top == other.top ? other.tail : kUnknown);
            if (mine.fastCall >= 0 && (mine.fastCall != other.fastCall || mine.builtin != other.builtin)) {
                mine.fastCall = -1;
                changed = true;
            }
        }
        for (size_t at = 0; at < held.cells.size(); ++at) {
            auto &mine = held.cells[at];
            const auto &other = pair.cells[at];
            if (mine.byReference != other.byReference || mine.shared != other.shared || mine.opened != other.opened)
                return Arrival::Broken;
            for (size_t side = 0; side < 2; ++side) {
                if (mine.at[side].kind != other.at[side].kind || mine.at[side].index != other.at[side].index)
                    return Arrival::Broken;
                meet(mine.at[side].value, other.at[side].value);
            }
        }
        meet(held.epoch, pair.epoch);
        const auto forgotten = std::erase_if(held.facts, [&](const std::pair<int32_t, bool> &fact) {
            return !steady(fact.first) || !std::ranges::contains(pair.facts, fact);
        });
        if (!changed && forgotten == 0)
            return Arrival::Known;
        pair = held;
        return Arrival::Merged;
    }
};

// A stretch of code a callee is matched with, and how the two line up.
struct InlinedRegion {
    const AnalyzedFunction &analyzed;
    RecoveryCache &cache;
    std::span<const LiftedFunction *const> chain;
    const InlineSourceMap &map;
    RecoveryState &state;
    const LiftedFunction &callee;
    const RecoveryCache::Callee &scan;
    const std::vector<const LiftedInstruction *> &calleeBody;
    int32_t source, lo, hi, frame;
    std::vector<const LiftedInstruction *> body = {};
    // the body, and the merges at the head of its blocks
    boost::unordered_flat_set<const LiftedInstruction *> inBody = {};
    // per callee instruction, the body's it was aligned with, or -1
    std::vector<int32_t> matchOf = {};
    // all the callee's work folded into the constants the body holds
    bool folded = false;
    // parameters the callee only passes through, by the result slot each leaves in
    boost::unordered_flat_map<int32_t, int32_t> passed = {};
    // instructions ahead of the region evaluating arguments the callee never reads
    std::vector<int32_t> unread = {};
    // of those, the ones evaluating a function the callee calls
    std::vector<const LiftedInstruction *> entered = {};
};

// What the callee was given, read off an operand of the body; none for a value the body itself made.
static std::optional<InlineArgument> ArgumentFrom(const InlinedRegion &region, const LiftedOperand &operand) {
    const auto &constants = region.analyzed.lpLiftedFunction->lpDeserialized->constants;
    switch (operand.type) {
    case LiftedOperandType::Register: {
        auto read = operand;
        const auto *definition = region.analyzed.GetDefinition(read);
        for (; definition && definition->operation == LiftedOperation::MOVE && region.inBody.contains(definition);
             definition = region.analyzed.GetDefinition(read))
            read = definition->operands[1];
        // code no path reaches reads no value
        if (read.ssaVersion < 0)
            return std::nullopt;
        if (!region.inBody.contains(definition))
            return InlineArgument{std::format("r{}.{}", read.value.reg, read.ssaVersion), Register(read.value.reg)};
        // a constant argument the body loads for a register-only operand (`value < low` with `low` = 0)
        if (definition && definition->operation == LiftedOperation::LOAD && definition->operands.size() > 1 &&
            definition->operands[1].type != LiftedOperandType::Register)
            return ArgumentFrom(region, definition->operands[1]);
        // a parameter a loop of the callee steps: what its register held on the way into the loop
        if (definition && definition->operation == LiftedOperation::PHI) {
            const auto made = [&](const LiftedOperand &input) { return region.inBody.contains(region.analyzed.GetDefinition(input)); };
            // values that meet right where the body starts are the argument
            if (std::none_of(definition->operands.begin() + 1, definition->operands.end(), made))
                return InlineArgument{std::format("r{}.{}", read.value.reg, read.ssaVersion), Register(read.value.reg)};
            std::optional<InlineArgument> entered;
            for (size_t k = 1; k < definition->operands.size(); ++k) {
                const auto &input = definition->operands[k];
                if (made(input))
                    continue;
                if (entered)
                    return std::nullopt;
                entered = InlineArgument{std::format("r{}.{}", input.value.reg, input.ssaVersion), Register(input.value.reg)};
            }
            return entered;
        }
        return std::nullopt;
    }
    case LiftedOperandType::ImmediateConstant:
        if (operand.value.imm.k >= 0 && static_cast<size_t>(operand.value.imm.k) < constants.size())
            if (const auto &constant = constants[operand.value.imm.k]; const auto key = ConstantKey(constant))
                return constant.kType == LUA_TNIL ? ArgumentOf(constant, constants) : InlineArgument{*key, operand};
        return std::nullopt;
    case LiftedOperandType::ImmediateInteger:
        return InlineArgument{std::format("n{}", static_cast<double>(operand.value.imm.n)), operand};
    case LiftedOperandType::ImmediateBool:
        return InlineArgument{std::format("b{}", operand.value.imm.b), operand};
    case LiftedOperandType::ImmediateNil:
        return InlineArgument{"nil", operand};
    default:
        return std::nullopt;
    }
}

// Text the callee puts together, and what the compiler left of it: the characters it knew, and the values the body still formats.
struct BuiltText {
    // characters, or the parameter the callee's instruction `copy` passes
    struct Piece {
        std::vector<int32_t> symbols;
        int32_t parameter = -1;
        size_t copy = 0;
        // whatever a value the compiler computed reads as
        bool computed = false;
        // what stands there where the parameter was left out
        const std::string *fallback = nullptr;
    };
    std::vector<Piece> pieces;
    std::vector<int32_t> left;
    // the call of the body that formats the values left
    const LiftedInstruction *call = nullptr;
};

static std::vector<int32_t> SymbolsOf(const std::string &text) {
    std::vector<int32_t> symbols;
    std::ranges::transform(text, std::back_inserter(symbols), [](char symbol) { return static_cast<int32_t>(static_cast<unsigned char>(symbol)); });
    return symbols;
}

// The pieces of the text the callee's instruction at `a` makes; false when it makes none, or `fuel` runs out.
static bool SpellText(const InlinedRegion &region, size_t a, std::vector<BuiltText::Piece> &pieces, int32_t &fuel) {
    const auto &code = region.calleeBody;
    if (--fuel < 0)
        return false;
    const auto &constants = region.callee.lpDeserialized->constants;
    const auto &work = *code[a];
    const auto part = [&](int32_t reg) {
        const auto writer = LastWriter(code, a, reg);
        if (writer && code[*writer]->operation == LiftedOperation::MOVE) {
            const int32_t source = code[*writer]->operands[1].value.reg;
            if (source < region.callee.lpDeserialized->numparams && region.scan.firstWrite[static_cast<size_t>(source)] >= *writer) {
                pieces.push_back(BuiltText::Piece{{}, source, *writer});
                return;
            }
        } else if (writer && region.matchOf[*writer] < 0 && BaseOperation(code[*writer]->operation) == LiftedOperation::OR) {
            const int32_t source = code[*writer]->operands[1].value.reg;
            const auto *fallback = TextOf(code[*writer]->operands[2], constants);
            if (fallback && source < region.callee.lpDeserialized->numparams && region.scan.firstWrite[static_cast<size_t>(source)] >= *writer) {
                pieces.push_back(BuiltText::Piece{{}, source, *writer, false, fallback});
                return;
            }
        } else if (const auto *text = writer && code[*writer]->operation == LiftedOperation::LOAD ? TextOf(code[*writer]->operands[1], constants) : nullptr) {
            pieces.push_back(BuiltText::Piece{SymbolsOf(*text)});
            return;
        } else if (const size_t before = pieces.size(); writer && region.matchOf[*writer] < 0) {
            if (SpellText(region, *writer, pieces, fuel))
                return;
            pieces.resize(before);
            pieces.push_back(BuiltText::Piece{{}, -1, 0, true});
            return;
        }
        pieces.push_back(BuiltText::Piece{{kFormatted}});
    };
    if (work.operation == LiftedOperation::CONCAT) {
        for (int32_t reg = work.operands[1].value.reg; reg <= work.operands[2].value.reg; ++reg)
            part(reg);
        return true;
    }
    const auto *format = region.scan.texts[a];
    const auto symbols = format ? FormatSymbols(*format) : std::nullopt;
    if (!symbols)
        return false;
    // the text itself is the first argument
    int32_t next = work.operands[0].value.reg + 2;
    const int32_t end = work.operands[0].value.reg + work.operands[1].value.imm.n;
    for (const int32_t symbol : *symbols) {
        if (symbol != kFormatted)
            pieces.push_back(BuiltText::Piece{{symbol}});
        else if (next < end)
            part(next++);
        else
            return false;
    }
    return true;
}

// The same, each stretch of characters in one piece; none for a text of too many.
static std::optional<std::vector<BuiltText::Piece>> TextPieces(const InlinedRegion &region, size_t a) {
    std::vector<BuiltText::Piece> spelled, pieces;
    int32_t fuel = 512;
    if (!SpellText(region, a, spelled, fuel))
        return std::nullopt;
    for (auto &piece : spelled)
        if (piece.parameter < 0 && !piece.computed && !pieces.empty() && pieces.back().parameter < 0 && !pieces.back().computed)
            pieces.back().symbols.insert(pieces.back().symbols.end(), piece.symbols.begin(), piece.symbols.end());
        else
            pieces.push_back(std::move(piece));
    return pieces.size() <= 256 ? std::optional{std::move(pieces)} : std::nullopt;
}

// The callee's texts the compiler wrote strings into, with what it left of each. `placed` reads the body's value in place of one the callee makes.
static std::vector<BuiltText>
BuiltTexts(const InlinedRegion &region, const std::vector<const std::string *> &left, const std::function<std::optional<InlineArgument>(size_t)> &placed) {
    std::vector<BuiltText> texts;
    for (size_t a = 0; a < region.calleeBody.size(); ++a) {
        const int32_t match = region.matchOf[a];
        if (!region.scan.texts[a] && (match >= 0 || region.calleeBody[a]->operation != LiftedOperation::CONCAT))
            continue;
        BuiltText text;
        std::optional<std::vector<int32_t>> symbols;
        if (match >= 0) {
            text.call = region.body[static_cast<size_t>(match)];
            symbols = FormatSymbols(*left[static_cast<size_t>(match)]);
        } else if (const auto made = placed(a)) {
            if (const auto *constant = TextOf(made->operand, region.analyzed.lpLiftedFunction->lpDeserialized->constants))
                symbols = SymbolsOf(*constant);
        }
        auto pieces = symbols ? TextPieces(region, a) : std::nullopt;
        if (!pieces)
            continue;
        text.pieces = std::move(*pieces);
        text.left = std::move(*symbols);
        texts.push_back(std::move(text));
    }
    return texts;
}

// Binds the parameters `text` is made of to what stands in their places; false when no reading of it fits what is bound already.
static bool SolveText(const BuiltText &text, const InlinedRegion &region, std::vector<std::optional<InlineArgument>> &bound) {
    const auto &constants = region.analyzed.lpLiftedFunction->lpDeserialized->constants;
    const auto &left = text.left;
    const auto textOf = [&](const InlineArgument &argument) {
        return argument.value ? std::get_if<LuauString>(&argument.value->constantData) : TextOf(argument.operand, constants);
    };
    // the value the body formats at the `slot`th place it left
    const auto formatted = [&](size_t slot) -> std::optional<InlineArgument> {
        const auto uses = text.call ? region.analyzed.implicitUses.find(text.call) : region.analyzed.implicitUses.end();
        if (uses == region.analyzed.implicitUses.end() || slot + 1 >= uses->second.size())
            return std::nullopt;
        auto operand = Register(text.call->operands[0].value.reg + 2 + static_cast<int32_t>(slot));
        operand.ssaVersion = uses->second[slot + 1];
        return ArgumentFrom(region, operand);
    };
    int32_t steps = 0;
    const std::function<bool(size_t, size_t, size_t)> fits = [&](size_t at, size_t from, size_t slot) {
        if (++steps > 1 << 14)
            return false;
        if (at == text.pieces.size())
            return from == left.size();
        const auto &piece = text.pieces[at];
        if (piece.computed) {
            if (from < left.size() && left[from] == kFormatted)
                return fits(at + 1, from + 1, slot + 1);
            for (size_t end = from;; ++end) {
                if (fits(at + 1, end, slot))
                    return true;
                if (end == left.size() || left[end] == kFormatted)
                    return false;
            }
        }
        if (piece.parameter < 0) {
            if (left.size() - from < piece.symbols.size() || !std::ranges::equal(piece.symbols, std::span(left).subspan(from, piece.symbols.size())))
                return false;
            return fits(at + 1, from + piece.symbols.size(), slot + static_cast<size_t>(std::ranges::count(piece.symbols, kFormatted)));
        }
        auto &argument = bound[static_cast<size_t>(piece.parameter)];
        const auto *named = argument ? textOf(*argument) : nullptr;
        if (const auto *known = argument && argument->operand.type == LiftedOperandType::ImmediateNil && !argument->value ? piece.fallback : named) {
            const auto matches = [](char symbol, int32_t other) { return static_cast<unsigned char>(symbol) == other; };
            return left.size() - from >= known->size() && std::ranges::equal(*known, std::span(left).subspan(from, known->size()), matches) &&
                   fits(at + 1, from + known->size(), slot);
        }
        if (from < left.size() && left[from] == kFormatted) {
            const auto value = formatted(slot);
            if (!value || (argument && argument->key != value->key))
                return false;
            const bool fresh = !argument;
            argument = value;
            if (fits(at + 1, from + 1, slot + 1))
                return true;
            if (fresh)
                argument.reset();
            return false;
        }
        // two unknown strings side by side meet anywhere
        if (argument || (at + 1 < text.pieces.size() && text.pieces[at + 1].parameter >= 0 && !bound[static_cast<size_t>(text.pieces[at + 1].parameter)]))
            return false;
        LuauConstant constant{LUA_TSTRING};
        for (std::string taken;; taken.push_back(static_cast<char>(left[from++]))) {
            constant.constantData = taken;
            argument = InlineArgument{"s" + taken, {}, constant};
            if (fits(at + 1, from, slot)) {
                argument = ArgumentOf(piece.fallback && *piece.fallback == taken ? LuauConstant{} : constant, constants);
                return true;
            }
            if (from == left.size() || left[from] == kFormatted)
                break;
        }
        argument.reset();
        return false;
    };
    return fits(0, 0, 0);
}

// The instructions of the callee whose text it returns.
static std::vector<size_t> ReturnedTexts(const RecoveryCache::Callee &scan) {
    std::vector<size_t> made;
    for (size_t at = 0; at < scan.body.size(); ++at) {
        const auto &end = *scan.body[at];
        if (end.operation != LiftedOperation::RETURN || end.operands.size() < 2 || end.operands[1].value.imm.n != 2)
            continue;
        const auto writer = LastWriter(scan.body, at, end.operands[0].value.reg);
        if (writer && (scan.texts[*writer] || scan.body[*writer]->operation == LiftedOperation::CONCAT))
            made.push_back(*writer);
    }
    return made;
}

// Whether a text the callee returns, folded whole, is the constant the body leaves in `reg`: binds the parameters it is made of.
static bool SolveReturnedText(const InlinedRegion &region, int32_t reg, std::vector<std::optional<InlineArgument>> &bound) {
    const auto load = std::find_if(region.body.rbegin(), region.body.rend(), [&](const LiftedInstruction *instruction) {
        return Writes(*instruction).test(static_cast<size_t>(reg));
    });
    const auto *left = load == region.body.rend() ? nullptr : TextOf((*load)->operands[1], region.analyzed.lpLiftedFunction->lpDeserialized->constants);
    if (!left)
        return false;
    return std::ranges::any_of(ReturnedTexts(region.scan), [&](size_t made) {
        auto pieces = TextPieces(region, made);
        auto tried = bound;
        if (!pieces || !SolveText(BuiltText{std::move(*pieces), SymbolsOf(*left)}, region, tried))
            return false;
        bound = std::move(tried);
        return true;
    });
}

// `x`, or the number of the fewest digits near it that `forward` still takes to `value`.
template <class Forward> static double Spelled(double x, double value, const Forward &forward) {
    double scale = 1;
    for (int32_t digits = 0; digits <= 6; ++digits, scale *= 10) {
        const double rounded = std::round(x * scale) / scale;
        if (const std::optional<double> made = forward(rounded); made && Fission::SameNumber(*made, value))
            return rounded;
    }
    return x;
}

// The numbers a builtin of one number may have been given to make `value`.
static std::vector<double> Inverted(int32_t builtin, double value) {
    constexpr double kRadDeg = 3.14159265358979323846 / 180.0;
    switch (builtin) {
    case LBF_MATH_RAD:
        return {value / kRadDeg};
    case LBF_MATH_DEG:
        return {value * kRadDeg};
    case LBF_MATH_SQRT:
        return {value * value};
    case LBF_MATH_EXP:
        return {std::log(value)};
    case LBF_MATH_LOG:
        return {std::exp(value)};
    case LBF_MATH_ABS:
        return {value, -value};
    case LBF_MATH_FLOOR:
    case LBF_MATH_CEIL:
    case LBF_MATH_ROUND:
        return {value};
    default:
        return {};
    }
}

// Works the parameters not `bound` yet back from `value`, the number the compiler left in place of what the callee's instruction at `a` makes.
static void WorkBack(
    const InlinedRegion &region, const std::vector<std::optional<InlineArgument>> &bound, std::span<const int32_t> builtins, size_t a, double value,
    const std::function<void(int32_t, const InlineArgument &)> &offer, int32_t depth = 0
) {
    const auto &code = region.calleeBody;
    const auto &operands = code[a]->operands;
    const auto &constants = region.callee.lpDeserialized->constants, &callerConstants = region.analyzed.lpLiftedFunction->lpDeserialized->constants;
    if (depth > 8 || !Fission::IsFiniteDouble(value))
        return;
    const auto isParameter = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register && operand.value.reg < region.callee.lpDeserialized->numparams &&
               region.scan.firstWrite[operand.value.reg] >= a;
    };
    const auto known = [&](const LiftedOperand &operand) -> std::optional<double> {
        std::optional<FoldValue> folded;
        if (operand.type != LiftedOperandType::Register) {
            folded = FoldLiteral(operand, constants);
        } else if (isParameter(operand)) {
            if (const auto &argument = bound[operand.value.reg])
                folded = argument->value ? FoldConstant(*argument->value) : FoldLiteral(argument->operand, callerConstants);
        } else if (const auto writer = LastWriter(code, a, operand.value.reg); writer && code[*writer]->operation == LiftedOperation::LOAD) {
            folded = FoldLiteral(code[*writer]->operands[1], constants);
        }
        const auto *number = folded ? std::get_if<double>(&*folded) : nullptr;
        return number ? std::optional{*number} : std::nullopt;
    };
    const auto give = [&](const LiftedOperand &operand, double x) {
        if (operand.type != LiftedOperandType::Register || !Fission::IsFiniteDouble(x))
            return;
        if (isParameter(operand)) {
            if (!bound[operand.value.reg])
                offer(operand.value.reg, ArgumentFor(x, callerConstants));
        } else if (const auto writer = LastWriter(code, a, operand.value.reg); writer && region.matchOf[*writer] < 0) {
            WorkBack(region, bound, builtins, *writer, x, offer, depth + 1);
        }
    };
    switch (const auto operation = BaseOperation(code[a]->operation)) {
    case LiftedOperation::MOVE:
        give(operands[1], value);
        break;
    case LiftedOperation::MINUS:
        give(operands[1], -value);
        break;
    case LiftedOperation::OR:
        // the value left out reads as what stands in for it
        if (const auto fallback = known(operands[2]);
            fallback && Fission::SameNumber(*fallback, value) && isParameter(operands[1]) && !bound[operands[1].value.reg])
            offer(operands[1].value.reg, *ArgumentOf(LuauConstant{}, callerConstants));
        give(operands[1], value);
        break;
    case LiftedOperation::ADD:
    case LiftedOperation::SUB:
    case LiftedOperation::MUL:
    case LiftedOperation::DIV:
    case LiftedOperation::POW: {
        const auto forward = [&](double x, double y) -> std::optional<double> {
            const auto made = FoldBinary(operation, x, y);
            return made ? std::optional{std::get<double>(*made)} : std::nullopt;
        };
        const auto left = known(operands[1]), right = known(operands[2]);
        if (right) {
            const double x = operation == LiftedOperation::ADD   ? value - *right
                             : operation == LiftedOperation::SUB ? value + *right
                             : operation == LiftedOperation::MUL ? value / *right
                             : operation == LiftedOperation::DIV ? value * *right
                                                                 : std::pow(value, 1 / *right);
            give(operands[1], Spelled(x, value, [&](double each) { return forward(each, *right); }));
        } else if (left) {
            const double x = operation == LiftedOperation::ADD   ? value - *left
                             : operation == LiftedOperation::SUB ? *left - value
                             : operation == LiftedOperation::MUL ? value / *left
                             : operation == LiftedOperation::DIV ? *left / value
                                                                 : std::log(value) / std::log(*left);
            give(operands[2], Spelled(x, value, [&](double each) { return forward(*left, each); }));
        } else if (
            operands[1].type == LiftedOperandType::Register && operands[2].type == LiftedOperandType::Register && operands[1].value.reg == operands[2].value.reg
        ) {
            const auto twice = [&](double each) { return forward(each, each); };
            if (operation == LiftedOperation::ADD)
                give(operands[1], value / 2);
            else if (operation == LiftedOperation::MUL && value >= 0)
                for (const double root : {std::sqrt(value), -std::sqrt(value)})
                    give(operands[1], Spelled(root, value, twice));
        }
        break;
    }
    case LiftedOperation::CALL:
        if (builtins[a] >= 0 && operands[1].value.imm.n == 2) {
            for (const double x : Inverted(builtins[a], value))
                give(Register(operands[0].value.reg + 1), Spelled(x, value, [&](double each) { return FoldNumbers(builtins[a], std::span(&each, 1)); }));
        } else if (builtins[a] < 0) {
            // most such functions leave some of their values as they are
            for (int32_t slot = 0; slot < operands[1].value.imm.n - 1; ++slot)
                give(Register(operands[0].value.reg + 1 + slot), value);
        }
        break;
    default:
        break;
    }
}

static bool TestsTruth(LiftedOperation operation) { return operation == LiftedOperation::JUMPIF || operation == LiftedOperation::JUMPIFNOT; }

// Whether the callee's instruction at `a` copies a value for `p or q` or `p and q`, and the body lacks the test of it.
static bool SettledCopy(const InlinedRegion &region, size_t a) {
    const auto &code = region.calleeBody;
    return code[a]->operation == LiftedOperation::MOVE && a + 1 < code.size() && region.matchOf[a + 1] < 0 && TestsTruth(code[a + 1]->operation) &&
           code[a + 1]->operands[0].value.reg == code[a]->operands[0].value.reg;
}

// What a parameter may have been given, likeliest first, for the compiler to settle the test of it at `a`: left out, a flag, or the
// constant that stands where `p or q` did. `placed` is the body's value in place of what `a` makes, from an instruction on.
static std::vector<InlineArgument>
SettledArguments(const InlinedRegion &region, size_t a, bool last, const std::function<std::optional<InlineArgument>(size_t, size_t)> &placed) {
    const auto &code = region.calleeBody;
    const bool copies = SettledCopy(region, a);
    const auto operation = BaseOperation(code[copies ? a + 1 : a]->operation);
    if (!copies && region.matchOf[a] >= 0)
        return {};
    const bool either = operation == LiftedOperation::OR || (copies && operation == LiftedOperation::JUMPIF);
    if (!either && !TestsTruth(operation) && operation != LiftedOperation::AND && operation != LiftedOperation::NOT &&
        operation != LiftedOperation::CONDVALUE && operation != LiftedOperation::JUMPXEQK)
        return {};
    LiftedOperand nil{}, truth{}, falsehood{};
    nil.type = LiftedOperandType::ImmediateNil;
    truth.type = falsehood.type = LiftedOperandType::ImmediateBool;
    truth.value.imm.b = true, falsehood.value.imm.b = false;
    std::vector<InlineArgument> arguments{{"nil", nil}, {"bfalse", falsehood}, {"btrue", truth}};
    if (!either && !last)
        std::swap(arguments[0], arguments[1]);
    if (either) {
        const auto after = copies ? std::ranges::lower_bound(code, *JumpTarget(*code[a + 1]), {}, &LiftedInstruction::instructionIndex) - code.begin()
                                  : static_cast<std::ptrdiff_t>(a) + 1;
        if (const auto stands = placed(a, static_cast<size_t>(after)))
            arguments.insert(arguments.begin() + 1, *stands);
    }
    return arguments;
}

// Finds arguments the callee folds to the constants the body holds, any of which recompile to this body; the constants held and the
// callee's own literals seed the search.
static bool SolveFolded(const InlinedRegion &region, int32_t base, int32_t count, std::vector<std::optional<InlineArgument>> &bound) {
    const auto &callerConstants = region.analyzed.lpLiftedFunction->lpDeserialized->constants;
    const auto &calleeConstants = region.callee.lpDeserialized->constants;
    if (count < 1)
        return false;
    if (count == 1 && SolveReturnedText(region, base, bound))
        return true;
    std::vector<FoldValue> loaded;
    for (int32_t slot = 0; slot < count; ++slot) {
        const auto load = std::find_if(region.body.rbegin(), region.body.rend(),
                                       [&](const LiftedInstruction *instruction) { return Writes(*instruction).test(static_cast<size_t>(base + slot)); });
        const auto value = load == region.body.rend() ? std::nullopt : FoldLiteral((*load)->operands[1], callerConstants);
        if (!value)
            return false;
        loaded.push_back(*value);
    }
    std::vector<size_t> unknown;
    for (size_t parameter = 0; parameter < bound.size(); ++parameter)
        if (!bound[parameter])
            unknown.push_back(parameter);
    // rounding and the like take most pairs of arguments to the same value, which then says little of either
    const bool calls =
        std::ranges::any_of(region.calleeBody, [](const LiftedInstruction *made) { return BaseOperation(made->operation) == LiftedOperation::CALL; });
    if (unknown.empty() || unknown.size() > (calls ? 1u : 2u))
        return false;
    std::vector<FoldValue> literals;
    for (size_t k = 0; k < calleeConstants.size(); ++k) {
        LiftedOperand constant{};
        constant.type = LiftedOperandType::ImmediateConstant;
        constant.value.imm.k = static_cast<int32_t>(k);
        if (const auto literal = FoldLiteral(constant, calleeConstants))
            literals.push_back(*literal);
    }
    for (const auto *instruction : region.calleeBody)
        if (BaseOperation(instruction->operation) != LiftedOperation::RETURN)
            for (const auto &operand : instruction->operands)
                if (operand.type == LiftedOperandType::ImmediateInteger)
                    literals.push_back(static_cast<double>(operand.value.imm.n));
    std::vector<FoldValue> candidates;
    const auto offer = [&](const std::optional<FoldValue> &candidate) {
        if (candidate && IsFinite(*candidate) && candidates.size() < 128 &&
            std::ranges::none_of(candidates, [&](const FoldValue &seen) { return SameFold(seen, *candidate); }))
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
    std::vector<std::optional<FoldValue>> arguments(bound.size());
    for (size_t parameter = 0; parameter < bound.size(); ++parameter)
        if (const auto &argument = bound[parameter]; argument && argument->operand.type != LiftedOperandType::Register)
            arguments[parameter] = argument->value ? FoldConstant(*argument->value) : FoldLiteral(argument->operand, callerConstants);
    const auto matches = [&] {
        const auto returned = FoldCall(region.callee, region.map, arguments, count);
        if (!returned || !std::ranges::equal(*returned, loaded, SameFold))
            return false;
        for (const size_t parameter : unknown)
            bound[parameter] = ArgumentFor(*arguments[parameter], callerConstants);
        return true;
    };
    for (const auto &first : candidates) {
        arguments[unknown[0]] = first;
        if (unknown.size() == 1) {
            if (matches())
                return true;
            continue;
        }
        for (const auto &second : candidates) {
            arguments[unknown[1]] = second;
            if (matches())
                return true;
        }
    }
    return false;
}

// Whether `argument` is a truthy literal the callee may put in place of a `parameter` left out: it tests that one.
static bool MayBeDefault(const InlinedRegion &region, const InlineArgument &argument, size_t parameter) {
    const auto type = argument.operand.type;
    if (!argument.value && (type == LiftedOperandType::Register || (type == LiftedOperandType::ImmediateBool && !argument.operand.value.imm.b)))
        return false;
    return std::ranges::any_of(region.calleeBody, [&](const LiftedInstruction *instruction) {
        const auto operation = BaseOperation(instruction->operation);
        const size_t read = operation == LiftedOperation::OR || operation == LiftedOperation::ORK || operation == LiftedOperation::CONDVALUE ? 1 : 0;
        return (read == 1 || TestsTruth(operation) || operation == LiftedOperation::JUMPXEQK) && read < instruction->operands.size() &&
               instruction->operands[read].type == LiftedOperandType::Register && static_cast<size_t>(instruction->operands[read].value.reg) == parameter;
    });
}

// The call that does all the region does when given `bound`, or none unless that is proven.
// Whether `reg`, read by `reader` alone from here on, is a temporary: a slot of what `reader` puts together, or free again after it.
static bool GivenUpTo(const std::vector<LiftedInstruction> &instructions, const LiftedInstruction &reader, int32_t reg) {
    if (const auto range = SSABuilder::GetImplicitReads(reader); range && reg >= range->first && (range->open || reg < range->first + range->count))
        return true;
    // the first statement from `pc` on takes it, after what it evaluates above it for that
    const auto taken = [&](size_t pc) {
        for (bool above = false; pc < instructions.size(); ++pc) {
            const auto &instruction = instructions[pc];
            const auto written = Writes(instruction);
            if (written.test(static_cast<size_t>(reg)))
                return true;
            if (instruction.operation == LiftedOperation::RETURN || JumpsAlways(instruction.operation) ||
                (above && written.none() && !IsFastCall(instruction.operation) && instruction.operation != LiftedOperation::NOP))
                return false;
            above = above || (written >> static_cast<size_t>(reg)).any();
        }
        return false;
    };
    const auto target = JumpTarget(reader);
    return taken(static_cast<size_t>(reader.instructionIndex)) || (target && *target > reader.instructionIndex && taken(static_cast<size_t>(*target)));
}

// For a callee that always returns one parameter as it came, the compiler evaluates the argument right where the result goes and copies
// nothing: the register of such an argument, when a value after the region is made of what it holds.
static std::optional<int32_t> ReturnedArgument(const InlinedRegion &region, const std::vector<std::optional<InlineArgument>> &bound) {
    const auto &function = *region.analyzed.lpLiftedFunction;
    std::optional<int32_t> parameter;
    for (const auto *instruction : region.calleeBody) {
        if (instruction->operation != LiftedOperation::RETURN)
            continue;
        const int32_t reg = instruction->operands[0].value.reg;
        if (instruction->operands.size() < 2 || instruction->operands[1].value.imm.n != 2 || (parameter && *parameter != reg))
            return std::nullopt;
        parameter = reg;
    }
    if (!parameter || static_cast<size_t>(*parameter) >= bound.size() || !bound[static_cast<size_t>(*parameter)] ||
        std::ranges::any_of(region.calleeBody, [&](const auto *instruction) { return Writes(*instruction).test(static_cast<size_t>(*parameter)); }))
        return std::nullopt;
    const auto &argument = *bound[static_cast<size_t>(*parameter)];
    if (argument.operand.type != LiftedOperandType::Register)
        return std::nullopt;
    const int32_t reg = argument.operand.value.reg;
    // a recorded local that outlives the region was there before the call
    if (std::ranges::any_of(function.lpDeserialized->locvars, [&](const auto &local) {
            return local.reg == reg && local.startpc <= region.lo && local.endpc > region.hi + 1;
        }))
        return std::nullopt;
    for (int32_t pc = region.lo - 1; pc >= 0; --pc) {
        const auto &instruction = function.instructions[static_cast<size_t>(pc)];
        const auto written = Writes(instruction);
        if (written.test(static_cast<size_t>(reg))) {
            const auto made = region.cache.definitions.find(&instruction);
            if (made == region.cache.definitions.end() || instruction.operation == LiftedOperation::NEWCLOSURE ||
                instruction.operation == LiftedOperation::DUPCLOSURE)
                return std::nullopt;
            const auto value = std::ranges::find(made->second, reg, &SSARef::regIndex);
            const auto users = value == made->second.end() ? region.analyzed.users.end() : region.analyzed.users.find(*value);
            if (users == region.analyzed.users.end() || argument.key != std::format("r{}.{}", value->regIndex, value->version))
                return std::nullopt;
            const LiftedInstruction *reader = nullptr;
            for (const auto *user : users->second)
                if (!region.inBody.contains(user) && !IsFastCall(user->operation) && std::exchange(reader, user))
                    return std::nullopt;
            return reader && reader->instructionIndex > region.hi && GivenUpTo(function.instructions, *reader, reg) ? std::optional{reg} : std::nullopt;
        }
        if (JumpTarget(instruction) || (written << (255 - static_cast<size_t>(reg))).any() ||
            (written.none() && instruction.operation != LiftedOperation::NOP && !IsFastCall(instruction.operation)))
            return std::nullopt;
    }
    return std::nullopt;
}

static std::optional<Recovery> ProveCall(const InlinedRegion &region, const std::vector<std::optional<InlineArgument>> &bound) {
    const auto &analyzed = region.analyzed;
    const auto &chain = region.chain;
    const auto &function = *analyzed.lpLiftedFunction;
    const auto &instructions = function.instructions;
    const auto &body = region.body;
    const auto &calleeBody = region.calleeBody;
    const auto *callee = region.callee.lpDeserialized;
    auto &state = region.state;
    const int32_t lo = region.lo, hi = region.hi;

    const auto closure = EnsureClosure(chain, callee, lo, state, region.map, false);
    if (!closure)
        return std::nullopt;
    const auto creation = closure->upvalue ? std::nullopt : CreationHeld(function, callee, lo, state);

    // the caller's locals the closure captures are the callee's upvalues: writes to them are the body's effects, not results
    std::bitset<256> captured;
    if (creation)
        for (size_t pc = static_cast<size_t>(*creation) + 1; pc < instructions.size() && instructions[pc].operation == LiftedOperation::CAPTURE; ++pc)
            if (EffectiveCaptureMode(instructions[pc]) == LCT_REF)
                captured.set(instructions[pc].operands[1].value.reg);
    const auto &open = OpenAt(function, state)[static_cast<size_t>(lo)];

    // a value the body defines and code after it reads, directly or through a merge, is a result; the sets below are order-independent
    std::vector<std::pair<const LiftedInstruction *, const std::vector<SSARef> *>> definitions;
    for (const auto *instruction : region.inBody)
        if (const auto at = region.cache.definitions.find(instruction); at != region.cache.definitions.end())
            definitions.emplace_back(instruction, &at->second);
    std::bitset<256> results;
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> reached;
    std::vector<SSARef> frontier;
    const auto follow = [&](const SSARef &start) {
        reached.clear();
        frontier.assign(1, start);
        for (size_t next = 0; next < frontier.size(); ++next) {
            const auto users = analyzed.users.find(frontier[next]);
            if (users == analyzed.users.end())
                continue;
            for (const auto *user : users->second) {
                if (region.inBody.contains(user))
                    continue;
                // a web of merges this wide counts as read
                if (user->operation != LiftedOperation::PHI || user->operands.empty() || frontier.size() > 4096) {
                    results.set(start.regIndex);
                    return;
                }
                const SSARef merged{user->operands[0].value.reg, user->operands[0].ssaVersion};
                if (reached.insert(merged).second)
                    frontier.push_back(merged);
            }
        }
    };
    // unless the callee returns what it wrote there: the result can land straight in a captured local (`b, a = a, f()`)
    boost::unordered_flat_set<const LiftedInstruction *> returned;
    int32_t mostReturned = 0;
    for (size_t a = 0; a < calleeBody.size(); ++a) {
        if (calleeBody[a]->operation == LiftedOperation::RETURN && calleeBody[a]->operands.size() > 1)
            mostReturned = calleeBody[a]->operands[1].value.imm.n == 0 ? 255 : (std::max)(mostReturned, calleeBody[a]->operands[1].value.imm.n - 1);
        if (region.matchOf[a] < 0)
            continue;
        const auto written = Writes(*calleeBody[a]);
        for (size_t next = a + 1; next < calleeBody.size(); ++next) {
            const auto &later = *calleeBody[next];
            if (later.operation == LiftedOperation::RETURN && later.operands.size() > 1) {
                const int32_t first = later.operands[0].value.reg, count = later.operands[1].value.imm.n - 1;
                for (int32_t reg = first; count > 0 && reg < first + count && reg < 256; ++reg)
                    if (written.test(static_cast<size_t>(reg)))
                        returned.insert(body[static_cast<size_t>(region.matchOf[a])]);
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
                if (definition->operation != LiftedOperation::PHI) {
                    bodyWrites.set(ref.regIndex);
                    // a closure may read it wherever it runs
                    if (open.test(ref.regIndex))
                        results.set(ref.regIndex);
                }
                if (const auto users = analyzed.users.find(ref); users == analyzed.users.end() || users->second.empty())
                    unread.set(ref.regIndex);
                else if (std::ranges::all_of(users->second, [&](const auto *user) { return region.inBody.contains(user); }))
                    internal.set(ref.regIndex);
            }
    // a cell a loop brings back open to its head was opened ahead of the loop: with nothing written there since, by the call
    const auto &opened = OpenAt(function, state);
    auto unwritten = bodyWrites & ~open;
    for (size_t pc = static_cast<size_t>(hi) + 1; unwritten.any() && pc < instructions.size() && pc < static_cast<size_t>(hi) + 512; ++pc) {
        results |= unwritten & opened[pc];
        unwritten &= ~Writes(instructions[pc]);
    }
    // what a body leaves behind an early return is code nothing runs: an argument only that reads was given all the same
    if (results.none()) {
        const auto runs = [&](size_t pc) {
            return std::ranges::none_of(analyzed.basicBlocks, [&](const BasicBlock &block) {
                return block.bType == BlockType::Dead && block.lpHead && block.lpHead <= &instructions[pc] && &instructions[pc] <= block.lpTail;
            });
        };
        // and so is what follows a loop without an end: SSA knows nothing of what the body writes there
        for (int32_t pc = lo; pc <= hi; ++pc)
            if (!runs(static_cast<size_t>(pc)))
                bodyWrites |= Writes(instructions[static_cast<size_t>(pc)]);
        auto held = bodyWrites;
        for (size_t pc = static_cast<size_t>(hi) + 1; held.any() && pc < instructions.size() && pc < static_cast<size_t>(hi) + 512; ++pc) {
            if (const auto read = held & Fission::RegistersRead(instructions[pc]); read.any() && !runs(pc))
                results |= read;
            held &= ~Writes(instructions[pc]);
        }
    }

    // a named local opens with what was written to its register last: by the body, it is what the call gave
    for (const auto &local : function.lpDeserialized->locvars)
        if (local.startpc > hi && local.startpc < hi + 512 && !local.varname.empty() && bodyWrites.test(local.reg) &&
            std::none_of(
                instructions.begin() + hi + 1, instructions.begin() + local.startpc,
                [&](const LiftedInstruction &between) { return JumpTarget(between) || Writes(between).test(local.reg); }
            ))
            results.set(local.reg);
    // a value left on the line of the callee's return that nothing reads was wanted all the same: an unread local took it
    if (results.none() && mostReturned > 0 && region.map.hasLineInfo) {
        const auto returnsOn = [&](int32_t pc) {
            const auto line = function.lpDeserialized->LineAt(pc);
            return line && std::ranges::any_of(calleeBody, [&](const LiftedInstruction *instruction) {
                       return instruction->operation == LiftedOperation::RETURN && callee->LineAt(instruction->instructionIndex) == line;
                   });
        };
        int32_t above = -1;
        for (int32_t pc = hi, left = mostReturned; pc >= lo && left > 0; --pc) {
            const auto &given = instructions[static_cast<size_t>(pc)];
            if (given.operation == LiftedOperation::NOP)
                continue;
            const int32_t reg = given.operation == LiftedOperation::LOAD || given.operation == LiftedOperation::MOVE ? given.operands[0].value.reg : -1;
            // a comparison writes its truth down whether or not anyone wants it
            const bool truth = pc > lo && instructions[static_cast<size_t>(pc) - 1].operation == LiftedOperation::LOADNJUMP;
            if (reg < 0 || truth || !unread.test(static_cast<size_t>(reg)) || (above >= 0 && reg != above - 1) || !returnsOn(pc))
                break;
            results.set(static_cast<size_t>(reg));
            above = reg;
            --left;
        }
    }
    // a function that returns nothing leaves nil on its own last line for each value the caller wants
    const auto leavesNil = [&] {
        const auto line = function.lpDeserialized->LineAt(hi);
        auto wanted = results;
        int32_t pc = hi;
        for (; line && pc >= lo && wanted.any(); --pc) {
            const auto &load = instructions[static_cast<size_t>(pc)];
            if (load.operation == LiftedOperation::NOP)
                continue;
            if (load.operation != LiftedOperation::LOAD || load.operands[1].type != LiftedOperandType::ImmediateNil ||
                function.lpDeserialized->LineAt(pc) != line)
                return false;
            wanted.reset(load.operands[0].value.reg);
        }
        return line && wanted.none() && pc >= lo && function.lpDeserialized->LineAt(pc) == line;
    };

    int32_t first = 0, last = -1, lowest = 0;
    if (results.any()) {
        if (bodyWrites.none() || (mostReturned < 1 && !leavesNil()))
            return std::nullopt;
        while (!results.test(static_cast<size_t>(first)))
            ++first;
        last = 255;
        while (!results.test(static_cast<size_t>(last)))
            --last;
        // an unread body local apart from the results reused a dead caller register too; results are contiguous, so it is no result slot
        const auto apart = [&](int32_t reg) {
            for (int32_t gap = reg + 1; gap < first; ++gap)
                if (!bodyWrites.test(static_cast<size_t>(gap)))
                    return true;
            return false;
        };
        // every slot of a result list gets its value, nil past the last one returned
        std::bitset<256> written;
        for (const auto *instruction : body)
            written |= Writes(*instruction);
        for (int32_t slot = first; slot < last; ++slot)
            if (!written.test(static_cast<size_t>(slot)))
                return std::nullopt;
        // a body local can reuse a dead caller register below the result: a temporary only the body reads, never an unread result slot
        const auto temporary = [&](int32_t reg) {
            const auto at = static_cast<size_t>(reg);
            return !bodyWrites.test(at) || internal.test(at) || (unread.test(at) && apart(reg));
        };
        while (lowest < first && temporary(lowest))
            ++lowest;
        // a call gives one value to its place in a list, so items lying side by side in one come from as many calls
        if (last > first)
            for (const auto &[definition, refs] : definitions)
                for (const auto &ref : *refs)
                    if (const auto users = analyzed.users.find(ref); users != analyzed.users.end() && results.test(ref.regIndex))
                        for (const auto *user : users->second) {
                            const auto operation = BaseOperation(user->operation);
                            if (!region.inBody.contains(user) && user->operands[0].value.reg != ref.regIndex &&
                                (operation == LiftedOperation::CALL || operation == LiftedOperation::SETLIST || operation == LiftedOperation::CONCAT))
                                return std::nullopt;
                        }
    }

    InlinedCallProof proof(region.callee, function, lo, hi, state, region.map);
    const auto entersWith = [&](const LiftedOperand &read) {
        // a call between the load and here may have written a variable captured by reference
        if (const auto *load = analyzed.GetDefinition(read); load && load->operation == LiftedOperation::LOAD && load->operands.size() > 1 &&
                                                             !region.inBody.contains(load) && !region.cache.referenceCaptured.test(read.value.reg))
            proof.EnterWith(read.value.reg, load->operands[1]);
    };
    for (const auto *instruction : body) {
        for (size_t index = 0; index < instruction->operands.size(); ++index)
            if (instruction->operands[index].type == LiftedOperandType::Register && SSABuilder::GetRegisterAccess(*instruction, index) != AccessType::Write)
                entersWith(instruction->operands[index]);
        if (const auto uses = analyzed.implicitUses.find(instruction);
            uses != analyzed.implicitUses.end() && BaseOperation(instruction->operation) == LiftedOperation::CALL)
            for (size_t slot = 0; slot < uses->second.size(); ++slot) {
                auto argument = Register(instruction->operands[0].value.reg + 1 + static_cast<int32_t>(slot));
                argument.ssaVersion = uses->second[slot];
                entersWith(argument);
            }
    }
    const auto *idle =
        creation && std::ranges::all_of(
                        Creations(function, callee, state), [&](int32_t made) { return OnlyCalled(analyzed, instructions[static_cast<size_t>(made)], state); }
                    )
            ? callee
            : nullptr;
    const auto stored = [&](int32_t reg) {
        const auto [known, fresh] = region.cache.stored.try_emplace(std::pair{reg, idle}, false);
        if (fresh)
            known->second = ClosuresStore(function, LCT_REF, reg, idle, state, region.map);
        return known->second;
    };
    if (!region.cache.own) {
        region.cache.own.emplace();
        for (int32_t upvalue = 0; upvalue < function.lpDeserialized->nups; ++upvalue)
            region.cache.own->push_back(chain.size() > 1 ? CapturedLocal(chain, chain.size() - 2, function.lpDeserialized, upvalue, state) : std::nullopt);
    }
    const auto &own = *region.cache.own;
    for (size_t upvalue = 0; upvalue < own.size(); ++upvalue)
        if (own[upvalue] && !own[upvalue]->byReference)
            proof.Fixes(static_cast<int32_t>(upvalue));
    for (const auto *load : region.entered)
        if (load->operation == LiftedOperation::GETUPVAL)
            proof.EnterWithUpvalue(load->operands[0].value.reg, load->operands[1].value.imm.n);
    // the innermost: a body inlined further out made the callee's closure there too
    size_t creator = creation ? chain.size() : chain.size() - 1;
    while (!creation && creator > 0 && !SoleCreation(*chain[creator - 1], callee, state))
        --creator;
    std::bitset<256> named;
    for (int32_t upvalue = 0; creator > 0 && upvalue < callee->nups; ++upvalue) {
        auto variable = CapturedLocal(chain, creator - 1, callee, upvalue, state, creation);
        // a capture recovery added stands only where the callee was written, not at the copies of its creation
        if (!variable && creation)
            variable = AddedCapture(chain, region.source, upvalue, state, region.map);
        if (!variable)
            continue;
        if (variable->level + 1 == chain.size()) {
            if (Disturbed(function, variable->creation, lo, variable->reg, variable->byReference, state))
                return std::nullopt;
            proof.Shares(upvalue, false, variable->reg, variable->byReference, variable->byReference && stored(variable->reg));
            named.set(static_cast<size_t>(variable->reg));
            continue;
        }
        const auto same = std::ranges::find_if(own, [&](const std::optional<CapturedVariable> &mine) {
            return mine && mine->level == variable->level && mine->reg == variable->reg &&
                   (mine->creation == variable->creation ||
                    (variable->creation < mine->creation &&
                     !Disturbed(*chain[variable->level], variable->creation, mine->creation, variable->reg, variable->byReference, state)));
        });
        if (same != own.end())
            proof.Shares(upvalue, true, static_cast<int32_t>(same - own.begin()), variable->byReference, variable->byReference);
    }
    for (int32_t reg = 0; reg < 256; ++reg)
        if (open.test(static_cast<size_t>(reg)) && !named.test(static_cast<size_t>(reg)))
            proof.Keeps(reg, stored(reg));

    const auto attempt = [&](int32_t base) -> std::optional<Recovery> {
        const int32_t count = last - base + 1;
        auto given = bound;
        for (const auto &[parameter, slot] : region.passed) {
            auto &argument = given[static_cast<size_t>(parameter)];
            if (region.folded || argument)
                continue;
            if (slot >= count) {
                LiftedOperand nil{};
                nil.type = LiftedOperandType::ImmediateNil;
                argument = InlineArgument{"nil", nil};
                continue;
            }
            const LiftedInstruction *copy = nullptr;
            for (const auto *instruction : body)
                if (Writes(*instruction).test(static_cast<size_t>(base + slot)))
                    copy = instruction;
            if (!copy || (copy->operation != LiftedOperation::MOVE && copy->operation != LiftedOperation::LOAD) || copy->operands.size() < 2)
                return std::nullopt;
            argument = ArgumentFrom(region, copy->operands[1]);
        }
        if (region.folded && !SolveFolded(region, base, count, given))
            return std::nullopt;
        std::vector<InlineArgument> arguments;
        for (const auto &argument : given) {
            if (!argument)
                return std::nullopt;
            arguments.push_back(*argument);
        }
        while (!arguments.empty() && arguments.back().operand.type == LiftedOperandType::ImmediateNil)
            arguments.pop_back();
        while (!arguments.empty() && MayBeDefault(region, arguments.back(), arguments.size() - 1) &&
               proof.Holds(std::span(arguments).first(arguments.size() - 1), base, count, results))
            do
                arguments.pop_back();
            while (!arguments.empty() && arguments.back().operand.type == LiftedOperandType::ImmediateNil);
        const auto passed = static_cast<int32_t>(arguments.size());
        if (region.frame + passed + 1 > 255 || region.frame + count > 255 || !proof.Holds(arguments, base, count, results))
            return std::nullopt;
        // a close the region shares with its caller survives only above registers the body leaves alone
        if (const int32_t ends = proof.EndsVariablesFrom(); ends < 256)
            for (int32_t pc = lo; pc <= hi; ++pc) {
                const auto written = Writes(instructions[static_cast<size_t>(pc)]);
                for (int32_t reg = 0; reg <= ends; ++reg)
                    if (written.test(static_cast<size_t>(reg)))
                        return std::nullopt;
            }

        const auto &live = LiveAt(function, state)[static_cast<size_t>(hi) + 1];
        if ((live & bodyWrites & ~results).any())
            return std::nullopt;
        // registers something later still needs as they are: code, a closure, or a call recovered next to this one
        const auto needed = [&](int32_t reg) {
            const auto at = static_cast<size_t>(reg);
            if (live.test(at) || open.test(at))
                return true;
            return !bodyWrites.test(at) && std::any_of(instructions.begin(), instructions.begin() + lo, [&](const LiftedInstruction &instruction) {
                return (instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE) &&
                       instruction.operands[0].value.reg == reg && !Disturbed(function, instruction.instructionIndex, lo, reg, false, state);
            });
        };
        const auto clear = [&] {
            for (int32_t reg = base; reg < region.frame; ++reg)
                if (open.test(static_cast<size_t>(reg)) || (!results.test(static_cast<size_t>(reg)) && needed(reg)))
                    return false;
            return true;
        };
        // an inlined body runs at the stack top: scratch at base+1 or right above the arguments there, or a body folded whole, means the
        // call can land on its result register directly instead of being copied down from above the frame; it runs over every register from there up
        const auto vacant = [&] {
            auto scratch = static_cast<size_t>(base) + 1;
            for (const auto &argument : arguments) {
                if (argument.operand.type != LiftedOperandType::Register || static_cast<size_t>(argument.operand.value.reg) != scratch)
                    break;
                ++scratch;
            }
            if (!region.folded && !bodyWrites.test(static_cast<size_t>(base) + 1)) {
                if (!bodyWrites.test(scratch))
                    return false;
                // arguments made while the result's register still holds something are made for a variable set again
                auto start = static_cast<size_t>(lo);
                for (; start > 0; --start) {
                    const auto &made = instructions[start - 1];
                    const auto written = Writes(made);
                    if (ControlFlowAnalyzer::JumpOperand(made.operation) || made.operation == LiftedOperation::RETURN ||
                        (written.none() && made.operation != LiftedOperation::NOP) || (written << (255 - static_cast<size_t>(base))).any())
                        break;
                }
                if (LiveAt(function, state)[start].test(static_cast<size_t>(base)))
                    return false;
            }
            return clear();
        };
        // several results land where the locals they open live, unless a closure holds one of those by reference
        const auto capturedResult = [&] {
            for (int32_t reg = base; reg < base + count && reg < 256; ++reg)
                if (region.cache.referenceCaptured.test(static_cast<size_t>(reg)))
                    return true;
            return false;
        };
        // an argument the inliner evaluated straight into its slot of a frame at the result is already where the call reads it
        const auto placed = [&](int32_t slot) {
            const auto &operand = arguments[static_cast<size_t>(slot)].operand;
            return operand.type != LiftedOperandType::Register || operand.value.reg < base || operand.value.reg == base + 1 + slot;
        };
        // a result other code stores too is a variable opened ahead of the call, which `x = f()` runs above and copies into
        const bool assigns = [&] {
            // merges of nothing but what the body leaves are still its result
            boost::unordered_flat_set<const LiftedInstruction *> own;
            for (bool grown = true; std::exchange(grown, false);)
                for (const BasicBlock *block : region.cache.blocks)
                    for (const auto &phi : block->phiNodes) {
                        if (phi.operands.empty() || phi.operands[0].value.reg != base || region.inBody.contains(&phi) || own.contains(&phi))
                            continue;
                        bool here = false, elsewhere = false;
                        for (size_t k = 1; k < phi.operands.size(); ++k)
                            if (const auto *stored = analyzed.GetDefinition(phi.operands[k]))
                                (region.inBody.contains(stored) || own.contains(stored) ? here : elsewhere) = true;
                        if (here && elsewhere)
                            return true;
                        if (here)
                            grown = own.insert(&phi).second;
                    }
            return false;
        }();
        // but `p or f()` and `p and f()` leave the result where the test found `p`
        const bool chosen = [&] {
            for (int32_t pc = lo - 1; pc >= 0 && pc > lo - 512; --pc) {
                const auto &before = instructions[static_cast<size_t>(pc)];
                if (before.operation == LiftedOperation::NOP)
                    continue;
                if (TestsTruth(before.operation) && before.operands[0].value.reg == base) {
                    const int32_t target = *JumpTarget(before);
                    return target > hi && target <= static_cast<int32_t>(instructions.size()) &&
                           std::all_of(instructions.begin() + hi + 1, instructions.begin() + target, [](const LiftedInstruction &padding) {
                               return padding.operation == LiftedOperation::NOP;
                           });
                }
                const auto written = Writes(before);
                if (JumpTarget(before) || written.none() || (written << (255 - static_cast<size_t>(base))).any())
                    return false;
            }
            return false;
        }();
        const bool lands = (!assigns || chosen) && base >= region.analyzed.lpLiftedFunction->lpDeserialized->numparams && count >= 1 &&
                           (count == 1 || count > mostReturned || !capturedResult()) && base + passed + 1 <= 255 &&
                           (closure->upvalue || closure->index < base) && std::ranges::all_of(std::views::iota(0, passed), placed) && vacant();
        // the three values a generic loop goes by are made where it reads them, with the arguments worked out above
        const bool drives = [&] {
            const auto reader = std::find_if(instructions.begin() + hi + 1, instructions.end(), [](const LiftedInstruction &next) {
                return next.operation != LiftedOperation::NOP;
            });
            if (count != 3 || reader == instructions.end() || reader->operands.empty() || reader->operands[0].value.reg != base ||
                (reader->operation != LiftedOperation::FORGPREP && reader->operation != LiftedOperation::FORGPREP_NEXT &&
                 reader->operation != LiftedOperation::FORGPREP_INEXT) ||
                base + passed + 1 > 255 || (!closure->upvalue && closure->index >= base))
                return false;
            for (int32_t slot = 0; slot < passed; ++slot)
                if (const auto &operand = arguments[static_cast<size_t>(slot)].operand;
                    operand.type == LiftedOperandType::Register && operand.value.reg >= base && operand.value.reg <= base + slot)
                    return false;
            return clear();
        }();
        const int32_t frame = lands || drives ? base : region.frame;

        Recovery recovery{lo, hi, region.source, {}};
        recovery.unread = region.unread;
        auto &code = recovery.code;
        code.push_back(
            closure->upvalue ? LiftedInstruction{LiftedOperation::GETUPVAL, -1, {Register(frame), Integer(closure->index)}}
                             : LiftedInstruction{LiftedOperation::MOVE, -1, {Register(frame), Register(closure->index)}}
        );
        for (int32_t slot = 0; slot < passed; ++slot) {
            const auto &argument = arguments[static_cast<size_t>(slot)];
            auto value = argument.operand;
            const bool copies = value.type == LiftedOperandType::Register;
            if (copies && value.value.reg == frame + 1 + slot)
                continue;
            value.ssaVersion = -1;
            if (argument.value)
                recovery.constants.emplace_back(code.size(), *argument.value);
            code.push_back(LiftedInstruction{copies ? LiftedOperation::MOVE : LiftedOperation::LOAD, -1, {Register(frame + 1 + slot), value}});
        }
        code.push_back(LiftedInstruction{LiftedOperation::CALL, -1, {Register(frame), Integer(passed + 1), Integer(count + 1)}});
        for (int32_t slot = 0; slot < count && frame != base; ++slot)
            if (results.test(static_cast<size_t>(base + slot)) || !needed(base + slot))
                code.push_back(LiftedInstruction{LiftedOperation::MOVE, -1, {Register(base + slot), Register(frame + slot)}});
        return recovery;
    };
    if (const auto kept = results.none() ? ReturnedArgument(region, bound) : std::nullopt) {
        results.set(static_cast<size_t>(*kept));
        first = last = *kept;
        if (auto recovery = attempt(first))
            return recovery;
        results.reset();
        first = 0, last = -1;
    }
    if (auto recovery = attempt(lowest))
        return recovery;
    return lowest != first ? attempt(first) : std::nullopt;
}

// Whether `instruction` reads `reg` as one of a run of registers.
static bool Takes(const LiftedInstruction &instruction, int32_t reg) {
    const auto range = SSABuilder::GetImplicitReads(instruction);
    return range && reg >= range->first && (range->open || reg < range->first + range->count);
}

// The builtin each instruction's FASTCALL names, for the FASTCALL and the call it stands for; -1 for any other.
static std::vector<int32_t> Builtins(std::span<const LiftedInstruction *const> body) {
    std::vector<int32_t> builtins(body.size(), -1);
    int32_t call = -1, builtin = -1;
    for (size_t at = 0; at < body.size(); ++at) {
        const auto &instruction = *body[at];
        if (const size_t skip = instruction.operation == LiftedOperation::FASTCALL ? 1 : 2;
            IsFastCall(instruction.operation) && instruction.operands.size() > skip) {
            call = instruction.instructionIndex + 1 + static_cast<int32_t>(instruction.operands[skip].value.imm.n);
            builtins[at] = builtin = static_cast<int32_t>(instruction.operands[0].value.imm.n);
        } else if (instruction.instructionIndex == call) {
            builtins[at] = builtin;
        }
    }
    return builtins;
}

// What `upvalue` of the function at `source` names: a parameter of one around it, or the function its variable was last set to.
struct CapturedCallee {
    bool parameter = false;
    int32_t source = -1;
};

static CapturedCallee CalleeCaptured(const InlineSourceMap &map, RecoveryState &state, int32_t source, int32_t upvalue) {
    for (int32_t parent = map.sources[source].parent; parent >= 0; source = parent, parent = map.sources[parent].parent) {
        const auto lifted = map.lifted.find(map.sources[parent].function);
        if (lifted == map.lifted.end())
            return {};
        const auto &code = lifted->second->instructions;
        const auto creates = [&](const LiftedInstruction &instruction) {
            return instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE
                       ? ClosureProto(instruction, *lifted->second, state, map)
                       : nullptr;
        };
        const auto creation =
            std::ranges::find_if(code, [&](const LiftedInstruction &instruction) { return creates(instruction) == map.sources[source].function; });
        const auto at = static_cast<size_t>(creation - code.begin()) + 1 + static_cast<size_t>(upvalue);
        if (at >= code.size() || code[at].operation != LiftedOperation::CAPTURE || code[at].operands.size() < 2)
            return {};
        upvalue = code[at].operands[1].value.reg;
        if (code[at].operands[0].value.imm.n == LCT_UPVAL)
            continue;
        const auto setter = std::find_if(std::make_reverse_iterator(creation + 1), code.rend(), [&](const LiftedInstruction &instruction) {
            return Writes(instruction).test(static_cast<size_t>(upvalue));
        });
        if (setter == code.rend())
            return {upvalue < map.sources[parent].function->numparams};
        const auto *made = creates(*setter);
        const auto known = std::ranges::find(map.sources, made, &InlineSourceMap::Source::function);
        return {false, made && known != map.sources.end() ? static_cast<int32_t>(known - map.sources.begin()) : -1};
    }
    return {};
}

// Whether the compiler left a call of the function at `source` a call though at least the constants in `given` are given there: it decides by
// the function and those, so it did not inline one with `given` either.
static bool LeftAsCall(const InlineSourceMap &map, RecoveryState &state, int32_t source, const std::vector<std::optional<InlineArgument>> &given) {
    if (!state.leftCalls) {
        auto &left = state.leftCalls.emplace();
        // a function an inlined body creates too was compiled where the body stood by itself, not knowing what its parameters would be
        boost::unordered_flat_map<const DeserializedFunction *, int32_t> creators;
        for (const auto &source : map.sources)
            for (const auto *child :
                 boost::unordered_flat_set<const DeserializedFunction *>(source.function->subfunctions.begin(), source.function->subfunctions.end()))
                ++creators[child];
        const auto shared = [&](int32_t at) {
            for (int32_t steps = 0; at >= 0 && steps <= static_cast<int32_t>(map.sources.size()); at = map.sources[at].parent, ++steps)
                if (const auto found = creators.find(map.sources[at].function); found != creators.end() && found->second > 1)
                    return true;
            return false;
        };
        for (int32_t caller = 0; caller < static_cast<int32_t>(map.sources.size()); ++caller) {
            const auto lifted = map.lifted.find(map.sources[caller].function);
            if (lifted == map.lifted.end() || shared(caller))
                continue;
            // the function each register holds, and the constant
            std::array<int32_t, 256> held;
            held.fill(-1);
            std::array<std::string, 256> constant;
            boost::unordered_flat_map<int32_t, int32_t> captured;
            for (size_t at = 0; at < lifted->second->instructions.size(); ++at) {
                const auto &instruction = lifted->second->instructions[at];
                const auto &operands = instruction.operands;
                if (instruction.operation == LiftedOperation::NOP || operands.empty())
                    continue;
                const auto reg = static_cast<size_t>(operands[0].value.reg);
                const bool rebuilt = at < lifted->second->recoveredCallAt.size() && lifted->second->recoveredCallAt[at] >= 0;
                // the compiler inlines no call in the function itself, nor one that may return any number of values or stands high in the frame
                if (BaseOperation(instruction.operation) == LiftedOperation::CALL && !rebuilt && held[reg] >= 0 && held[reg] != caller &&
                    operands[2].value.imm.n > 0 && reg < 128) {
                    RecoveryState::Constants constants;
                    const auto count = static_cast<size_t>(operands[1].value.imm.n);
                    for (size_t argument = 0; count > 0 && argument < constants.size(); ++argument)
                        constants[argument] = argument + 1 >= count ? "nil" : constant[reg + 1 + argument];
                    left[held[reg]].push_back(std::move(constants));
                }
                int32_t holds = -1;
                if (instruction.operation == LiftedOperation::MOVE)
                    holds = held[static_cast<size_t>(operands[1].value.reg)];
                else if (instruction.operation == LiftedOperation::GETUPVAL) {
                    const auto [found, fresh] = captured.try_emplace(operands[1].value.imm.n, -1);
                    if (fresh)
                        found->second = CalleeCaptured(map, state, caller, operands[1].value.imm.n).source;
                    holds = found->second;
                } else if (const auto *made = ClosureProto(instruction, *lifted->second, state, map))
                    holds = static_cast<int32_t>(std::ranges::find(map.sources, made, &InlineSourceMap::Source::function) - map.sources.begin());
                const auto written = Writes(instruction);
                const bool jumps = JumpTarget(instruction).has_value();
                for (size_t each = 0; each < held.size(); ++each) {
                    if (written.test(each))
                        held[each] = each == reg ? holds : -1;
                    if (written.test(each) || jumps)
                        constant[each].clear();
                }
                if (instruction.operation == LiftedOperation::LOAD && !jumps)
                    constant[reg] = OperandKey(instruction, 1, *lifted->second->lpDeserialized).value_or("");
            }
        }
    }
    const auto left = state.leftCalls->find(source);
    return left != state.leftCalls->end() && std::ranges::any_of(left->second, [&](const RecoveryState::Constants &other) {
               for (size_t argument = 0; argument < (std::min)(given.size(), other.size()); ++argument)
                   if (given[argument] && given[argument]->operand.type != LiftedOperandType::Register && given[argument]->key != other[argument])
                       return false;
               return true;
           });
}

// The instructions of `body` that run when each jump `taken` answers, 1 for taken and 0 for not, only goes that way and nothing follows
// one that `ends`.
static std::vector<bool> RunsGiven(const std::vector<const LiftedInstruction *> &body, const std::vector<int8_t> &taken, const std::vector<bool> &ends = {}) {
    std::vector<bool> runs(body.size(), false);
    std::vector<size_t> pending;
    const auto enter = [&](size_t at) {
        if (at < body.size() && !runs[at]) {
            runs[at] = true;
            pending.push_back(at);
        }
    };
    enter(0);
    while (!pending.empty()) {
        const size_t at = pending.back();
        pending.pop_back();
        if (!ends.empty() && ends[at])
            continue;
        const auto target = JumpTarget(*body[at]);
        if (target && taken[at] != 0)
            enter(
                static_cast<size_t>(
                    std::ranges::lower_bound(
                        body, *target + Fission::LatchBias(body[at]->operation), {},
                        [](const LiftedInstruction *instruction) { return instruction->instructionIndex; }
                    ) -
                    body.begin()
                )
            );
        if (body[at]->operation != LiftedOperation::RETURN && (!target || (!JumpsAlways(body[at]->operation) && taken[at] != 1)))
            enter(at + 1);
    }
    return runs;
}

static const LuauTable *TemplateOf(const LiftedInstruction &creation, const std::vector<LuauConstant> &constants) {
    if (creation.operation != LiftedOperation::DUPTABLE || creation.operands[1].type != LiftedOperandType::ImmediateConstant ||
        creation.operands[1].value.imm.k < 0 || static_cast<size_t>(creation.operands[1].value.imm.k) >= constants.size())
        return nullptr;
    return std::get_if<LuauTable>(&constants[creation.operands[1].value.imm.k].constantData);
}

// the constant a template holds for the field a store names; -1 for a field it leaves to a store, -2 for one it does not name
static int32_t TemplateField(const LuauTable &shape, const LiftedInstruction &store, const std::vector<LuauConstant> &constants) {
    if (store.operation != LiftedOperation::SETTABLEKS || store.operands.size() < 3 || store.operands[2].type != LiftedOperandType::ImmediateConstant ||
        store.operands[2].value.imm.k < 0 || static_cast<size_t>(store.operands[2].value.imm.k) >= constants.size())
        return -2;
    const auto *key = std::get_if<std::string>(&constants[store.operands[2].value.imm.k].constantData);
    const auto at = key ? std::ranges::find(shape.keys, *key) : shape.keys.end();
    const auto index = static_cast<size_t>(at - shape.keys.begin());
    return at == shape.keys.end() ? -2 : index < shape.valueConstantIndices.size() ? shape.valueConstantIndices[index] : -1;
}

// the value the region's table template holds in place of a store of the callee's
static std::optional<LiftedOperand> TemplateValue(const InlinedRegion &region, size_t a) {
    const auto &calleeBody = region.calleeBody;
    const auto &store = *calleeBody[a];
    if (region.matchOf[a] >= 0 || store.operation != LiftedOperation::SETTABLEKS)
        return std::nullopt;
    const auto &constants = region.callee.lpDeserialized->constants;
    size_t table = a;
    while (table-- > 0 &&
           !(calleeBody[table]->operation == LiftedOperation::DUPTABLE && calleeBody[table]->operands[0].value.reg == store.operands[1].value.reg))
        ;
    if (table >= a || region.matchOf[table] < 0)
        return std::nullopt;
    const auto *calleeTemplate = TemplateOf(*calleeBody[table], constants);
    const auto *bodyTemplate = TemplateOf(*region.body[region.matchOf[table]], region.analyzed.lpLiftedFunction->lpDeserialized->constants);
    if (!calleeTemplate || !bodyTemplate || TemplateField(*calleeTemplate, store, constants) != -1)
        return std::nullopt;
    LiftedOperand value{};
    value.type = LiftedOperandType::ImmediateConstant;
    value.value.imm.k = TemplateField(*bodyTemplate, store, constants);
    return value.value.imm.k < 0 ? std::nullopt : std::optional{value};
}

static std::optional<Recovery> RecoverRegion(
    const AnalyzedFunction &analyzed, RecoveryCache &cache, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map, RecoveryState &state,
    int32_t source, int32_t lo, int32_t hi, int32_t frame
);

static std::optional<Recovery> TryRegion(
    const AnalyzedFunction &analyzed, RecoveryCache &cache, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map, RecoveryState &state,
    int32_t source, int32_t lo, int32_t hi, int32_t frame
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
        const auto &leaving = instructions[hi--];
        // a loop's unwritten step is loaded after its limit
        if (leaving.operation == LiftedOperation::FORNPREP && hi >= lo && instructions[hi].operation == LiftedOperation::LOAD &&
            instructions[hi].operands[0].value.reg == leaving.operands[0].value.reg + 1) {
            if (auto recovery = hi > lo ? RecoverRegion(analyzed, cache, chain, map, state, source, lo, hi, frame) : std::nullopt)
                return recovery;
            --hi;
        }
    }
    // so can the caller's test of the call's value (`if f(x) then`); padding after the body's last instruction stays with it,
    // since the body's own exits jump past it
    int32_t last = hi;
    while (last > lo && instructions[last].operation == LiftedOperation::NOP)
        --last;
    if (last > lo && (NegatedTest(instructions[last].operation) || instructions[last].operation == LiftedOperation::JUMPXEQK))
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
    // the jump that closes the arm the call ends may lead to it
    for (int hops = 0; after < static_cast<int32_t>(instructions.size()) && hops < 8;) {
        if (instructions[after].operation == LiftedOperation::NOP) {
            ++after;
        } else if (const auto target = JumpTarget(instructions[after]); target && *target > after && instructions[after].operation == LiftedOperation::JUMP) {
            after = *target;
            ++hops;
        } else {
            break;
        }
    }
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

    // a call carries no control: the body is entered at its head, leaves only to the instruction after it, and returns nothing of the caller's;
    // what breaks that belongs to the caller, or to the callee's next body
    int32_t end = hi;
    for (const auto *instruction : cache.control) {
        const auto target = JumpTarget(*instruction);
        const bool inside = instruction->instructionIndex >= lo && instruction->instructionIndex <= hi;
        if (inside && ((instruction->operation == LiftedOperation::RETURN && !foldedExit(*instruction)) || (target && (*target < lo || *target > hi + 1))))
            end = (std::min)(end, instruction->instructionIndex - 1);
        else if (!inside && target && *target > lo && *target <= hi)
            end = (std::min)(end, *target - 1);
    }
    if (end < hi)
        return end >= lo ? RecoverRegion(analyzed, cache, chain, map, state, source, lo, end, frame) : std::nullopt;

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

    const auto &calleeBody = calleeScan.body;
    InlinedRegion region{analyzed, cache, chain, map, state, *liftedCallee->second, calleeScan, calleeBody, source, lo, hi, frame};
    auto &body = region.body;
    auto &inBody = region.inBody;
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

    auto &matchOf = region.matchOf;
    matchOf.assign(calleeBody.size(), -1);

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
    std::vector<int32_t> calleeLiterals, bodyLiterals, loadedLiterals;
    for (size_t a = 0; a < m; ++a) {
        calleeLiteralAt[a] = calleeLiterals.size();
        for (size_t index = 0; index < calleeBody[a]->operands.size(); ++index)
            calleeLiterals.push_back(literalId(*calleeBody[a], index, *callee));
    }
    for (size_t b = 0; b < n; ++b) {
        bodyLiteralAt[b] = bodyLiterals.size();
        for (size_t index = 0; index < body[b]->operands.size(); ++index) {
            bodyLiterals.push_back(literalId(*body[b], index, *function.lpDeserialized));
            const auto &operand = body[b]->operands[index];
            const auto *load = operand.type == LiftedOperandType::Register ? analyzed.GetDefinition(operand) : nullptr;
            loadedLiterals.push_back(load && load->operation == LiftedOperation::LOAD && load->operands.size() > 1 ? literalId(*load, 1, *function.lpDeserialized)
                                                                                                                  : bodyLiterals.back());
        }
    }
    const auto lineOf = [](const LiftedFunction &owner, const LiftedInstruction &instruction) {
        const auto at = static_cast<size_t>(instruction.instructionIndex);
        return at < owner.inlineLine.size() ? owner.inlineLine[at] : -1;
    };
    // the callee's own lines; an operation on one of them is not the callee's from another, which a dropped arm can read like
    std::vector<int32_t> calleeLines(m, -1);
    boost::unordered_flat_set<int32_t> ownLines;
    for (size_t a = 0; a < m; ++a) {
        const auto at = static_cast<size_t>(calleeBody[a]->instructionIndex);
        if (at < region.callee.inlineOrigin.size() && region.callee.inlineOrigin[at] < 0 && (calleeLines[a] = lineOf(region.callee, *calleeBody[a])) >= 0)
            ownLines.insert(calleeLines[a]);
    }
    // an interpolated string's call is no other call: it can fold away, and drops the arguments written into its text
    const auto &calleeTexts = calleeScan.texts;
    std::vector<const std::string *> bodyTexts(n);
    for (size_t b = 0; b < n; ++b)
        bodyTexts[b] = FormatText(body, function.lpDeserialized->constants, b);
    const auto calleeBuiltins = Builtins(calleeBody), bodyBuiltins = Builtins(body);
    std::vector<LiftedOperation> bodyClass(n);
    std::ranges::transform(body, bodyClass.begin(), [](const LiftedInstruction *instruction) { return InlineClass(instruction->operation); });
    // a literal the callee loads is the same literal inlined, so arms differing only in it align to the right one
    const auto same = [&](size_t a, size_t b) {
        if (foldedExit(*body[b]) || (calleeBuiltins[a] >= 0 && calleeBuiltins[a] != bodyBuiltins[b]))
            return false;
        if (const int32_t line = calleeLines[a] >= 0 ? lineOf(function, *body[b]) : -1; line != calleeLines[a] && ownLines.contains(line))
            return false;
        if (static_cast<bool>(calleeTexts[a]) != static_cast<bool>(bodyTexts[b]))
            return false;
        const auto calleeOperation = BaseOperation(calleeBody[a]->operation);
        const auto bodyOperation = BaseOperation(body[b]->operation);
        // `if c then return end` inlined with its result unused is one test jumping out of the body: `if not c then <exit>`
        const auto guardReturn = [&] {
            if (!Tests(calleeOperation) || !Tests(bodyOperation))
                return false;
            size_t exit = a + 1;
            while (exit < m && (calleeBody[exit]->operation == LiftedOperation::LOAD || calleeBody[exit]->operation == LiftedOperation::MOVE))
                ++exit;
            const bool constant = bodyOperation == LiftedOperation::JUMPXEQK && InlinesAs(calleeOperation, bodyOperation) && body[b]->operands.size() > 3 &&
                                  body[b]->operands[3].value.imm.b != (calleeOperation == LiftedOperation::JUMPIFNOTEQ);
            if ((!constant && NegatedTest(calleeOperation) != bodyOperation) || exit >= m || calleeBody[exit]->operation != LiftedOperation::RETURN ||
                JumpTarget(*body[b]) != hi + 1)
                return false;
            const auto target = JumpTarget(*calleeBody[a]);
            return target && *target > calleeBody[exit]->instructionIndex && (exit + 1 >= m || *target <= calleeBody[exit + 1]->instructionIndex);
        };
        // the callee's test names a constant that is a table's field here; the literals are compared below
        const bool testsField = calleeOperation == LiftedOperation::JUMPXEQK && calleeBody[a]->operands.size() > 3 &&
                                calleeBody[a]->operands[2].type == LiftedOperandType::ImmediateConstant &&
                                bodyOperation == (calleeBody[a]->operands[3].value.imm.b ? LiftedOperation::JUMPIFNOTEQ : LiftedOperation::JUMPIFEQ);
        if (!(InlinesAs(calleeOperation, bodyOperation) || testsField || guardReturn()) || AlignedOperands(*calleeBody[a]) != AlignedOperands(*body[b]))
            return false;
        if (calleeOperation != bodyOperation && bodyOperation == LiftedOperation::JUMPXEQK &&
            (body[b]->operands.size() < 4 || body[b]->operands[3].value.imm.b != (calleeOperation == LiftedOperation::JUMPIFNOTEQ)) && !guardReturn())
            return false;
        // `% 9973` inlined stays `% 9973`, as an operand or loaded for it; the caller's own `% 256` after the body is not the callee's op
        for (size_t index = 0; index < calleeBody[a]->operands.size(); ++index)
            if (calleeBody[a]->operands[index].type == LiftedOperandType::ImmediateConstant)
                if (const auto calleeConstant = calleeLiterals[calleeLiteralAt[a] + index],
                    bodyConstant = loadedLiterals[bodyLiteralAt[b] + index];
                    calleeConstant >= 0 && calleeConstant != bodyConstant)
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
    // the function each call names, where it is known
    const auto rebuiltAs = [](const LiftedFunction &owner, const LiftedInstruction &instruction) {
        const auto at = static_cast<size_t>(instruction.instructionIndex);
        return at < owner.recoveredCallAt.size() && owner.recoveredCallAt[at] >= 0 ? owner.recoveredCalls[owner.recoveredCallAt[at]] : -1;
    };
    std::vector<int32_t> calleeCalls(m, -1), bodyCalls(n, -1);
    for (size_t a = 0; a < m; ++a)
        if (BaseOperation(calleeBody[a]->operation) == LiftedOperation::CALL)
            calleeCalls[a] = rebuiltAs(region.callee, *calleeBody[a]);
    for (size_t b = 0; b < n; ++b)
        if (BaseOperation(body[b]->operation) == LiftedOperation::CALL)
            bodyCalls[b] = rebuiltAs(function, *body[b]);
    // of two alignments as long, the one keeping more calls with their functions, then more operations on their own lines, then more upvalues
    // read in both, then more work than copies
    const auto weight = [&](size_t a, size_t b) -> uint32_t {
        return 65536 + (calleeCalls[a] >= 0 && calleeCalls[a] == bodyCalls[b] ? 256 : 0) +
               (calleeLines[a] >= 0 && calleeLines[a] == lineOf(function, *body[b]) ? 8 : 0) +
               (calleeBody[a]->operation == LiftedOperation::GETUPVAL && body[b]->operation == LiftedOperation::GETUPVAL ? 2 : 0) +
               (Works(*calleeBody[a]) ? 1 : 0);
    };
    std::vector<uint32_t> lengths((m + 1) * (n + 1), 0);
    const auto length = [&](size_t a, size_t b) -> uint32_t & { return lengths[a * (n + 1) + b]; };
    std::vector<bool> alike(m * n);
    for (size_t a = m; a-- > 0;) {
        const auto calleeClass = InlineClass(calleeBody[a]->operation);
        const bool copies = calleeBody[a]->operation == LiftedOperation::GETUPVAL;
        for (size_t b = n; b-- > 0;) {
            const bool alikeHere = (bodyClass[b] == calleeClass || (copies && bodyClass[b] == LiftedOperation::MOVE)) && same(a, b);
            alike[a * n + b] = alikeHere;
            length(a, b) = (std::max)({alikeHere ? length(a + 1, b + 1) + weight(a, b) : 0, length(a + 1, b), length(a, b + 1)});
        }
    }
    // among those, each operation of the body is taken as early as it can be, for the first of the callee's that it can stand for
    std::vector<bool> bodyMatched(n, false);
    for (size_t a = 0, b = 0; b < n && length(a, b) > 0; ++b) {
        size_t taken = a;
        while (taken < m && !(alike[taken * n + b] && length(taken + 1, b + 1) + weight(taken, b) == length(a, b)))
            ++taken;
        if (taken == m)
            continue;
        matchOf[taken] = static_cast<int32_t>(b);
        bodyMatched[b] = true;
        a = taken + 1;
    }
    // what puts a call's function in place goes with the call
    for (size_t a = 0; a < m; ++a) {
        if (calleeCalls[a] < 0 || matchOf[a] < 0 || calleeCalls[a] != bodyCalls[static_cast<size_t>(matchOf[a])])
            continue;
        const auto b = static_cast<size_t>(matchOf[a]);
        const auto named = LastWriter(calleeBody, a, calleeBody[a]->operands[0].value.reg), found = LastWriter(body, b, body[b]->operands[0].value.reg);
        if (!named || !found || !alike[*named * n + *found] || matchOf[*named] == static_cast<int32_t>(*found))
            continue;
        std::ranges::replace(matchOf, static_cast<int32_t>(*found), -1);
        if (matchOf[*named] >= 0)
            bodyMatched[static_cast<size_t>(matchOf[*named])] = false;
        matchOf[*named] = static_cast<int32_t>(*found);
        bodyMatched[*found] = true;
    }
    // the copy of an argument to a builtin or a text that folded away is gone with it, and so is that of the function a rebuilt call names: what it
    // aligned to is some other copy
    for (size_t a = 0; a < m; ++a) {
        if (matchOf[a] < 0 || calleeBody[a]->operation != LiftedOperation::MOVE)
            continue;
        const int32_t copied = calleeBody[a]->operands[0].value.reg;
        for (size_t c = a + 1; c < m; ++c) {
            const bool passes = Takes(*calleeBody[c], copied);
            const bool calls = BaseOperation(calleeBody[c]->operation) == LiftedOperation::CALL && calleeBody[c]->operands[0].value.reg == copied;
            const auto *called = calls && matchOf[c] >= 0 ? analyzed.GetDefinition(SourceOperand(*body[matchOf[c]], 0)) : nullptr;
            if ((passes && matchOf[c] < 0 && (calleeBuiltins[c] >= 0 || calleeTexts[c])) ||
                (called && called->operation == LiftedOperation::GETUPVAL && inBody.contains(called))) {
                bodyMatched[static_cast<size_t>(matchOf[a])] = false;
                matchOf[a] = -1;
            }
            if (passes || calls || Writes(*calleeBody[c]).test(static_cast<size_t>(copied)))
                break;
        }
    }
    // a rebuilt call takes a copy of what the callee loads straight into its argument: the load is the callee's, not the copy
    for (size_t a = 0; a < m; ++a) {
        if (matchOf[a] < 0 || calleeBody[a]->operation != LiftedOperation::GETUPVAL || body[matchOf[a]]->operation != LiftedOperation::MOVE)
            continue;
        const auto *load = analyzed.GetDefinition(SourceOperand(*body[matchOf[a]], 1));
        const auto at = static_cast<size_t>(std::ranges::find(body, load) - body.begin());
        if (at == n || bodyMatched[at] || load->operation != LiftedOperation::GETUPVAL || !alike[a * n + at])
            continue;
        bodyMatched[static_cast<size_t>(matchOf[a])] = false;
        bodyMatched[at] = true;
        matchOf[a] = static_cast<int32_t>(at);
    }
    // which copy of a parameter into the result stands for which of the callee's its place in the arms tells better
    std::vector<int32_t> returnedAs(m, -1);
    const auto sets = [](const LiftedInstruction &instruction) {
        return instruction.operation == LiftedOperation::MOVE || instruction.operation == LiftedOperation::LOAD;
    };
    const auto returnsParameter = [&](size_t a) {
        if (calleeBody[a]->operation != LiftedOperation::MOVE || calleeBody[a]->operands[1].value.reg >= callee->numparams ||
            calleeScan.firstWrite[calleeBody[a]->operands[1].value.reg] < a)
            return false;
        size_t end = a + 1;
        while (end < m && sets(*calleeBody[end]))
            ++end;
        if (end == m || calleeBody[end]->operation != LiftedOperation::RETURN || calleeBody[end]->operands.size() < 2)
            return false;
        const int32_t slot = calleeBody[a]->operands[0].value.reg - calleeBody[end]->operands[0].value.reg;
        return slot >= 0 && slot < calleeBody[end]->operands[1].value.imm.n - 1;
    };
    for (size_t a = 0; a < m; ++a)
        if (matchOf[a] >= 0 && returnsParameter(a)) {
            returnedAs[a] = matchOf[a];
            bodyMatched[static_cast<size_t>(matchOf[a])] = false;
            matchOf[a] = -1;
        }
    const auto works = Works;
    // a constant or an argument the callee stores to a variable of the caller's own is put straight into it
    std::vector<int32_t> storedBy(m, -1);
    if (const auto creation = map.hasLineInfo ? CreationHeld(function, callee, lo, state) : std::nullopt)
        for (size_t a = 0, from = 0; a < m; ++a) {
            if (calleeBody[a]->operation != LiftedOperation::SETUPVAL)
                continue;
            const auto capture = static_cast<size_t>(*creation) + 1 + static_cast<size_t>(calleeBody[a]->operands[1].value.imm.n);
            if (capture >= instructions.size() || instructions[capture].operation != LiftedOperation::CAPTURE ||
                EffectiveCaptureMode(instructions[capture]) != LCT_REF)
                continue;
            const auto variable = static_cast<size_t>(instructions[capture].operands[1].value.reg);
            const int32_t value = calleeBody[a]->operands[0].value.reg;
            const auto writer = LastWriter(calleeBody, a, value);
            if (writer ? calleeBody[*writer]->operation != LiftedOperation::LOAD : value >= callee->numparams)
                continue;
            size_t b = from;
            while (b < n &&
                   !(sets(*body[b]) && Writes(*body[b]).test(variable) && (!bodyMatched[b] || (writer && matchOf[*writer] == static_cast<int32_t>(b)))))
                ++b;
            if (b == n)
                continue;
            storedBy[a] = static_cast<int32_t>(b);
            bodyMatched[b] = true;
            from = b + 1;
        }
    // unless the line info marks the loads as the callee's: its arguments are then solved back from the constants left
    const bool foldedBody = region.folded =
        std::ranges::any_of(calleeBody, [&](const LiftedInstruction *instruction) { return works(*instruction); }) &&
        std::ranges::none_of(std::views::iota(size_t{0}, m), [&](size_t a) { return (matchOf[a] >= 0 || storedBy[a] >= 0) && works(*calleeBody[a]); });
    const auto foldedLoad = [&](const LiftedInstruction *instruction) {
        return instruction->operation == LiftedOperation::LOAD && instruction->operands.size() > 1 &&
               (FoldLiteral(instruction->operands[1], function.lpDeserialized->constants) ||
                TextOf(instruction->operands[1], function.lpDeserialized->constants));
    };
    // the caller's fastcall reading the result carries the argument's line
    if (const auto other = std::ranges::find_if_not(body, foldedLoad); foldedBody && other != body.end() && other != body.begin())
        return RecoverRegion(analyzed, cache, chain, map, state, source, lo, (*other)->instructionIndex - 1, frame);
    if (foldedBody && ((!map.hasLineInfo && !cache.folded) || !std::ranges::all_of(body, foldedLoad) ||
                       (ReturnedTexts(calleeScan).empty() &&
                        std::ranges::any_of(calleeBody, [](const LiftedInstruction *instruction) { return JumpTarget(*instruction).has_value(); }))))
        return std::nullopt;
    // a region found by alignment alone must carry most of the callee's work, and more than one plain operation of it
    if (cache.inferred && !foldedBody) {
        std::vector<int8_t> constantWork(m, -1);
        // std::function: Linux clang 18 crashes in codegen on a capturing deducing-this lambda here
        const std::function<bool(size_t)> constantIn = [&](size_t a) -> bool {
            if (constantWork[a] >= 0)
                return constantWork[a] == 1;
            constantWork[a] = 0;
            const auto &instruction = *calleeBody[a];
            const bool tests = Tests(instruction.operation);
            if (matchOf[a] >= 0 ||
                (!tests && (!Evaluates(instruction.operation) || instruction.operands.empty() || instruction.operands[0].type != LiftedOperandType::Register)))
                return false;
            for (size_t index = tests ? 0 : 1; index < instruction.operands.size(); ++index) {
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
        const auto constantText = [&](size_t a) {
            std::vector<BuiltText::Piece> pieces;
            int32_t fuel = 512;
            return SpellText(region, a, pieces, fuel) &&
                   std::ranges::none_of(pieces, [](const BuiltText::Piece &piece) { return std::ranges::contains(piece.symbols, kFormatted); });
        };
        // the text a piece of work helps make, by the instruction that makes it
        std::vector<int32_t> textOfWork(m, -1);
        for (size_t a = 0; a < m; ++a) {
            if (calleeBody[a]->operation == LiftedOperation::CONCAT || calleeTexts[a])
                textOfWork[a] = static_cast<int32_t>(a);
            if (calleeTexts[a])
                textOfWork[*LastWriter(calleeBody, a, calleeBody[a]->operands[0].value.reg)] = static_cast<int32_t>(a);
        }
        // work that shows, or that the compiler had no need to leave: what constants give, and stores that show as whatever computed
        // the value, into the caller's own local or the template of the table
        std::vector<bool> accounted(m, true);
        std::vector<size_t> settledTests;
        for (size_t a = 0; a < m; ++a) {
            if (!works(*calleeBody[a]) || matchOf[a] >= 0)
                continue;
            const auto &instruction = *calleeBody[a];
            const bool chosen = Chooses(instruction.operation) && instruction.operands[1].value.reg < callee->numparams &&
                                calleeScan.firstWrite[instruction.operands[1].value.reg] >= a;
            accounted[a] = (textOfWork[a] >= 0 && constantText(static_cast<size_t>(textOfWork[a]))) || constantIn(a) || chosen ||
                           instruction.operation == LiftedOperation::SETUPVAL || TemplateValue(region, a);
            if (accounted[a] && Tests(instruction.operation))
                settledTests.push_back(a);
        }
        // a test of constants leaves only the arm it goes to; the rest of the work must be there, for nothing else shows what is missing
        constexpr size_t kMostSettled = 6;
        std::optional<std::vector<bool>> runs;
        for (size_t ways = 0, least = m + 1; ways < size_t{1} << (std::min)(settledTests.size(), kMostSettled); ++ways) {
            std::vector<int8_t> taken(m, -1);
            for (size_t test = 0; test < settledTests.size(); ++test)
                taken[settledTests[test]] = test < kMostSettled ? static_cast<int8_t>(ways >> test & 1) : int8_t{-1};
            auto given = RunsGiven(calleeBody, taken);
            size_t strays = 0;
            bool whole = true;
            for (size_t a = 0; a < m && whole; ++a) {
                whole = accounted[a] || !given[a];
                strays += matchOf[a] >= 0 && works(*calleeBody[a]) && !given[a];
            }
            if (whole && strays < least) {
                least = strays;
                runs = std::move(given);
            }
        }
        if (!runs)
            return std::nullopt;
        Evidence evidence;
        for (size_t a = 0; a < m; ++a)
            if (works(*calleeBody[a]))
                evidence.Add(calleeBody[a]->operation, matchOf[a] >= 0);
        if (!evidence.Suffices(cache.read))
            return std::nullopt;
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
    // the counted loops the compiler unrolled, each from its preparation to its exit
    std::vector<std::pair<size_t, size_t>> unrolled;
    for (size_t a = 0; !foldedBody && a < m; ++a)
        if (matchOf[a] < 0 && calleeBody[a]->operation == LiftedOperation::FORNPREP)
            unrolled.emplace_back(
                a, std::ranges::lower_bound(calleeBody, *JumpTarget(*calleeBody[a]), {}, &LiftedInstruction::instructionIndex) - calleeBody.begin()
            );
    // every pass such a loop left is the callee's as much as the first
    for (const auto &[prep, exit] : unrolled) {
        const auto pass = std::views::iota(prep + 1, exit);
        const auto first = std::ranges::find_if(pass, [&](size_t a) { return matchOf[a] >= 0 && works(*calleeBody[a]); });
        for (size_t b = first == pass.end() ? n : static_cast<size_t>(matchOf[*first]); b < n; ++b) {
            if (!bodyMatched[b] && std::ranges::any_of(pass, [&](size_t a) { return alike[a * n + b]; }))
                bodyMatched[b] = true;
            else if (!bodyMatched[b] && works(*body[b]) && !IsFastCall(body[b]->operation))
                break;
        }
    }
    // returns become copies into the call's target and jumps past the body
    size_t matchedEnd = n;
    while (matchedEnd > 0 && !bodyMatched[matchedEnd - 1])
        --matchedEnd;
    // past its last matched operation the callee writes an upvalue only by a SETUPVAL; a copy into a captured local there is the caller's
    std::bitset<256> capturedLocals;
    if (const auto creation = CreationHeld(function, callee, lo, state))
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
    // which form a fast call takes depends on what its arguments folded into, so one that aligns with nothing says nothing
    const auto shortcut = [&](size_t b) { return b < matchedEnd && IsFastCall(body[b]->operation); };
    // a rebuilt call names its function, which the callee can have been given
    const auto namesCalled = [&](size_t b) {
        const auto at = static_cast<size_t>(body[b]->instructionIndex);
        return body[b]->operation == LiftedOperation::GETUPVAL && at < function.recoveredCallAt.size() && function.recoveredCallAt[at] >= 0;
    };
    // the callee has a field of the table in its place
    const auto namesTable = [&](size_t b) {
        size_t read = b + 1;
        while (read < n && body[read]->operation == LiftedOperation::NOP)
            ++read;
        return body[b]->operation == LiftedOperation::GETUPVAL && read < n && StandsForField(*body[read]) &&
               body[read]->operands[2].value.reg == body[b]->operands[0].value.reg;
    };
    for (size_t b = 0; b < n; ++b)
        if (!bodyMatched[b] && !shortcut(b) && !foldedExit(*body[b]) && !addedCapture(b) && !namesCalled(b) && !namesTable(b) &&
            (callerCopy(b) || (body[b]->operation != LiftedOperation::MOVE && body[b]->operation != LiftedOperation::JUMP &&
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
    const auto &callerConstants = function.lpDeserialized->constants;
    // The operand matched to the callee's `index`th. Where types make both numbers the compiler puts a constant second, so `low + x` can stand as `x + 1`.
    const auto matchedOperand = [&](size_t a, size_t index) {
        const auto &called = *calleeBody[a], &inlined = *body[matchOf[a]];
        const auto operation = called.operation;
        if (map.hasLineInfo && index > 0 && inlined.operation != operation && (operation == LiftedOperation::ADD || operation == LiftedOperation::MUL)) {
            size_t made = a;
            while (made > 0 && !Writes(*calleeBody[made - 1]).test(static_cast<size_t>(called.operands[2].value.reg)))
                --made;
            if (made > 0 && matchOf[made - 1] >= 0)
                index = 3 - index;
        }
        return SourceOperand(inlined, index);
    };
    const auto argumentFrom = [&](const LiftedOperand &operand) { return ArgumentFrom(region, operand); };
    const auto argumentAt = [&](size_t a, size_t index) -> std::optional<InlineArgument> {
        auto operand = matchedOperand(a, index);
        // code no path reaches has no versions: a register there holds what the body last put in it
        for (auto at = static_cast<size_t>(matchOf[a]); at-- > 0 && operand.type == LiftedOperandType::Register && operand.ssaVersion < 0;) {
            if (!Writes(*body[at]).test(static_cast<size_t>(operand.value.reg)))
                continue;
            if (body[at]->operation != LiftedOperation::LOAD && body[at]->operation != LiftedOperation::MOVE)
                return std::nullopt;
            operand = body[at]->operands[1];
        }
        return argumentFrom(operand);
    };
    // what the call matched to the callee's reads from the slot `reg` is in
    const auto passedIn = [&](size_t c, int32_t reg) -> std::optional<LiftedOperand> {
        if (matchOf[c] < 0 || calleeTexts[c])
            return std::nullopt;
        const auto &reader = *body[matchOf[c]];
        const auto uses = analyzed.implicitUses.find(&reader);
        const auto slot = static_cast<size_t>(reg - SSABuilder::GetImplicitReads(*calleeBody[c])->first);
        if (uses == analyzed.implicitUses.end())
            return std::nullopt;
        LiftedOperand argument{};
        if (slot < uses->second.size()) {
            argument = Register(SSABuilder::GetImplicitReads(reader)->first + static_cast<int32_t>(slot));
            argument.ssaVersion = uses->second[slot];
        } else if (
            const auto at = static_cast<size_t>(reader.instructionIndex);
            at < function.recoveredCallAt.size() && function.recoveredCallAt[at] >= 0 && !SSABuilder::GetImplicitReads(reader)->open
        ) {
            // a rebuilt call leaves out the nils it ends in
            argument.type = LiftedOperandType::ImmediateNil;
        } else {
            return std::nullopt;
        }
        return argument;
    };
    // a copied argument the inliner replaced by loading the constant straight into the register its consumer reads
    const auto loadedFor = [&](size_t a, size_t from) -> std::optional<InlineArgument> {
        int32_t copied = calleeBody[a]->operands[0].value.reg;
        for (size_t c = from; c < m; ++c) {
            const auto &consumer = *calleeBody[c];
            // the call a shortcut stands for reads the same registers
            if (matchOf[c] < 0 && IsFastCall(consumer.operation))
                continue;
            if (const auto target =
                    consumer.operation == LiftedOperation::JUMP || consumer.operation == LiftedOperation::LOADNJUMP ? JumpTarget(consumer) : std::nullopt) {
                const auto next = std::ranges::lower_bound(calleeBody, *target, {}, &LiftedInstruction::instructionIndex) - calleeBody.begin();
                if (static_cast<size_t>(next) <= c)
                    return std::nullopt;
                c = static_cast<size_t>(next) - 1;
                continue;
            }
            if (Takes(consumer, copied)) {
                const auto argument = passedIn(c, copied);
                return argument ? argumentFrom(*argument) : std::nullopt;
            }
            if (matchOf[c] < 0 && consumer.operation == LiftedOperation::MOVE && consumer.operands[1].value.reg == copied) {
                copied = consumer.operands[0].value.reg;
                continue;
            }
            for (size_t index = 0; index < consumer.operands.size(); ++index) {
                const AccessType access = SSABuilder::GetRegisterAccess(consumer, index);
                if (consumer.operands[index].type == LiftedOperandType::Register && consumer.operands[index].value.reg == copied &&
                    (access == AccessType::Read || access == AccessType::ReadWrite))
                    return matchOf[c] >= 0 ? argumentAt(c, index) : std::nullopt;
            }
            if (Writes(consumer).test(copied))
                return std::nullopt;
        }
        return std::nullopt;
    };

    const auto loadedInstead = [&](size_t a) { return loadedFor(a, a + 1); };

    const int32_t parameters = callee->numparams;
    std::vector<std::optional<InlineArgument>> bound(parameters);
    const auto bind = [&](int32_t parameter, const InlineArgument &argument) {
        if (!bound[parameter])
            bound[parameter] = argument;
        return bound[parameter]->key == argument.key;
    };
    const auto texts = BuiltTexts(region, bodyTexts, loadedInstead);
    // values a parameter may have had, likeliest first, where nothing the body reads names it
    std::vector<std::vector<InlineArgument>> offers(parameters);
    const auto offer = [&](int32_t parameter, const InlineArgument &argument, bool likely) {
        auto &offered = offers[parameter];
        if (std::ranges::none_of(offered, [&](const InlineArgument &other) { return other.key == argument.key; }))
            offered.insert(likely ? offered.begin() : offered.end(), argument);
    };
    boost::unordered_flat_set<int32_t> written, folded;
    // copies of parameters into a text the compiler wrote what it knew of them into
    boost::unordered_flat_set<size_t> spelled;
    for (const auto &text : texts)
        for (const auto &piece : text.pieces)
            if (piece.parameter >= 0)
                spelled.insert(piece.copy);
    // the constant a matched instruction reads, or a table holds, in place of the result of work the inliner folded
    const auto foldedResult = [&](size_t a) -> std::optional<LiftedOperand> {
        const auto loadedValue = [&](const LiftedOperand &operand) {
            const auto *load = operand.type == LiftedOperandType::Register ? analyzed.GetDefinition(operand) : nullptr;
            return load && load->operation == LiftedOperation::LOAD && load->operands.size() > 1 ? load->operands[1] : operand;
        };
        const int32_t result = calleeBody[a]->operands[0].value.reg;
        for (size_t c = a + 1; c < m; ++c) {
            const auto &consumer = *calleeBody[c];
            for (size_t index = 0; index < consumer.operands.size(); ++index) {
                if (consumer.operands[index].type != LiftedOperandType::Register || consumer.operands[index].value.reg != result ||
                    SSABuilder::GetRegisterAccess(consumer, index) != AccessType::Read)
                    continue;
                // copied to an argument, it is loaded straight into that argument's register
                if (const auto passed = consumer.operation == LiftedOperation::MOVE ? loadedInstead(c) : std::nullopt)
                    return passed->operand;
                if (matchOf[c] < 0) {
                    if (auto held = index == 0 ? TemplateValue(region, c) : std::nullopt)
                        return held;
                    continue;
                }
                return loadedValue(matchedOperand(c, index));
            }
            if (const auto argument = Takes(consumer, result) ? passedIn(c, result) : std::nullopt)
                return loadedValue(*argument);
            if (Writes(consumer).test(static_cast<size_t>(result)))
                break;
        }
        return std::nullopt;
    };
    // equalities the body tests against a constant, with the callee's operands that are parameters as they came: either side may be it
    std::vector<std::pair<const LiftedInstruction *, std::array<int32_t, 2>>> equalities;
    for (size_t a = 0; a < m; ++a) {
        const auto &instruction = *calleeBody[a];
        if (const auto *test = matchOf[a] >= 0 ? body[matchOf[a]] : nullptr; test && BaseOperation(test->operation) == LiftedOperation::JUMPXEQK &&
                                                                             instruction.operands.size() > 2 &&
                                                                             instruction.operands[2].type == LiftedOperandType::Register) {
            const auto parameterAt = [&](size_t index) {
                const int32_t reg = instruction.operands[index].value.reg;
                return reg < parameters && !written.contains(reg) ? reg : -1;
            };
            equalities.push_back({test, {parameterAt(0), parameterAt(2)}});
            continue;
        }
        for (size_t index = 0; index < instruction.operands.size() && !spelled.contains(a) && !SettledCopy(region, a); ++index) {
            const auto &operand = instruction.operands[index];
            const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
            if (operand.type != LiftedOperandType::Register || operand.value.reg >= parameters || written.contains(operand.value.reg) ||
                (access != AccessType::Read && access != AccessType::ReadWrite))
                continue;
            if (storedBy[a] >= 0) {
                const auto argument = argumentFrom(body[static_cast<size_t>(storedBy[a])]->operands[1]);
                if (!argument || !bind(operand.value.reg, *argument))
                    return std::nullopt;
                continue;
            }
            // the place a copy is read from tells it from its neighbours, which the alignment cannot
            const auto placed = instruction.operation == LiftedOperation::MOVE && index == 1 ? loadedInstead(a) : std::nullopt;
            if (placed || matchOf[a] < 0) {
                if (matchOf[a] < 0 && BaseOperation(instruction.operation) != LiftedOperation::JUMPXEQK &&
                    (FoldedIntoMatched(calleeBody, matchOf, a) || foldedResult(a)))
                    folded.insert(operand.value.reg);
                if (placed && !bind(operand.value.reg, *placed))
                    return std::nullopt;
                continue;
            }
            const auto argument = argumentAt(a, index);
            if (!argument || !bind(operand.value.reg, *argument))
                return std::nullopt;
        }
        // `if parameter == K` folded away: the argument may have been K, the likelier when the arm it guards survived
        if (instruction.operation == LiftedOperation::JUMPXEQK && matchOf[a] < 0 && instruction.operands.size() == 4 &&
            instruction.operands[0].value.reg < parameters && !written.contains(instruction.operands[0].value.reg) &&
            instruction.operands[2].type == LiftedOperandType::ImmediateConstant && instruction.operands[2].value.imm.k >= 0 &&
            static_cast<size_t>(instruction.operands[2].value.imm.k) < callee->constants.size()) {
            const int32_t target = instruction.instructionIndex + instruction.operands[1].value.imm.n;
            size_t next = a + 1;
            while (next < m && matchOf[next] < 0)
                ++next;
            // a path around the test reaches it too (a loop's latch, say): it says nothing about the arm
            const bool around = next < m && std::ranges::any_of(calleeBody, [&](const LiftedInstruction *jump) {
                const auto to = JumpTarget(*jump);
                return to && *to > instruction.instructionIndex && *to <= calleeBody[next]->instructionIndex &&
                       (jump->instructionIndex < instruction.instructionIndex || jump->instructionIndex > calleeBody[next]->instructionIndex);
            });
            if (const auto argument = ArgumentOf(callee->constants[instruction.operands[2].value.imm.k], callerConstants))
                offer(instruction.operands[0].value.reg, *argument,
                      instruction.operands[3].value.imm.b && next < m && !around && calleeBody[next]->instructionIndex < target);
        }
        const auto defined = Writes(instruction);
        for (int32_t reg = 0; reg < 256; ++reg)
            if (defined.test(reg))
                written.insert(reg);
    }
    for (const auto &text : texts)
        if (!SolveText(text, region, bound))
            return std::nullopt;
    for (const auto &[test, sides] : equalities) {
        const std::array values{argumentFrom(test->operands[0]), argumentFrom(test->operands[2])};
        const auto stands = [&](size_t side, size_t value) {
            return sides[side] < 0 || (values[value] && (!bound[sides[side]] || bound[sides[side]]->key == values[value]->key));
        };
        const size_t first = stands(0, 0) && stands(1, 1) ? 0 : 1;
        for (size_t side = 0; side < 2; ++side)
            if (!stands(side, side ^ first) || (sides[side] >= 0 && !bind(sides[side], *values[side ^ first])))
                return std::nullopt;
    }
    // `return parameter` in an arm, or a copy of one: the inliner loads the argument straight into the result where that arm starts
    const auto branches = [&](size_t c) { return JumpTarget(*calleeBody[c]) && !JumpsAlways(calleeBody[c]->operation); };
    const auto entryAt = [&](size_t start) {
        for (size_t c = 0; c < start; ++c)
            if (const auto target = matchOf[c] >= 0 && branches(c) ? JumpTarget(*body[matchOf[c]]) : std::nullopt;
                target && *JumpTarget(*calleeBody[c]) == calleeBody[start]->instructionIndex)
                return static_cast<size_t>(
                    std::ranges::find_if(body, [&](const LiftedInstruction *instruction) { return instruction->instructionIndex >= *target; }) - body.begin()
                );
        return start > 0 && matchOf[start - 1] >= 0 && branches(start - 1) ? static_cast<size_t>(matchOf[start - 1]) + 1 : n;
    };
    const auto given = [&](size_t entry) -> std::optional<InlineArgument> {
        if (entry >= n || bodyMatched[entry] || !sets(*body[entry]) || body[entry]->operands.size() < 2)
            return std::nullopt;
        return argumentFrom(body[entry]->operands[1]);
    };
    for (size_t a = 1; a < m; ++a) {
        const auto &instruction = *calleeBody[a];
        const bool copied = instruction.operation == LiftedOperation::MOVE;
        if (matchOf[a] >= 0 || (!copied && (instruction.operation != LiftedOperation::RETURN || instruction.operands.size() < 2)))
            continue;
        const int32_t first = instruction.operands[copied ? 1 : 0].value.reg, count = copied ? 1 : instruction.operands[1].value.imm.n - 1;
        // an arm that gives several values sets them one after another
        size_t start = a;
        while (copied && start > 0 && sets(*calleeBody[start - 1]) && entryAt(start) == n)
            --start;
        for (int32_t slot = 0; slot < count; ++slot) {
            const int32_t parameter = first + slot;
            const size_t ahead = a - start + static_cast<size_t>(slot);
            if (parameter >= parameters || bound[parameter] || written.contains(parameter))
                continue;
            if (const auto argument = given(entryAt(start) + ahead)) {
                bind(parameter, *argument);
                continue;
            }
            if (returnedAs[a] >= 0)
                if (const auto argument = argumentFrom(SourceOperand(*body[returnedAs[a]], 1)))
                    offer(parameter, *argument, true);
            // tests the compiler settled lead to the arm where the first of them stood
            for (size_t at = start; at > 0 && matchOf[at - 1] < 0 && branches(at - 1);)
                if (const auto argument = given(entryAt(--at) + ahead))
                    offer(parameter, *argument, true);
        }
    }
    // `{ k = parameter }` with a constant argument: the inliner folded the store into the template's value for `k`
    for (size_t a = 0; a < m; ++a) {
        const auto &operands = calleeBody[a]->operands;
        if (const auto value = TemplateValue(region, a);
            value && operands[0].type == LiftedOperandType::Register && operands[0].value.reg < parameters && !bound[operands[0].value.reg])
            if (const auto argument = argumentFrom(*value))
                bind(operands[0].value.reg, *argument);
    }
    // a parameter the callee never reads still had its argument evaluated, into a temporary nothing reads
    const auto calleeReads = [&](int32_t parameter) {
        return std::ranges::any_of(region.callee.instructions, [&](const LiftedInstruction &instruction) {
            for (size_t index = 0; index < instruction.operands.size(); ++index)
                if (instruction.operands[index].type == LiftedOperandType::Register && instruction.operands[index].value.reg == parameter &&
                    SSABuilder::GetRegisterAccess(instruction, index) != AccessType::Write)
                    return true;
            return false;
        });
    };
    // a parameter only passed through (`return count, tag`) is whatever the body leaves in its result slot
    auto &passed = region.passed;
    const auto returns = std::ranges::count(calleeBody, LiftedOperation::RETURN, &LiftedInstruction::operation);
    for (const auto *instruction : calleeBody)
        if (instruction->operation == LiftedOperation::RETURN && instruction->operands.size() > 1 &&
            instruction->operands[1].value.imm.n > (returns == 1 ? 1 : 2))
            for (int32_t slot = 0; slot < instruction->operands[1].value.imm.n - 1; ++slot)
                if (const int32_t reg = instruction->operands[0].value.reg + slot; reg < parameters && !bound[reg] && !written.contains(reg))
                    passed.emplace(reg, slot);
    if (!passed.empty() && returns != 1)
        return std::nullopt;
    // whether a call after the region leaves `reg` below its frame: a local still holds it
    const auto heldPast = [&](int32_t reg) {
        for (size_t pc = static_cast<size_t>(hi) + 1; pc < instructions.size(); ++pc) {
            const auto &instruction = instructions[pc];
            const auto defined = Writes(instruction);
            if (JumpTarget(instruction) || instruction.operation == LiftedOperation::RETURN)
                return false;
            for (int32_t at = 0; at <= reg; ++at)
                if (defined.test(static_cast<size_t>(at)))
                    return false;
            if (instruction.operation == LiftedOperation::CALL || instruction.operation == LiftedOperation::CALLFB)
                return instruction.operands[0].value.reg > reg;
        }
        return false;
    };
    const auto taken = [&](const SSARef &value) {
        return std::ranges::contains(bound, std::format("r{}.{}", value.regIndex, value.version), [](const auto &argument) {
            return argument ? argument->key : "";
        });
    };
    // The unread value `reg` holds on the way in, with nothing after it but the evaluation of what sits above it.
    const auto evaluatedInto = [&](int32_t reg) -> std::optional<std::pair<int32_t, SSARef>> {
        for (int32_t pc = lo - 1; reg >= 0 && reg < 256 && pc >= 0 && pc > lo - 512; --pc) {
            const auto &instruction = instructions[pc];
            if (instruction.operation == LiftedOperation::NOP)
                continue;
            const auto defined = Writes(instruction);
            if ((static_cast<size_t>(pc) < function.inlineOrigin.size() && function.inlineOrigin[pc] >= 0) || defined.none() || JumpTarget(instruction))
                return std::nullopt;
            if (defined.test(static_cast<size_t>(reg))) {
                const auto made = cache.definitions.find(&instruction);
                // a function nothing reads is a local all of whose calls were inlined
                if (made == cache.definitions.end() || instruction.operation == LiftedOperation::NEWCLOSURE ||
                    instruction.operation == LiftedOperation::DUPCLOSURE)
                    return std::nullopt;
                const auto value = std::ranges::find(made->second, reg, &SSARef::regIndex);
                if (value == made->second.end() || taken(*value) || heldPast(reg))
                    return std::nullopt;
                const auto users = analyzed.users.find(*value);
                return users == analyzed.users.end() || users->second.empty() ? std::optional{std::pair{pc, *value}} : std::nullopt;
            }
            for (int32_t below = 0; below < reg; ++below)
                if (defined.test(static_cast<size_t>(below)))
                    return std::nullopt;
        }
        return std::nullopt;
    };
    // arguments evaluate into consecutive registers, so an unread one is found beside its neighbours'
    const auto besideNeighbours = [&](int32_t parameter) -> std::optional<std::pair<int32_t, SSARef>> {
        const auto registerOf = [&](int32_t other) {
            return bound[other] && bound[other]->operand.type == LiftedOperandType::Register ? static_cast<int32_t>(bound[other]->operand.value.reg) : -1;
        };
        for (int32_t above = parameter + 1; above < parameters; ++above)
            if (const int32_t reg = registerOf(above); reg >= 0)
                return evaluatedInto(reg - 1);
        for (int32_t below = parameter; below-- > 0;)
            if (const int32_t reg = registerOf(below); reg >= 0) {
                for (int32_t distance = parameter - below; distance > 0; --distance)
                    if (const auto evaluated = evaluatedInto(reg + distance))
                        return evaluated;
                return std::nullopt;
            }
        return std::nullopt;
    };
    // a parameter the callee only calls: a call recovered in its body names the function itself, not the register it came in
    const auto onlyCalled = [&](int32_t parameter) {
        bool calls = false;
        for (size_t a = 0; a < m; ++a) {
            if (!Fission::RegistersRead(*calleeBody[a]).test(static_cast<size_t>(parameter)))
                continue;
            if (matchOf[a] >= 0 || calleeBody[a]->operation != LiftedOperation::MOVE)
                return false;
            const int32_t copied = calleeBody[a]->operands[0].value.reg;
            size_t c = a + 1;
            while (c < m && !Fission::RegistersRead(*calleeBody[c]).test(static_cast<size_t>(copied)) &&
                   !Writes(*calleeBody[c]).test(static_cast<size_t>(copied)))
                ++c;
            if (c == m || BaseOperation(calleeBody[c]->operation) != LiftedOperation::CALL || calleeBody[c]->operands[0].value.reg != copied)
                return false;
            calls = true;
        }
        return calls;
    };
    int32_t scan = lo - 1;
    for (int32_t parameter = parameters; parameter-- > 0;) {
        // one only returned is unread too where the result is
        const bool returned = passed.contains(parameter), called = !bound[parameter] && !returned && onlyCalled(parameter);
        if (bound[parameter] || (!returned && !called && calleeReads(parameter)))
            continue;
        auto evaluated = besideNeighbours(parameter);
        if (!evaluated) {
            while (scan >= 0 && (instructions[scan].operation == LiftedOperation::NOP || std::ranges::contains(region.unread, scan)))
                --scan;
            if (scan >= 0 && !instructions[scan].operands.empty() && instructions[scan].operands[0].type == LiftedOperandType::Register)
                evaluated = evaluatedInto(instructions[scan].operands[0].value.reg);
        }
        if (evaluated) {
            const auto &[pc, value] = *evaluated;
            // worked out on one of the ways into the region only: what stands here is the caller's, past a call that left no body
            for (auto at = std::ranges::lower_bound(cache.blocks, pc + 1, {}, [](const BasicBlock *block) { return block->lpHead->instructionIndex; });
                 at != cache.blocks.end() && (*at)->lpHead->instructionIndex <= lo; ++at)
                if ((*at)->predecessors.size() > 1)
                    return std::nullopt;
            bound[parameter] = InlineArgument{std::format("r{}.{}", value.regIndex, value.version), Register(value.regIndex)};
            region.unread.push_back(pc);
            if (called)
                region.entered.push_back(&instructions[pc]);
        } else if (!returned && !called) {
            LiftedOperand nil{};
            nil.type = LiftedOperandType::ImmediateNil;
            bound[parameter] = InlineArgument{"nil", nil};
        }
    }
    const auto offered = [&](int32_t parameter, const InlineArgument &argument) {
        if (offers[parameter].size() < 4)
            offer(parameter, argument, false);
    };
    // a bound of a counted loop the compiler unrolled follows from how often the body repeats the loop's work
    for (const auto &[a, exit] : unrolled) {
        const auto writer = [&, a = a](int32_t slot) { return LastWriter(calleeBody, a, calleeBody[a]->operands[0].value.reg + slot); };
        const auto number = [&](int32_t slot) -> std::optional<double> {
            const auto load = writer(slot);
            const auto literal =
                load && calleeBody[*load]->operation == LiftedOperation::LOAD ? FoldLiteral(calleeBody[*load]->operands[1], callee->constants) : std::nullopt;
            return literal && literal->index() == 0 ? std::optional{std::get<double>(*literal)} : std::nullopt;
        };
        const auto limit = number(0), step = number(1), start = number(2);
        const auto missing = writer(limit ? 2 : 0);
        if (!step || !missing || limit.has_value() == start.has_value())
            continue;
        for (size_t each = a + 1; each < exit; ++each) {
            const bool skipped = std::ranges::any_of(std::views::iota(a + 1, each), [&](size_t jump) {
                const auto target = JumpTarget(*calleeBody[jump]);
                return target && *target > calleeBody[each]->instructionIndex;
            });
            if (skipped || !works(*calleeBody[each]))
                continue;
            const auto row = alike.begin() + static_cast<std::ptrdiff_t>(each * n);
            const auto times = static_cast<double>(std::count(row, row + static_cast<std::ptrdiff_t>(n), true));
            WorkBack(region, bound, calleeBuiltins, *missing, limit ? *limit - (times - 1) * *step : *start + (times - 1) * *step, offered);
        }
    }
    // a parameter read only by work the inliner folded (`r2 = radius * radius` became `0.64`): work it back from that constant
    const auto unbound = [&](int32_t parameter) { return !bound[parameter]; };
    for (size_t a = 0; !foldedBody && a < m && std::ranges::any_of(std::views::iota(0, parameters), unbound); ++a) {
        const auto &work = *calleeBody[a];
        if (matchOf[a] >= 0 || work.operands.size() < 2 || work.operands[0].type != LiftedOperandType::Register ||
            !Writes(work).test(work.operands[0].value.reg))
            continue;
        const auto held = foldedResult(a);
        if (!held)
            continue;
        // `parameter or K` is the argument, or K for want of one
        if (const auto literal = FoldLiteral(*held, callerConstants); literal && literal->index() == 0) {
            WorkBack(region, bound, calleeBuiltins, a, std::get<double>(*literal), offered);
        } else if (
            BaseOperation(work.operation) == LiftedOperation::OR && work.operands[1].value.reg < parameters && !bound[work.operands[1].value.reg] &&
            !written.contains(work.operands[1].value.reg)
        ) {
            const auto argument = argumentFrom(*held);
            if (!argument || argument->operand.type == LiftedOperandType::Register)
                continue;
            if (work.operands[2].type == LiftedOperandType::ImmediateConstant && OperandKey(work, 2, *callee) == argument->key)
                offered(work.operands[1].value.reg, *ArgumentOf(LuauConstant{}, callerConstants));
            offered(work.operands[1].value.reg, *argument);
        }
    }
    // a lone parameter the callee does nothing but test is a flag, which a call passes
    const bool flag =
        parameters == 1 && std::ranges::all_of(region.callee.instructions, [](const LiftedInstruction &instruction) {
            return !Fission::RegistersRead(instruction).test(0) || TestsTruth(instruction.operation) || instruction.operation == LiftedOperation::NOT;
        });
    // a parameter only tests the compiler settled read
    for (size_t a = 0; !foldedBody && a < m; ++a)
        for (size_t index = 0; index < calleeBody[a]->operands.size(); ++index)
            if (const auto &operand = calleeBody[a]->operands[index];
                operand.type == LiftedOperandType::Register && operand.value.reg < parameters && !bound[operand.value.reg] &&
                SSABuilder::GetRegisterAccess(*calleeBody[a], index) == AccessType::Read && calleeScan.firstWrite[operand.value.reg] >= a)
                for (const auto &argument : SettledArguments(region, a, operand.value.reg + 1 == parameters && !flag, loadedFor))
                    offer(operand.value.reg, argument, false);

    // one all of whose reads folded away was most likely left out
    for (int32_t parameter = 0; !foldedBody && parameter < parameters; ++parameter)
        if (!bound[parameter] && offers[parameter].empty() && !passed.contains(parameter))
            offer(parameter, *ArgumentOf(LuauConstant{}, callerConstants), false);

    std::vector<size_t> chosen(parameters, 0);
    for (int32_t tried = 0; tried < 16; ++tried) {
        auto arguments = bound;
        for (int32_t parameter = 0; parameter < parameters; ++parameter) {
            if (!arguments[parameter] && !offers[parameter].empty())
                arguments[parameter] = offers[parameter][chosen[parameter]];
            if (!foldedBody && !arguments[parameter] && !passed.contains(parameter))
                return std::nullopt;
        }
        if (auto recovery = ProveCall(region, arguments))
            return (cache.read || cache.folded) && LeftAsCall(map, state, source, arguments) ? std::nullopt : std::move(recovery);
        int32_t advanced = parameters;
        while (advanced-- > 0) {
            if (!bound[advanced] && ++chosen[advanced] < offers[advanced].size())
                break;
            chosen[advanced] = 0;
        }
        if (advanced < 0)
            return std::nullopt;
    }
    return std::nullopt;
}

// a region that fails is tried again at the shorter ends its jumps suggest, and those lead to the same ends along many ways
static std::optional<Recovery> RecoverRegion(
    const AnalyzedFunction &analyzed, RecoveryCache &cache, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map, RecoveryState &state,
    int32_t source, int32_t lo, int32_t hi, int32_t frame
) {
    struct Trial {
        RecoveryCache &cache;
        bool outer;
        ~Trial() {
            if (outer) {
                cache.trying = false;
                cache.refusedEnds.clear();
            }
        }
    } const trial{cache, !std::exchange(cache.trying, true)};
    if (cache.refusedEnds.contains(hi))
        return std::nullopt;
    auto recovery = TryRegion(analyzed, cache, chain, map, state, source, lo, hi, frame);
    if (!recovery)
        cache.refusedEnds.insert(hi);
    return recovery;
}

// Gives the locals the compiler typed the instructions `place` answers for theirs; one it answers nothing for is dropped.
static void MoveTypedLocals(DeserializedFunction &function, const std::function<std::optional<std::pair<int32_t, int32_t>>(int32_t, int32_t, int32_t)> &place) {
    if (function.typeinfo.empty())
        return;
    BinaryReader reader{function.typeinfo.data(), function.typeinfo.size()};
    const auto typeSize = reader.ReadVariableInteger32();
    const auto upvalues = reader.ReadVariableInteger32();
    const auto count = reader.ReadVariableInteger32();
    const size_t kept = static_cast<size_t>(typeSize) + upvalues;
    if (reader.HasFailed() || !reader.CanRead(kept))
        return;
    const auto *types = reader.GetCurrentReaderPosition();
    reader.AdvanceBy(kept);
    const auto write = [](std::vector<uint8_t> &to, uint32_t value) {
        for (; value > 127; value >>= 7)
            to.push_back(static_cast<uint8_t>((value & 127) | 128));
        to.push_back(static_cast<uint8_t>(value));
    };
    std::vector<uint8_t> locals;
    uint32_t placed = 0;
    for (uint32_t i = 0; i < count; ++i) {
        const auto type = reader.Read<uint8_t>();
        const auto reg = reader.Read<uint8_t>();
        const auto start = reader.ReadVariableInteger32();
        const auto length = reader.ReadVariableInteger32();
        if (reader.HasFailed())
            break;
        const auto range = place(static_cast<int32_t>(start), static_cast<int32_t>(start + length), reg);
        if (!range || range->first >= range->second)
            continue;
        locals.push_back(type);
        locals.push_back(reg);
        write(locals, static_cast<uint32_t>(range->first));
        write(locals, static_cast<uint32_t>(range->second - range->first));
        ++placed;
    }
    std::vector<uint8_t> encoded;
    write(encoded, typeSize);
    write(encoded, upvalues);
    write(encoded, placed);
    encoded.insert(encoded.end(), types, types + kept);
    encoded.insert(encoded.end(), locals.begin(), locals.end());
    function.typeinfo = std::move(encoded);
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
    const auto insideBody = [&](int32_t start, int32_t end) {
        return std::ranges::any_of(recoveries, [&](const Recovery &recovery) {
            return recovery.hi >= recovery.lo && start >= recovery.lo && end <= recovery.hi + 1;
        });
    };
    auto &locals = function.lpDeserialized->locvars;
    std::erase_if(locals, [&](const LuauLocalVar &local) { return insideBody(local.startpc, local.endpc); });
    auto &shifted = function.lpDeserialized->codeMovedTo;
    // so does a parameter, which starts where its argument is worked out
    const auto argumentOf = [&](int32_t start, int32_t end, int32_t reg) {
        const auto readsIt = [&](const LiftedInstruction &instruction) {
            return !Writes(instruction).test(static_cast<size_t>(reg)) &&
                   (Takes(instruction, reg) || std::ranges::any_of(instruction.operands, [&](const LiftedOperand &operand) {
                        return operand.type == LiftedOperandType::Register && operand.value.reg == reg;
                    }));
        };
        return std::ranges::any_of(recoveries, [&](const Recovery &recovery) {
            if (start >= recovery.lo || end <= recovery.lo || std::any_of(rebuilt.begin() + moved[start], rebuilt.begin() + moved[recovery.lo], readsIt))
                return false;
            // copying the result out of the frame still belongs to the body
            int32_t past = recovery.hi + 1;
            while (past < end && (instructions[past].operation == LiftedOperation::NOP || instructions[past].operation == LiftedOperation::MOVE) &&
                   !readsIt(rebuilt[moved[past]]))
                ++past;
            return end <= past;
        });
    };
    MoveTypedLocals(*function.lpDeserialized, [&](int32_t start, int32_t end, int32_t reg) -> std::optional<std::pair<int32_t, int32_t>> {
        for (auto *pc : {&start, &end})
            if (!shifted.empty())
                *pc = shifted[(std::min)(static_cast<size_t>(*pc), shifted.size() - 1)];
        if (start < 0 || end < start || end > size || insideBody(start, end) || argumentOf(start, end, reg))
            return std::nullopt;
        return std::pair{moved[start], moved[end]};
    });
    shifted.clear();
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
            absolute[at] = deserialized.LineAt(sourcePcs[at]).value_or(0);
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
    const auto &scan = CalleeScan(cache, lifted, state, map);
    const auto &body = scan.body;
    RecoveryState::Candidate candidate{source, body, {}, {}, {}, {}, {}, {}, {}, {}, false};
    // no local set again is a constant to the compiler
    std::bitset<256> constant, set;
    for (int32_t parameter = 0; parameter < callee->numparams; ++parameter)
        (scan.firstWrite[parameter] < body.size() ? set : constant).set(parameter);
    std::array<const LuauTable *, 256> built{};
    std::vector<size_t> workAt, knownTests;
    std::vector<bool> stays(body.size(), false);
    // per register, the work behind its value
    std::array<std::vector<size_t>, 256> behind;
    // per register, the foldable work whose value it holds, whichever way led here
    constexpr size_t kNone = std::numeric_limits<size_t>::max();
    std::array<size_t, 256> givenBy;
    givenBy.fill(kNone);
    boost::unordered_flat_set<int32_t> joins;
    for (const auto *instruction : body)
        if (const auto target = JumpTarget(*instruction))
            joins.insert(*target);
    for (size_t at = 0; at < body.size(); ++at) {
        const auto *instruction = body[at];
        if (joins.contains(instruction->instructionIndex))
            givenBy.fill(kNone);
        const bool tests = Tests(instruction->operation);
        bool known =
            tests || (Evaluates(instruction->operation) && !instruction->operands.empty() && instruction->operands[0].type == LiftedOperandType::Register);
        for (size_t index = tests ? 0 : 1; known && index < instruction->operands.size(); ++index)
            known = instruction->operands[index].type != LiftedOperandType::Register || constant.test(instruction->operands[index].value.reg);
        if (instruction->operation == LiftedOperation::CONCAT)
            known = std::ranges::all_of(std::views::iota(instruction->operands[1].value.reg + 0, instruction->operands[2].value.reg + 1), [&](int32_t reg) {
                return constant.test(static_cast<size_t>(reg));
            });
        if (tests && known)
            knownTests.push_back(at);
        std::vector<size_t> needs;
        if (known || instruction->operation == LiftedOperation::MOVE) {
            const auto read = Fission::RegistersRead(*instruction);
            for (size_t reg = 0; reg < behind.size(); ++reg)
                if (read.test(reg))
                    needs.insert(needs.end(), behind[reg].begin(), behind[reg].end());
        }
        size_t given = instruction->operation == LiftedOperation::MOVE ? givenBy[instruction->operands[1].value.reg] : kNone;
        if (Works(*instruction)) {
            auto &fed = candidate.fed.emplace_back();
            if (BaseOperation(instruction->operation) == LiftedOperation::CALL) {
                const int32_t base = instruction->operands[0].value.reg;
                // constants go into the text a call formats, and the arguments after them move up
                for (int32_t reg = scan.texts[at] ? 256 : base + 1; reg < 256 && Takes(*instruction, reg); ++reg)
                    if (givenBy[reg] != kNone)
                        fed.push_back({reg - base, givenBy[reg]});
            } else
                for (size_t index = 0; index < instruction->operands.size(); ++index)
                    if (instruction->operands[index].type == LiftedOperandType::Register &&
                        SSABuilder::GetRegisterAccess(*instruction, index) == AccessType::Read && givenBy[instruction->operands[index].value.reg] != kNone)
                        fed.push_back({static_cast<int32_t>(index), givenBy[instruction->operands[index].value.reg]});
            if (known && !tests)
                given = candidate.work.size();
            candidate.needs.push_back(known ? needs : std::vector<size_t>{});
            needs.assign(1, candidate.work.size());
            workAt.push_back(at);
            candidate.work.push_back(instruction);
            candidate.literals.push_back(LiteralIds(*instruction, *callee, state));
            const auto *table = instruction->operation == LiftedOperation::SETTABLEKS ? built[instruction->operands[1].value.reg] : nullptr;
            const bool held = table && constant.test(instruction->operands[0].value.reg) && TemplateField(*table, *instruction, callee->constants) == -1;
            const bool chosen = Chooses(instruction->operation) && constant.test(instruction->operands[1].value.reg);
            candidate.foldable.push_back(known || held || chosen || instruction->operation == LiftedOperation::SETUPVAL);
            stays[at] = !candidate.foldable.back();
        }
        const auto written = Writes(*instruction);
        for (size_t reg = 0; reg < built.size(); ++reg)
            if (written.test(reg)) {
                built[reg] = TemplateOf(*instruction, callee->constants);
                behind[reg] = needs;
                givenBy[reg] = given;
            }
        constant &= ~written;
        if (known && !tests && !set.test(instruction->operands[0].value.reg))
            constant.set(instruction->operands[0].value.reg);
    }
    // a test shows, or goes one way or the other; past the first few each arm can be missing on its own
    constexpr size_t kMostTests = 3;
    std::vector<bool> loose(body.size(), false);
    for (const size_t test : knownTests | std::views::drop(kMostTests))
        for (const int8_t way : {int8_t{0}, int8_t{1}}) {
            std::vector<int8_t> taken(body.size(), -1);
            taken[test] = way;
            const auto runs = RunsGiven(body, taken);
            for (size_t each = 0; each < body.size(); ++each)
                loose[each] = loose[each] || !runs[each];
        }
    for (const size_t at : workAt)
        candidate.loose.push_back(loose[at]);
    candidate.ways.emplace_back(workAt.size(), false);
    size_t ways = 1;
    for (size_t test = 0; test < (std::min)(knownTests.size(), kMostTests); ++test)
        ways *= 3;
    for (size_t way = 0; way < ways; ++way) {
        std::vector<int8_t> taken(body.size(), -1);
        for (size_t test = 0, rest = way; rest > 0; ++test, rest /= 3)
            taken[knownTests[test]] = static_cast<int8_t>(rest % 3) - 1;
        const auto runs = RunsGiven(body, taken);
        std::vector<bool> dropped;
        for (const size_t at : workAt)
            dropped.push_back(!runs[at]);
        if (!std::ranges::contains(candidate.ways, dropped))
            candidate.ways.push_back(std::move(dropped));
    }
    // whatever is ahead of the first operation bound to stay can fold away under constant arguments, as can the first two
    const auto opens = RunsGiven(body, std::vector<int8_t>(body.size(), -1), stays);
    for (size_t at = 0; at < body.size(); ++at)
        if (at < 3 || opens[at])
            candidate.opening.push_back(at);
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
    // where the operations that can stand for each other are
    std::array<std::vector<int32_t>, 256> positions;
    // regions that did not recover, by callee
    mutable boost::unordered_flat_set<std::tuple<int32_t, int32_t, int32_t>> tried = {};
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
        for (size_t at = 0; at < instructions.size(); ++at) {
            literals[at] = LiteralIds(instructions[at], *function.lpDeserialized, state);
            // past the first constants of a function, an operand is loaded ahead of the operation
            for (size_t operand = 0; operand < literals[at].size(); ++operand)
                if (const auto &read = instructions[at].operands[operand]; literals[at][operand] < 0 && read.type == LiftedOperandType::Register)
                    if (const auto *load = analyzed.GetDefinition(read); load && load->operation == LiftedOperation::LOAD && load->operands.size() > 1)
                        literals[at][operand] = LiteralIds(*load, *function.lpDeserialized, state)[1];
            positions[static_cast<uint8_t>(InlineClass(instructions[at].operation))].push_back(static_cast<int32_t>(at));
        }
    }

    // as the alignment pairs them: the same operation or the negated test of a guard, with equal literals where both have one
    bool Aligns(const RecoveryState::Candidate &candidate, size_t index, int32_t at) const {
        const auto &instructions = analyzed.lpLiftedFunction->instructions;
        const auto &work = *candidate.work[index];
        if (InlineClass(work.operation) != InlineClass(instructions[at].operation))
            return false;
        const auto calleeOperation = BaseOperation(work.operation), bodyOperation = BaseOperation(instructions[at].operation);
        if (!(InlinesAs(calleeOperation, bodyOperation) || NegatedTest(calleeOperation) == bodyOperation) ||
            AlignedOperands(work) != AlignedOperands(instructions[at]))
            return false;
        for (size_t operand = 0; operand < work.operands.size(); ++operand)
            if (work.operands[operand].type == LiftedOperandType::ImmediateConstant && candidate.literals[index][operand] >= 0 &&
                candidate.literals[index][operand] != literals[at][operand])
                return false;
        return true;
    }

    // whether the instruction at `at` finds a constant wherever the work that made the value for the candidate's own folded away
    bool
    FedConstants(const RecoveryState::Candidate &candidate, size_t work, const std::vector<bool> &shown, const std::vector<bool> &dropped, int32_t at) const {
        const auto &instructions = analyzed.lpLiftedFunction->instructions;
        const auto &reader = instructions[at];
        const bool calls = BaseOperation(reader.operation) == LiftedOperation::CALL;
        return std::ranges::all_of(candidate.fed[work], [&](const auto &input) {
            if (shown[input.by] || dropped[input.by] || candidate.loose[input.by])
                return true;
            if (!calls && reader.operands[input.where].type != LiftedOperandType::Register)
                return true;
            const int32_t reg = calls ? reader.operands[0].value.reg + input.where : reader.operands[input.where].value.reg;
            constexpr int32_t kFarthest = 64;
            for (int32_t writer = at - 1; writer >= 0 && at - writer <= kFarthest; --writer)
                if (Writes(instructions[writer]).test(static_cast<size_t>(reg)))
                    return instructions[writer].operation == LiftedOperation::LOAD || instructions[writer].operation == LiftedOperation::LOADNJUMP;
            return true;
        });
    }

    struct Extent {
        // the last instruction it takes to show the work, and the load behind it of a constant or variable the candidate can return, or the
        // same
        int32_t work, result;
    };

    // how far the candidate's work shows in order from `from` on, none when it does not show by `limit`
    std::optional<Extent> Covers(const RecoveryState::Candidate &candidate, int32_t from, int32_t limit, const std::vector<bool> &dropped) const {
        const auto &instructions = analyzed.lpLiftedFunction->instructions;
        std::vector<bool> shown(candidate.work.size(), false);
        // work that may be gone only needs aligning when present
        const auto optional = [&](size_t index) {
            return dropped[index] || candidate.loose[index] ||
                   (candidate.foldable[index] && std::ranges::none_of(candidate.needs[index], [&](size_t need) { return shown[need]; }));
        };
        size_t next = 0;
        int32_t covered = from;
        // the region opens with the callee's work
        std::optional<int32_t> last;
        while (covered <= limit && next < candidate.work.size()) {
            if (!dropped[next] && Aligns(candidate, next, covered) && FedConstants(candidate, next, shown, dropped, covered)) {
                shown[next] = true;
                last = covered;
                ++next, ++covered;
            } else if (!WorksAlone(instructions[covered]) && !IsFastCall(instructions[covered].operation)) {
                ++covered;
            } else if (optional(next)) {
                ++next;
            } else {
                const auto &alike = positions[static_cast<uint8_t>(InlineClass(candidate.work[next]->operation))];
                const auto at = std::ranges::upper_bound(alike, covered);
                if (!last || at == alike.end() || *at > limit)
                    return std::nullopt;
                covered = *at;
            }
        }
        while (next < candidate.work.size() && optional(next))
            ++next;
        if (!last || next < candidate.work.size())
            return std::nullopt;
        int32_t result = *last;
        bool variable = false;
        if (const auto *leave = candidate.body.back(); leave->operation == LiftedOperation::RETURN && leave->operands[1].value.imm.n != 1) {
            ++result;
            while (result < limit && instructions[result].operation == LiftedOperation::NOP)
                ++result;
            const auto made =
                std::find_if(candidate.body.rbegin() + 1, candidate.body.rend(), [](const auto *step) { return step->operation != LiftedOperation::NOP; });
            variable = made != candidate.body.rend() && (*made)->operation == LiftedOperation::GETUPVAL;
        }
        const bool loads = result <= limit && (instructions[result].operation == LiftedOperation::LOAD ||
                                               (variable && instructions[result].operation == LiftedOperation::GETUPVAL));
        return Extent{*last, loads ? result : *last};
    }

    // whether [lo, hi] holds no more of any operation than the candidate has, as a body must unless a loop of it was unrolled
    bool HoldsOnly(const RecoveryState::Candidate &candidate, int32_t lo, int32_t hi) const {
        const auto &function = *analyzed.lpLiftedFunction;
        std::array<int32_t, 256> left{};
        for (const auto *work : candidate.work) {
            if (work->operation == LiftedOperation::FORNPREP)
                return true;
            ++left[static_cast<uint8_t>(InlineClass(work->operation))];
        }
        for (int32_t pc = lo; pc <= hi; ++pc) {
            const auto &instruction = function.instructions[pc];
            const bool rebuilt = static_cast<size_t>(pc) < function.recoveredCallAt.size() && function.recoveredCallAt[pc] >= 0;
            if (WorksAlone(instruction) && !rebuilt && left[static_cast<uint8_t>(InlineClass(instruction.operation))]-- == 0)
                return false;
        }
        return true;
    }

    // whether [lo, hi] holds enough operations like the candidate's work for any alignment of them to be evidence
    bool MayShow(const RecoveryState::Candidate &candidate, int32_t lo, int32_t hi) const {
        std::array<int32_t, 256> held{};
        for (int32_t pc = lo; pc <= hi; ++pc)
            ++held[static_cast<uint8_t>(InlineClass(analyzed.lpLiftedFunction->instructions[pc].operation))];
        Evidence most;
        for (const auto *work : candidate.work)
            most.Add(work->operation, held[static_cast<uint8_t>(InlineClass(work->operation))]-- > 0);
        return most.Suffices(candidate.read);
    }

    // the first region opening in [start, lo] and ending by `ceiling` that shows all the candidate's work in order and recovers
    std::optional<Recovery> Recover(const RecoveryState::Candidate &candidate, int32_t start, int32_t lo, int32_t ceiling) const {
        const auto &instructions = analyzed.lpLiftedFunction->instructions;
        const auto size = static_cast<int32_t>(instructions.size());
        // a function that reads like one used elsewhere is as likely written twice
        if (candidate.read && std::ranges::equal(
                                  instructions, map.lifted.find(map.sources[candidate.source].function)->second->instructions, {},
                                  &LiftedInstruction::operation, &LiftedInstruction::operation
                              ))
            return std::nullopt;
        for (int32_t from = start; from <= lo; ++from) {
            const int32_t limit = (std::min)({size - 1, ceiling, from + 4 * static_cast<int32_t>(candidate.body.size()) + 16});
            // all the work first, then without what a constant argument may have left out
            int32_t shown = -1;
            for (const auto &dropped : candidate.ways) {
                const auto extent = Covers(candidate, from, limit, dropped);
                if (!extent || extent->work == shown || !HoldsOnly(candidate, from, extent->work))
                    continue;
                shown = extent->work;
                auto ends = ClosedEnds(instructions, incoming, from, (std::max)(lo, shown), limit);
                if (extent->result > shown)
                    if (const auto whole = ClosedEnds(instructions, incoming, from, (std::max)(lo, extent->result), limit); !whole.empty())
                        ends.insert(ends.begin(), whole.front());
                for (const int32_t hi : ends) {
                    if (!MayShow(candidate, from, hi) || !tried.emplace(candidate.source, from, hi).second)
                        continue;
                    cache.read = candidate.read;
                    const RejoinedExits rejoined(analyzed.lpLiftedFunction->instructions, from, hi);
                    if (auto recovery = RecoverRegion(analyzed, cache, chain, map, state, candidate.source, from, hi, frame))
                        return recovery;
                }
            }
        }
        return std::nullopt;
    }
};

// the operations an inlined body can open with
static void ForEachOpening(const RecoveryState::Candidate &candidate, const std::function<void(LiftedOperation)> &visit) {
    for (const size_t at : candidate.opening) {
        const auto *instruction = candidate.body[at];
        for (const auto operation :
             {instruction->operation, LiftedOperation::MOVE, LiftedOperation::GETTABLEN, LiftedOperation::GETTABLEKS, LiftedOperation::SETTABLEN,
              LiftedOperation::SETTABLEKS, LiftedOperation::JUMPXEQK, LiftedOperation::DUPCLOSURE, LiftedOperation::FASTCALL2K})
            if (InlinesAs(instruction->operation, operation))
                visit(operation);
        // `if c then return end` inlined jumps out of the body on `c`
        if (const auto negated = NegatedTest(BaseOperation(instruction->operation)))
            visit(*negated);
    }
}

// Without line info no instruction names its callee: a body is found by aligning each dead callee in scope against the code at
// every place one of its first operations appears.
static void InferRecoveries(
    AnalyzedFunction &analyzed, std::span<const LiftedFunction *const> chain, const InlineSourceMap &map, RecoveryState &state,
    std::vector<Recovery> &recoveries
) {
    // unoptimized code inlines nothing, nor does code compiled below O2
    if (map.singleResultBuiltinsSpread)
        return;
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
        const auto callees = state.localCallees.find(owner);
        if (callees == state.localCallees.end() || callees->second.empty())
            continue;
        auto &index = state.candidates[owner];
        if (index.generation != state.generation) {
            index = {state.generation, {}, {}};
            for (const auto &[callee, read] : callees->second) {
                const auto source = state.sourceOf.find(callee);
                if (source == state.sourceOf.end())
                    continue;
                auto candidate = AlignmentCandidate(cache(), *map.lifted.find(callee)->second, source->second, state, map);
                // the compiler inlines nothing that comes to more than some 75 operations, and most of a function read elsewhere must show
                constexpr size_t kMostInlined = 150;
                if (!candidate || (read && candidate->work.size() > kMostInlined))
                    continue;
                candidate->read = read;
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
        const uint8_t reg = load.operands[0].value.reg;
        const auto users = analyzed.users.find(SSARef{reg, load.operands[0].ssaVersion});
        // a local set before is one the load sets again: the value was read more than once, copied out, or never read
        const bool setBefore =
            reg < function.lpDeserialized->numparams || std::ranges::any_of(
                                                            analyzed.definitionMap,
                                                            [&](const auto &entry) {
                                                                const auto &[ref, definition] = entry;
                                                                if (ref.regIndex != reg || !definition || definition->operation == LiftedOperation::PHI ||
                                                                    definition->instructionIndex >= load.instructionIndex)
                                                                    return false;
                                                                const auto readers = analyzed.users.find(ref);
                                                                return readers == analyzed.users.end() || readers->second.size() != 1 ||
                                                                       readers->second.front()->operation == LiftedOperation::MOVE;
                                                            }
                                                        );
        return !setBefore && lastWrite[reg] == load.instructionIndex &&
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
        Fission::CheckDecompileDeadline();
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

// Keeps the recoveries that stand beside each other and beside the captures nested functions asked for, and gives each the closure and the
// constants its call needs.
static void CommitRecoveries(
    LiftedFunction &function, std::span<const LiftedFunction *const> chain, std::vector<Recovery> insertions, const InlineSourceMap &map,
    RecoveryState &state, std::vector<Recovery> &recoveries
) {
    std::ranges::stable_sort(recoveries, {}, &Recovery::lo);
    int32_t end = -1;
    std::erase_if(recoveries, [&](const Recovery &recovery) {
        const bool overlaps = recovery.lo <= end;
        end = overlaps ? end : recovery.hi;
        return overlaps;
    });
    // creations a capture or a call still needs in place
    std::vector<int32_t> creations;
    for (const auto &insertion : insertions) {
        creations.push_back(insertion.lo - 1);
        const auto &capture = insertion.code.front();
        const int32_t reg = capture.operands[1].value.reg;
        if (capture.operands[0].value.imm.n != LCT_UPVAL)
            for (int32_t pc = 0; pc < insertion.lo; ++pc)
                if (const auto &creation = function.instructions[pc];
                    (creation.operation == LiftedOperation::NEWCLOSURE || creation.operation == LiftedOperation::DUPCLOSURE) &&
                    creation.operands[0].value.reg == reg && !Disturbed(function, pc, insertion.lo, reg, false, state))
                    creations.push_back(pc);
    }
    for (const auto &recovery : recoveries)
        if (const auto creation = CreationHeld(function, map.sources[recovery.source].function, recovery.lo, state))
            creations.push_back(*creation);
    std::ranges::sort(creations);
    std::erase_if(recoveries, [&](const Recovery &recovery) {
        const auto at = std::ranges::lower_bound(creations, recovery.lo);
        return at != creations.end() && *at <= recovery.hi;
    });

    std::vector<Recovery> kept;
    for (auto &recovery : recoveries) {
        const auto *callee = map.sources[recovery.source].function;
        if (!EnsureClosure(chain, callee, recovery.lo, state, map, false))
            continue;
        const auto closure = EnsureClosure(chain, callee, recovery.lo, state, map, true);
        if (closure->upvalue)
            recovery.code.front().operands[1] = Integer(closure->index);
        auto &constants = function.lpDeserialized->constants;
        for (const auto &[at, constant] : recovery.constants) {
            recovery.code[at].operands[1].value.imm.k = static_cast<int32_t>(constants.size());
            constants.push_back(constant);
        }
        kept.push_back(std::move(recovery));
    }
    std::ranges::move(insertions, std::back_inserter(kept));
    // a capture belongs to the creation just before it, so it goes ahead of a call that starts there
    std::ranges::stable_sort(kept, [](const Recovery &a, const Recovery &b) { return a.lo != b.lo ? a.lo < b.lo : a.hi < a.lo && b.hi >= b.lo; });
    recoveries = std::move(kept);
}

// Whether the instruction belongs to a body still inlined into the function.
static bool StandsInBody(const LiftedFunction &function, size_t pc) { return pc < function.inlineOrigin.size() && function.inlineOrigin[pc] >= 0; }

// How many calls of `callee` were rebuilt in the function's own code.
static int32_t RebuiltCalls(const LiftedFunction &function, int32_t callee) {
    int32_t count = 0;
    for (size_t pc = 0; pc < function.recoveredCallAt.size(); ++pc)
        if (const int32_t call = function.recoveredCallAt[pc]; call >= 0 && function.recoveredCalls[call] == callee && !StandsInBody(function, pc) &&
                                                               BaseOperation(function.instructions[pc].operation) == LiftedOperation::CALL)
            ++count;
    return count;
}

static const RecoveryState::Calls &CallsOf(const InlineSourceMap &map, RecoveryState &state, int32_t source) {
    const auto [entry, fresh] = state.calls.try_emplace(source);
    auto &calls = entry->second;
    const auto lifted = fresh ? map.lifted.find(map.sources[source].function) : map.lifted.end();
    if (lifted == map.lifted.end())
        return calls;
    // registers holding a parameter, and those holding which upvalue
    std::bitset<256> passed, captured;
    std::array<int32_t, 256> upvalues{};
    for (const auto &instruction : lifted->second->instructions) {
        if (instruction.operation == LiftedOperation::NOP || instruction.operands.empty())
            continue;
        const int32_t reg = instruction.operands[0].value.reg;
        const bool nested = StandsInBody(*lifted->second, static_cast<size_t>(&instruction - lifted->second->instructions.data()));
        if (!nested && BaseOperation(instruction.operation) == LiftedOperation::CALL) {
            const auto callee = captured.test(static_cast<size_t>(reg)) ? CalleeCaptured(map, state, source, upvalues[reg]) : CapturedCallee{};
            calls.unknown = calls.unknown || passed.test(static_cast<size_t>(reg)) || callee.parameter;
            if (callee.source >= 0 && !std::ranges::contains(calls.known, callee.source))
                calls.known.push_back(callee.source);
        }
        const auto kept = ~Writes(instruction);
        passed &= kept, captured &= kept;
        if (instruction.operation == LiftedOperation::GETUPVAL)
            captured.set(static_cast<size_t>(reg)), upvalues[reg] = instruction.operands[1].value.imm.n;
        else if (instruction.operation == LiftedOperation::MOVE && instruction.operands[1].value.reg < map.sources[source].function->numparams)
            passed.set(static_cast<size_t>(reg));
    }
    return calls;
}

// Whether the function at `source` calls the one at `callee`, or one passed to it or to a function around it, which can be any.
static bool MayCall(const InlineSourceMap &map, RecoveryState &state, int32_t source, int32_t callee) {
    const auto &calls = CallsOf(map, state, source);
    return calls.unknown || std::ranges::contains(calls.known, callee);
}

static bool RecoverFunction(AnalyzedFunction &analyzed, std::vector<const LiftedFunction *> &chain, const InlineSourceMap &map, RecoveryState &state) {
    auto &function = *analyzed.lpLiftedFunction;
    chain.push_back(&function);
    if (!map.hasLineInfo) {
        state.localCallees[&function] = LocalCallees(analyzed, map, state);
        state.foldingCallees[&function] = FoldingCallees(analyzed, map, state);
    } else if (state.asCompiled) {
        const auto callees = LocalCallees(analyzed, map, state);
        for (const auto &inner : analyzed.innerFunctions)
            inner.lpLiftedFunction->onlyInlined = std::ranges::contains(callees, std::pair{std::as_const(inner.lpLiftedFunction->lpDeserialized), false});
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
    const auto surelyEncloses = [&](int32_t outer, int32_t inner) {
        if (const auto lifted = map.lifted.find(map.sources[outer].function); lifted != map.lifted.end() && RebuiltCalls(*lifted->second, inner) > 0)
            return true;
        for (int32_t at = map.sources[inner].parent, steps = 0; at >= 0 && steps <= static_cast<int32_t>(map.sources.size()); at = map.sources[at].parent, ++steps)
            if (at == outer)
                return true;
        return false;
    };
    const auto encloses = [&](int32_t outer, int32_t inner) { return outer != inner && (surelyEncloses(outer, inner) || MayCall(map, state, outer, inner)); };
    // or holds a body of it, which can be one its own callee makes
    const auto holds = [&](int32_t outer, int32_t inner) {
        const auto lifted = map.lifted.find(map.sources[outer].function);
        return encloses(outer, inner) || (lifted != map.lifted.end() && std::ranges::contains(lifted->second->inlineOrigin, inner));
    };
    // the body around the one each run of instructions is, going by the bodies still open where it starts, and by those that go on after it
    std::vector<int32_t> openedBefore(static_cast<size_t>(size), -1), goesOn = openedBefore;
    std::vector<int32_t> open;
    const auto nest = [&](int32_t pc, std::vector<int32_t> &around) {
        const int32_t source = initial[pc];
        if (source < 0 && function.instructions[pc].operation == LiftedOperation::NOP)
            return;
        while (!open.empty() && open.back() != source && (source < 0 || !holds(open.back(), source)))
            open.pop_back();
        if (source >= 0 && (open.empty() || open.back() != source))
            open.push_back(source);
        around[static_cast<size_t>(pc)] = open.size() > 1 ? open[open.size() - 2] : -1;
    };
    for (int32_t pc = 0; pc < size; ++pc)
        nest(pc, openedBefore);
    open.clear();
    for (int32_t pc = size; pc-- > 0;)
        nest(pc, goesOn);
    // the rest of a region whose recovery stopped short: another body of the same callee, or the caller's trailing work
    bool rest = false;
    int32_t restEnclosing = -1;
    std::optional<RecoveryCache> cache;
    // where the jumps of each body lead
    std::optional<boost::unordered_flat_set<std::pair<int32_t, int32_t>>> jumpedInto;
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
                const auto lifted = map.lifted.find(span.function);
                if (lifted == map.lifted.end() || (RebuiltCalls(*lifted->second, inner) == 0 && !MayCall(map, state, source, inner)))
                    continue;
                // a body that never calls the rebuilt call's function but calls what it was given got this one, which does
                const auto given = [&](int32_t around) {
                    if (around < 0 || around == source || !CallsOf(map, state, around).unknown || surelyEncloses(around, inner) ||
                        std::ranges::contains(CallsOf(map, state, around).known, inner))
                        return false;
                    const auto &known = CallsOf(map, state, source).known;
                    return std::ranges::contains(known, inner) || RebuiltCalls(*lifted->second, inner) > 0;
                };
                if (!(lifted->second->onlyInlined && LeavesNoLine(*lifted->second, source, map)) && !given(origin[pc]) &&
                    (!lexicallyInside || !(span.lastLine < span.firstLine || (span.lastLine == span.firstLine && !span.oneLine))))
                    continue;
                const auto work = static_cast<int32_t>(std::ranges::count_if(lifted->second->instructions, [](const LiftedInstruction &instruction) {
                    return instruction.operation != LiftedOperation::NOP;
                }));
                const int32_t limit = (std::min)(size - 1, pc + 4 * work + 16);
                for (int32_t hi = pc; hi <= limit; ++hi) {
                    if (function.instructions[hi].operation == LiftedOperation::RETURN)
                        break;
                    if (auto recovery = RecoverRegion(analyzed, built, chain, map, state, source, pc, hi, frame)) {
                        // the body around the call, if any, is one that calls it
                        const int32_t around = origin[pc];
                        if ((around >= 0 && !encloses(around, source)) ||
                            std::ranges::any_of(std::views::iota(pc, recovery->hi + 1), [&](int32_t at) { return at < size && origin[at] != around; }))
                            break;
                        recovery->enclosing = around;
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
        // a local of the caller that opens in it and stays holds the value of one call: what follows is the next one's body; the body's
        // own are recorded here too
        if (function.lpDeserialized)
            for (const auto &local : function.lpDeserialized->locvars)
                if (local.startpc > pc && local.startpc <= hi && local.endpc > hi + 1 && !local.varname.empty() &&
                    std::ranges::none_of(map.sources[origin[pc]].function->locvars, [&](const LuauLocalVar &own) { return own.varname == local.varname; }))
                    hi = local.startpc - 1;
        // a call rebuilt inside it above is part of the body from the next round on
        if (std::any_of(prepassed.begin() + pc, prepassed.begin() + hi + 1, std::identity{})) {
            pc = hi + 1;
            continue;
        }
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
                // constant arguments fold away a value computed or chosen from them
                if (Works(calleeInstructions[at]) && operation != LiftedOperation::GETIMPORT && !Evaluates(operation) && !JumpTarget(calleeInstructions[at]))
                    return false;
            }
            return true;
        };
        const auto firstLine = [&] {
            const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
            if (lifted != map.lifted.end())
                for (size_t at = 0; at < lifted->second->instructions.size() && at < lifted->second->inlineLine.size(); ++at)
                    if (const auto operation = lifted->second->instructions[at].operation;
                        operation != LiftedOperation::NOP && operation != LiftedOperation::PREPVARARGS)
                        return lifted->second->inlineLine[at];
            return -1;
        };
        // past its own first line, a run that an earlier part of its body jumps into goes on with that body
        const auto goesOnHere = [&] {
            if (!jumpedInto) {
                jumpedInto.emplace();
                for (int32_t at = 0; at < size; ++at)
                    if (auto target = initial[at] < 0 ? std::nullopt : JumpTarget(function.instructions[at]); target && *target > at) {
                        while (*target < size && function.instructions[*target].operation == LiftedOperation::NOP)
                            ++*target;
                        jumpedInto->emplace(*target, initial[at]);
                    }
            }
            const int32_t first = firstLine();
            return first >= 0 && static_cast<size_t>(pc) < function.inlineLine.size() && function.inlineLine[pc] > first &&
                   jumpedInto->contains({pc, origin[pc]});
        };
        // a body split by one inlined into it is a fragment; it recovers once the nested call is rebuilt and rejoins it
        const auto splitBy = [&](const auto &nested) {
            return !rest &&
                   ((neighbours[0] >= 0 && neighbours[0] != origin[pc] && nested(origin[pc], neighbours[0]) && (opensWithCall(origin[pc]) || goesOnHere())) ||
                    (neighbours[1] >= 0 && neighbours[1] != origin[pc] && nested(origin[pc], neighbours[1])));
        };
        if (splitBy(surelyEncloses)) {
            pc = hi + 1;
            continue;
        }
        // a constant argument folds the head away, so any of the callee's work can come first
        const auto calleeWork = [&](int32_t at) {
            const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
            const auto operation = function.instructions[at].operation;
            return lifted != map.lifted.end() && at <= pc + 8 + static_cast<int32_t>(lifted->second->instructions.size()) &&
                   (operation == LiftedOperation::LOAD || std::ranges::any_of(lifted->second->instructions, [&](const LiftedInstruction &instruction) {
                        return (Works(instruction) || instruction.operation == LiftedOperation::GETUPVAL) && InlinesAs(instruction.operation, operation);
                    }));
        };
        auto &built = cache ? *cache : cache.emplace(BuildRecoveryCache(analyzed));
        std::optional<Recovery> recovery;
        // where another body of the run begins
        std::optional<int32_t> cut;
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
                        // the jump closing the caller's `if` arm stands between the bodies of its two arms
                        if (recovery && std::all_of(function.instructions.begin() + recovery->hi + 1, function.instructions.begin() + at, [](const auto &between) {
                                return between.operation == LiftedOperation::JUMP || between.operation == LiftedOperation::NOP;
                            }))
                            cut = at;
                        break;
                    }
                }
            }
        // the caller's own work between two bodies on one line (`f(x) * 10 + f(1)`) keeps the last body's line; the next body starts
        // where the lines fall back to the callee's first one, or close by with any of the callee's work
        // a text on the line where the callee makes the one it returns is one it folded
        const auto foldedText = [&](int32_t at) {
            const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
            if (lifted == map.lifted.end() || function.instructions[at].operation != LiftedOperation::LOAD ||
                !TextOf(function.instructions[at].operands[1], function.lpDeserialized->constants))
                return false;
            const auto &scan = CalleeScan(built, *lifted->second, state, map);
            return std::ranges::any_of(ReturnedTexts(scan), [&](size_t made) {
                return lifted->second->inlineLine[static_cast<size_t>(scan.body[made]->instructionIndex)] == function.inlineLine[at];
            });
        };
        // a body cut short by a constant argument reads on into the next one: a small callee's is found by its end
        const auto recoverFrom = [&](int32_t from) {
            auto found = RecoverRegion(analyzed, built, chain, map, state, origin[pc], from, hi, frame);
            const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
            if (found || lifted == map.lifted.end())
                return found;
            if (const auto length = static_cast<int32_t>(lifted->second->instructions.size()); length <= 16) {
                for (int32_t end = (std::min)(hi - 1, from + length); !found && end > from; --end)
                    found = RecoverRegion(analyzed, built, chain, map, state, origin[pc], from, end, frame);
                if (!found && foldedText(from))
                    found = RecoverRegion(analyzed, built, chain, map, state, origin[pc], from, from, frame);
                return found;
            }
            // a larger one's by the last of the calls it makes
            const auto isCall = [](const LiftedInstruction &instruction) { return BaseOperation(instruction.operation) == LiftedOperation::CALL; };
            const auto calls = std::ranges::count_if(lifted->second->instructions, isCall);
            const auto first = function.instructions.begin() + from, last = function.instructions.begin() + hi;
            std::vector<int32_t> ends;
            for (auto at = std::find_if(first, last, isCall); at != last && std::ssize(ends) < calls; at = std::find_if(at + 1, last, isCall))
                ends.push_back(static_cast<int32_t>(at - function.instructions.begin()));
            // work on constants folds away, calls and all
            for (size_t tried = 0; !found && tried < 4 && tried < ends.size(); ++tried)
                found = RecoverRegion(analyzed, built, chain, map, state, origin[pc], from, ends[ends.size() - 1 - tried], frame);
            // or it folded into one constant, and the rest is work of the caller's on that line
            if (!found && function.instructions[from].operation == LiftedOperation::LOAD)
                found = RecoverRegion(analyzed, built, chain, map, state, origin[pc], from, from, frame);
            return found;
        };
        // a shortcut alone is the caller's: it carries the line of its argument
        const auto showsWork = [&](const Recovery &found) {
            return std::any_of(
                function.instructions.begin() + found.lo, function.instructions.begin() + found.hi + 1,
                [](const LiftedInstruction &instruction) { return Works(instruction) && !IsFastCall(instruction.operation); }
            );
        };
        if (const auto &lines = function.inlineLine; rest)
            for (int32_t next = pc, first = firstLine(); next <= hi && next < static_cast<int32_t>(lines.size()); ++next) {
                if (!calleeWork(next) && (first < 0 || next == pc || lines[next] != first || lines[next - 1] <= first))
                    continue;
                // the caller's own constants trail there too
                if ((recovery = recoverFrom(next)) && (showsWork(*recovery) || foldedText(recovery->lo))) {
                    std::fill(function.inlineOrigin.begin() + pc, function.inlineOrigin.begin() + next, restEnclosing);
                    pc = next;
                    break;
                }
                recovery.reset();
            }
        if (!recovery && !rest)
            recovery = recoverFrom(pc);
        // the constant another call of the callee folded into, and what the body around both makes of it, can lead the run
        const int32_t lead = pc;
        if (!recovery && !rest && function.instructions[pc].operation == LiftedOperation::LOAD)
            for (int32_t next = pc + 1; !recovery && next <= hi && next <= pc + 4; ++next)
                if (calleeWork(next) && (recovery = recoverFrom(next)) && !showsWork(*recovery))
                    recovery.reset();
        if (recovery && !rest)
            pc = recovery->lo;
        // one that calls whatever it was given may be such a fragment, unless the run is all of it
        if (splitBy(encloses) &&
            !(recovery && std::all_of(function.instructions.begin() + recovery->hi + 1, function.instructions.begin() + hi + 1, [](const auto &after) {
                  return after.operation == LiftedOperation::NOP || after.operation == LiftedOperation::RETURN || after.operation == LiftedOperation::JUMP ||
                         IsFastCall(after.operation);
              }))) {
            pc = hi + 1;
            continue;
        }
        const auto trailing = [&](int32_t neighbour, bool last) {
            if (neighbour < 0 || neighbour == origin[pc] || !encloses(neighbour, origin[pc]) || !opensWithCall(neighbour))
                return false;
            const auto lifted = map.lifted.find(map.sources[neighbour].function);
            return last || (lifted != map.lifted.end() && RebuiltCalls(*lifted->second, origin[pc]) > 1);
        };
        if (!recovery) {
            // with no other body in it, the rest is the work of the one the last call stands in
            if (rest && restEnclosing < 0 && trailing(neighbours[1], true))
                recoveries.back().enclosing = restEnclosing = neighbours[1];
            if (rest)
                std::fill(function.inlineOrigin.begin() + pc, function.inlineOrigin.begin() + hi + 1, restEnclosing);
            rest = false;
            pc = hi + 1;
            continue;
        }
        // the next neighbour encloses a run's last body (a trailing FASTCALL carries its argument's line), an earlier one only if it calls the callee twice
        const bool endsRun =
            std::all_of(
                function.instructions.begin() + recovery->hi + 1, function.instructions.begin() + hi + 1,
                [](const auto &after) {
                    const auto operation = after.operation;
                    return operation == LiftedOperation::NOP || operation == LiftedOperation::JUMP || IsFastCall(operation);
                }
            ) ||
            [&] {
                const auto lifted = map.lifted.find(map.sources[origin[pc]].function);
                return lifted != map.lifted.end() &&
                       HoldsNoBodyOf(
                           *lifted->second,
                           std::span(function.instructions).subspan(static_cast<size_t>(recovery->hi) + 1, static_cast<size_t>(hi - recovery->hi))
                       );
            }();
        // how many calls of this callee the code up to `end` closes with
        const auto closingCalls = [&](const LiftedFunction &body, int32_t end) {
            int32_t calls = 0;
            for (int32_t last = -1; end >= 0; --end) {
                const auto operation = body.instructions[end].operation;
                const int32_t call = static_cast<size_t>(end) < body.recoveredCallAt.size() ? body.recoveredCallAt[end] : -1;
                if (call >= 0 && body.recoveredCalls[call] == origin[pc])
                    calls += std::exchange(last, call) != call;
                else if (operation != LiftedOperation::NOP && operation != LiftedOperation::RETURN && operation != LiftedOperation::MOVE)
                    break;
            }
            return calls;
        };
        // a body whose last work is such calls is not over without them
        const auto unfinished = [&](int32_t neighbour) {
            const auto lifted = map.lifted.find(map.sources[neighbour].function);
            const auto due = lifted == map.lifted.end() ? 0 : closingCalls(*lifted->second, static_cast<int32_t>(lifted->second->instructions.size()) - 1);
            int32_t begins = lead, made = 0;
            for (auto earlier = recoveries.rbegin(); earlier != recoveries.rend() && earlier->hi + 1 == begins && earlier->source == origin[pc];
                 ++earlier, ++made)
                begins = earlier->lo;
            return due > made + closingCalls(function, begins - 1);
        };
        if (rest) {
            recovery->enclosing =
                endsRun && trailing(neighbours[1], true) && !(restEnclosing >= 0 && unfinished(restEnclosing)) ? neighbours[1] : restEnclosing;
        } else {
            // a FASTCALL carries its argument's line, so the enclosing body's work can trail the recovered range; of two enclosers
            // the one after holds the call unless it encloses the one before
            const bool before = neighbours[0] >= 0 && neighbours[0] != origin[pc] && encloses(neighbours[0], origin[pc]);
            const int32_t opened = openedBefore[static_cast<size_t>(pc)];
            const bool after = trailing(neighbours[1], endsRun) && (before || opened < 0 || !unfinished(opened));
            if (before && (!after || neighbours[1] == neighbours[0] || encloses(neighbours[1], neighbours[0]) || unfinished(neighbours[0])))
                recovery->enclosing = neighbours[0];
            else if (after)
                recovery->enclosing = neighbours[1];
            // a body ending in two nested calls leaves the last one between other bodies: it follows its sibling's
            if (recovery->enclosing < 0 && !recoveries.empty() && recoveries.back().enclosing >= 0 && encloses(recoveries.back().enclosing, origin[pc]) &&
                std::ranges::all_of(function.instructions.begin() + recoveries.back().hi + 1, function.instructions.begin() + pc, [](const auto &between) {
                    return between.operation == LiftedOperation::NOP;
                }))
                recovery->enclosing = recoveries.back().enclosing;
            if (recovery->enclosing < 0)
                recovery->enclosing = opened;
            // the first call the body going on makes is this one
            const auto callsFirst = [&](int32_t source) {
                const auto lifted = source < 0 ? map.lifted.end() : map.lifted.find(map.sources[source].function);
                if (lifted == map.lifted.end())
                    return false;
                const auto &calls = lifted->second->recoveredCallAt;
                const auto first = std::ranges::find_if(calls, [](int32_t call) { return call >= 0; });
                return first != calls.end() && lifted->second->recoveredCalls[*first] == origin[pc];
            };
            if (const int32_t outer = goesOn[static_cast<size_t>(hi)]; recovery->enclosing < 0 && callsFirst(outer) && trailing(outer, endsRun))
                recovery->enclosing = outer;
        }
        if (!rest)
            std::fill(function.inlineOrigin.begin() + lead, function.inlineOrigin.begin() + pc, recovery->enclosing);
        rest = recovery->hi < hi && !cut;
        restEnclosing = recovery->enclosing;
        pc = cut.value_or(recovery->hi + 1);
        // the recovered range drops the padding after its last instruction
        while (rest && pc < hi && function.instructions[pc].operation == LiftedOperation::NOP)
            ++pc;
        recoveries.push_back(std::move(*recovery));
    }
    if (!map.hasLineInfo)
        InferRecoveries(analyzed, chain, map, state, recoveries);
    else
        RecoverWitnessedBodies(analyzed, chain, map, state, recoveries);
    // a region whose own result is such an argument stays in place: the call rebuilt from it would leave that result out
    std::vector<int32_t> unread;
    for (const auto &recovery : recoveries)
        unread.insert(unread.end(), recovery.unread.begin(), recovery.unread.end());
    if (!unread.empty()) {
        std::ranges::sort(unread);
        std::erase_if(recoveries, [&](const Recovery &recovery) {
            const auto at = std::ranges::lower_bound(unread, recovery.lo);
            return at != unread.end() && *at <= recovery.hi;
        });
    }
    std::vector<Recovery> insertions;
    if (const auto added = state.insertions.find(&function); added != state.insertions.end())
        insertions = std::move(added->second);
    CommitRecoveries(function, chain, std::move(insertions), map, state, recoveries);
    if (!recoveries.empty()) {
        Splice(function, recoveries);
        RejoinBodyExits(function);
        ++state.generation;
        state.facts.erase(&function);
        changed = true;
    }
    chain.pop_back();
    return changed;
}

bool LacksCapture(const LiftedFunction &root, const InlineSourceMap &map) {
    const auto upvaluesRead = [](const LiftedFunction &function) {
        int32_t count = 0;
        for (const auto &instruction : function.instructions)
            if (instruction.operation == LiftedOperation::GETUPVAL || instruction.operation == LiftedOperation::SETUPVAL)
                count = (std::max)(count, instruction.operands[1].value.imm.n + 1);
            else if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands[0].value.imm.n == LCT_UPVAL)
                count = (std::max)(count, static_cast<int32_t>(instruction.operands[1].value.reg) + 1);
        return count;
    };
    RecoveryState state;
    std::unordered_map<const DeserializedFunction *, int32_t> read;
    std::vector<const LiftedFunction *> all{&root};
    for (size_t next = 0; next < all.size(); ++next) {
        auto &count = read[all[next]->lpDeserialized];
        count = (std::max)(count, upvaluesRead(*all[next]));
        for (const auto &own : all[next]->subfunctions)
            all.push_back(&own);
    }
    return std::ranges::any_of(all, [&](const LiftedFunction *function) {
        const auto &instructions = function->instructions;
        for (size_t pc = 0; pc < instructions.size(); ++pc) {
            const auto *made = ClosureProto(instructions[pc], *function, state, map);
            if (!made || std::ranges::contains(function->subfunctions, made, [](const LiftedFunction &own) -> const DeserializedFunction * {
                    return own.lpDeserialized;
                }))
                continue;
            size_t end = pc + 1;
            while (end < instructions.size() && instructions[end].operation == LiftedOperation::CAPTURE)
                ++end;
            if (const auto known = read.find(made); known != read.end() && static_cast<int32_t>(end - pc) - 1 < known->second)
                return true;
        }
        return false;
    });
}

bool RecoverInlinedCalls(AnalyzedFunction &root, const InlineSourceMap &map, bool apart) {
    std::vector<const LiftedFunction *> chain;
    RecoveryState state;
    state.asCompiled = std::ranges::all_of(map.lifted, [](const auto &entry) { return entry.second->recoveredCalls.empty(); });
    for (std::vector<const LiftedFunction *> pending(apart ? 1 : 0, root.lpLiftedFunction); !pending.empty();) {
        const auto &function = *pending.back();
        pending.pop_back();
        for (const auto *child : function.lpDeserialized->subfunctions)
            if (!std::ranges::contains(function.subfunctions, child, [](const LiftedFunction &own) -> const DeserializedFunction * {
                    return own.lpDeserialized;
                }))
                state.shared.insert(child);
        for (const auto &own : function.subfunctions)
            pending.push_back(&own);
    }
    return RecoverFunction(root, chain, map, state);
}
