//
// Created by Dottik on 22/12/2026.
//

#pragma once

#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Deserializer.hpp"
#include "SSABuilder.hpp"

#include <algorithm>
#include <bitset>
#include <cmath>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>

namespace Fission {

inline int32_t LatchBias(LiftedOperation operation) { return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP ? 1 : 0; }

inline int32_t JumpTargetOf(const LiftedInstruction &instruction, int32_t at) {
    const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
    return at + instruction.operands[jump->first].value.imm.n + jump->second + LatchBias(instruction.operation);
}

inline void PointJumpAt(LiftedInstruction &instruction, int32_t at, int32_t target) {
    const auto jump = *ControlFlowAnalyzer::JumpOperand(instruction.operation);
    instruction.operands[jump.first].value.imm.n = target - at - jump.second - LatchBias(instruction.operation);
}

// Whether both do the same, wherever they jump; `inverted` asks for a test and its negation.
inline bool SameInstruction(const LiftedInstruction &a, const LiftedInstruction &b, bool inverted = false) {
    const auto negation = [](LiftedOperation operation) -> std::optional<LiftedOperation> {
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
        case LiftedOperation::JUMPXEQK:
            return LiftedOperation::JUMPXEQK;
        default:
            return std::nullopt;
        }
    };
    if (inverted ? negation(a.operation) != b.operation : a.operation != b.operation)
        return false;
    if (a.operands.size() != b.operands.size())
        return false;
    const auto jump = ControlFlowAnalyzer::JumpOperand(a.operation);
    for (size_t index = 0; index < a.operands.size(); ++index) {
        if (jump && index == jump->first)
            continue;
        // whether a return is written or the end of the function changes nothing that runs
        if (a.operation == LiftedOperation::RETURN && index == 2)
            continue;
        // JUMPXEQK negates through its NOT flag
        if (inverted && a.operation == LiftedOperation::JUMPXEQK && index == 3) {
            if (a.operands[3].type != LiftedOperandType::ImmediateBool || b.operands[3].type != LiftedOperandType::ImmediateBool ||
                a.operands[3].value.imm.b == b.operands[3].value.imm.b)
                return false;
            continue;
        }
        if (!a.operands[index].Matches(b.operands[index]))
            return false;
    }
    return true;
}

// registers closures share by reference: a call can change one without naming it
inline std::bitset<256> SharedCells(const std::vector<LiftedInstruction> &code) {
    std::bitset<256> cells;
    for (const auto &instruction : code)
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && EffectiveCaptureMode(instruction) == LCT_REF)
            cells.set(instruction.operands[1].value.reg);
    return cells;
}

// Whether the instruction reads a register `wanted` holds, those a call, return or list takes as a range included.
template <class Wanted> bool ReadsAny(const LiftedInstruction &instruction, const Wanted &wanted) {
    const auto &ops = instruction.operands;
    const auto range = [&](int32_t first, int32_t count) {
        for (int32_t reg = first; reg < 256 && (count < 0 || reg < first + count); ++reg)
            if (wanted(static_cast<uint8_t>(reg)))
                return true;
        return false;
    };
    for (size_t index = 0; index < ops.size(); ++index)
        if (ops[index].type == LiftedOperandType::Register) {
            const auto access = SSABuilder::GetRegisterAccess(instruction, index);
            if ((access == AccessType::Read || access == AccessType::ReadWrite) && wanted(ops[index].value.reg))
                return true;
        }
    if (const auto reads = SSABuilder::GetImplicitReads(instruction); reads && range(reads->first, reads->open ? -1 : reads->count))
        return true;
    return (instruction.operation == LiftedOperation::NEWCLASS || instruction.operation == LiftedOperation::NEWCLASSMEMBER) && range(0, -1);
}

// Compares two instruction streams by walking both at once: each must run the same instructions down equivalent paths, however
// the code is laid out. NOPs and plain jumps are skipped, and a test may be negated with its arms swapped.
class ProgramComparison {
  public:
    struct Program {
        const std::vector<LiftedInstruction> &code;
        // (pc, lowest register) where captured locals end, by pc
        const std::vector<std::pair<int32_t, uint8_t>> &closes;
        const std::vector<LuauConstant> &constants;
    };

    ProgramComparison(Program before, Program after) : m_before(before), m_after(after) {}

    // `after` keeps something of its own in `reg`, where `before` has nothing it still needs
    void Adds(uint8_t reg) { m_added.set(reg); }

    // Whether `after` from `b` runs what `before` runs from `a`.
    [[nodiscard]] bool RunsAlike(int32_t a, int32_t b) { return Walk(a, b, false); }

    // As RunsAlike, but either may hold what decides nothing: a test of constants the way there set, a store no one reads.
    // `before` may also hold a test whose arms run alike.
    // `way`: the instructions of `before` that always ran on the way to both.
    [[nodiscard]] bool RunsAlikeKnowingConstants(int32_t a, int32_t b, std::span<const int32_t> way = {}) {
        if (Walk(a, b, false))
            return true;
        m_shared = SharedCells(m_before.code) | SharedCells(m_after.code);
        Knowledge knowledge;
        for (const int32_t at : way)
            StoreBoth(m_before.code[at], knowledge);
        return Walk(a, b, true, std::move(knowledge));
    }

  private:
    Program m_before, m_after;
    std::bitset<256> m_shared, m_added;

    struct Constant {
        enum class Kind : uint8_t { Nil, False, True, Number, String } kind = Kind::Nil;
        double number = 0;
        const std::string *text = nullptr;
        // a zero of either sign
        bool eitherZero = false;
        [[nodiscard]] bool Truthy() const { return kind != Kind::Nil && kind != Kind::False; }
        // as `==` in Luau; two values it calls equal can still differ in a zero's sign
        bool operator==(const Constant &other) const {
            return kind == other.kind && (kind != Kind::Number || number == other.number) && (kind != Kind::String || *text == *other.text);
        }
        [[nodiscard]] bool Identical(const Constant &other) const {
            return *this == other && eitherZero == other.eitherZero && std::signbit(number) == std::signbit(other.number);
        }
    };
    // registers holding a constant, in order
    class Constants {
      public:
        Constants() : m_own(false) {}
        [[nodiscard]] const Constant *Find(uint8_t reg) const {
            const auto at = Locate(reg);
            return at != m_values.end() && at->first == reg ? &at->second : nullptr;
        }
        // `own`: held on top of what the other side can hold
        void Set(uint8_t reg, const std::optional<Constant> &value, bool own = false) {
            m_own |= own;
            const auto at = Locate(reg);
            const bool held = at != m_values.end() && at->first == reg;
            if (!value) {
                if (held)
                    m_values.erase(at);
            } else if (held)
                m_values[at - m_values.begin()].second = *value;
            else if (m_values.size() < kHeld + m_own || own)
                m_values.emplace(at, reg, *value);
        }
        void DropFrom(uint8_t first) { m_values.erase(Locate(first), m_values.end()); }
        // keeps what `other` agrees with; true when something went
        bool Meet(const Constants &other) {
            const size_t before = m_values.size();
            std::erase_if(m_values, [&](const auto &entry) {
                const auto *theirs = other.Find(entry.first);
                return !theirs || !theirs->Identical(entry.second);
            });
            return m_values.size() != before;
        }

      private:
        static constexpr size_t kHeld = 32;
        bool m_own;
        std::vector<std::pair<uint8_t, Constant>> m_values;
        [[nodiscard]] std::vector<std::pair<uint8_t, Constant>>::const_iterator Locate(uint8_t reg) const {
            return std::ranges::lower_bound(m_values, reg, {}, &std::pair<uint8_t, Constant>::first);
        }
    };
    // what each side knows, and the registers the two may hold different values in
    struct Knowledge {
        Constants before, after;
        std::bitset<256> differs;
        bool Meet(const Knowledge &other) {
            const auto both = differs | other.differs;
            const bool grew = both != differs;
            differs = both;
            const bool lost = before.Meet(other.before);
            return after.Meet(other.after) || lost || grew;
        }
    };
    struct Point {
        int32_t a, b;
        Knowledge knowledge;
        // the pair of places last met on the way there, and which side has run something since
        uint32_t from = 0;
        bool ranA = false, ranB = false;
    };
    struct Step {
        uint32_t from, to;
        bool ranA, ranB;
    };
    static constexpr int32_t kNever = -1, kOutside = -2;

    // Steps over NOPs and jumps, noting the lowest register closed on the way and whether a jump was taken. kNever when
    // the jumps go round for good.
    static int32_t Settle(const Program &program, int32_t pc, int32_t &closed, bool &jumped) {
        const auto size = static_cast<int32_t>(program.code.size());
        for (int64_t hops = 0; hops <= 2 * static_cast<int64_t>(size); ++hops) {
            if (pc < 0 || pc >= size)
                return kOutside;
            if (!program.closes.empty())
                for (auto close = std::ranges::lower_bound(program.closes, pc, {}, &std::pair<int32_t, uint8_t>::first);
                     close != program.closes.end() && close->first == pc; ++close)
                    closed = (std::min)(closed, static_cast<int32_t>(close->second));
            const auto &instruction = program.code[pc];
            if (instruction.operation == LiftedOperation::NOP)
                ++pc;
            else if (instruction.operation == LiftedOperation::JUMP && !instruction.operands.empty()) {
                pc = JumpTargetOf(instruction, pc);
                jumped = true;
            } else
                return pc;
        }
        return kNever;
    }

    static std::optional<Constant> ConstantOf(const Program &program, const LiftedOperand &operand) {
        using Kind = Constant::Kind;
        switch (operand.type) {
        case LiftedOperandType::ImmediateNil:
            return Constant{Kind::Nil};
        case LiftedOperandType::ImmediateBool:
            return Constant{operand.value.imm.b ? Kind::True : Kind::False};
        case LiftedOperandType::ImmediateInteger:
            return Constant{Kind::Number, static_cast<double>(operand.value.imm.n)};
        case LiftedOperandType::ImmediateConstant: {
            if (operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= program.constants.size())
                return std::nullopt;
            const auto &constant = program.constants[operand.value.imm.k];
            if (const auto *number = std::get_if<LuauNumber>(&constant.constantData); number && constant.kType == LUA_TNUMBER)
                return Constant{Kind::Number, *number};
            if (const auto *text = std::get_if<LuauString>(&constant.constantData); text && constant.kType == LUA_TSTRING)
                return Constant{Kind::String, 0, text};
            return std::nullopt;
        }
        default:
            return std::nullopt;
        }
    }

    // Whether a test of constants jumps, or a FORNPREP past its loop.
    static std::optional<bool> Decides(const Program &program, const LiftedInstruction &test, const Constants &constants) {
        using Kind = Constant::Kind;
        const auto &ops = test.operands;
        if (ops.empty() || ops[0].type != LiftedOperandType::Register)
            return std::nullopt;
        if (test.operation == LiftedOperation::FORNPREP) {
            const uint8_t base = ops[0].value.reg;
            const auto *limit = constants.Find(base), *step = base < 254 ? constants.Find(base + 1) : nullptr, *first = base < 254 ? constants.Find(base + 2) : nullptr;
            if (!limit || !step || !first || limit->kind != Kind::Number || step->kind != Kind::Number || first->kind != Kind::Number)
                return std::nullopt;
            return !(0 < step->number ? first->number <= limit->number : limit->number <= first->number);
        }
        const auto *left = constants.Find(ops[0].value.reg);
        if (!left)
            return std::nullopt;
        if (test.operation == LiftedOperation::JUMPIF || test.operation == LiftedOperation::JUMPIFNOT)
            return left->Truthy() == (test.operation == LiftedOperation::JUMPIF);
        if (ops.size() < 3)
            return std::nullopt;
        if (test.operation == LiftedOperation::JUMPXEQK) {
            const auto right = ConstantOf(program, ops[2]);
            return right && ops.size() > 3 ? std::optional{(*left == *right) != ops[3].value.imm.b} : std::nullopt;
        }
        const auto *right = ops[2].type == LiftedOperandType::Register ? constants.Find(ops[2].value.reg) : nullptr;
        if (!right)
            return std::nullopt;
        if (test.operation == LiftedOperation::JUMPIFEQ || test.operation == LiftedOperation::JUMPIFNOTEQ)
            return (*left == *right) == (test.operation == LiftedOperation::JUMPIFEQ);
        if (left->kind != Kind::Number || right->kind != Kind::Number)
            return std::nullopt;
        switch (test.operation) {
        case LiftedOperation::JUMPIFLE:
            return left->number <= right->number;
        case LiftedOperation::JUMPIFNOTLE:
            return !(left->number <= right->number);
        case LiftedOperation::JUMPIFLT:
            return left->number < right->number;
        case LiftedOperation::JUMPIFNOTLT:
            return !(left->number < right->number);
        default:
            return std::nullopt;
        }
    }

    static bool FlagTest(const LiftedInstruction &instruction) {
        return (instruction.operation == LiftedOperation::JUMPIF || instruction.operation == LiftedOperation::JUMPIFNOT ||
                instruction.operation == LiftedOperation::JUMPXEQK) &&
               !instruction.operands.empty() && instruction.operands[0].type == LiftedOperandType::Register;
    }

    // a store that does nothing else, to a register no closure shares
    [[nodiscard]] bool OnlyStores(const LiftedInstruction &instruction) const {
        switch (instruction.operation) {
        case LiftedOperation::LOAD:
        case LiftedOperation::LOADNJUMP:
        case LiftedOperation::MOVE:
        case LiftedOperation::NOT:
            return !instruction.operands.empty() && instruction.operands[0].type == LiftedOperandType::Register && !m_shared.test(instruction.operands[0].value.reg);
        default:
            return false;
        }
    }

    std::optional<Constant> Stored(const Program &program, const LiftedInstruction &store, const Constants &constants) const {
        if (store.operands.size() < 2)
            return std::nullopt;
        const auto &source = store.operands[1];
        if (store.operation == LiftedOperation::LOAD || store.operation == LiftedOperation::LOADNJUMP)
            return ConstantOf(program, source);
        const auto *held = source.type == LiftedOperandType::Register ? constants.Find(source.value.reg) : nullptr;
        if (!held)
            return std::nullopt;
        if (store.operation == LiftedOperation::MOVE)
            return *held;
        if (store.operation == LiftedOperation::NOT)
            return Constant{held->Truthy() ? Constant::Kind::False : Constant::Kind::True};
        return std::nullopt;
    }

    // One side ran a store the other has not run.
    void StoreAlone(const Program &program, const LiftedInstruction &store, Constants &own, Knowledge &knowledge) const {
        const uint8_t reg = store.operands[0].value.reg;
        own.Set(reg, Stored(program, store, own), m_added.test(reg));
        const auto *before = knowledge.before.Find(reg), *after = knowledge.after.Find(reg);
        knowledge.differs.set(reg, !before || !after || !before->Identical(*after) || before->eitherZero);
    }

    // What the test shows once it jumped, or did not: a register that equals a constant holds it.
    void Learn(const LiftedInstruction &test, bool jumped, Knowledge &knowledge) const {
        const auto &ops = test.operands;
        const bool constant = test.operation == LiftedOperation::JUMPXEQK;
        if (!constant && test.operation != LiftedOperation::JUMPIFEQ && test.operation != LiftedOperation::JUMPIFNOTEQ)
            return;
        const bool equal = constant ? jumped != ops[3].value.imm.b : jumped == (test.operation == LiftedOperation::JUMPIFEQ);
        if (!equal || ops.size() < 3 || ops[0].type != LiftedOperandType::Register)
            return;
        const auto hold = [&](Constants &values, uint8_t reg, std::optional<Constant> value) {
            if (!value || m_shared.test(reg) || values.Find(reg))
                return;
            value->eitherZero = value->kind == Constant::Kind::Number && value->number == 0;
            if (value->eitherZero)
                value->number = 0;
            values.Set(reg, value);
        };
        const uint8_t left = ops[0].value.reg;
        for (auto *side : {&knowledge.before, &knowledge.after}) {
            if (constant) {
                hold(*side, left, ConstantOf(side == &knowledge.before ? m_before : m_after, ops[2]));
            } else if (ops[2].type == LiftedOperandType::Register) {
                const uint8_t right = ops[2].value.reg;
                const auto known = [&](uint8_t reg) { const auto *value = side->Find(reg); return value ? std::optional{*value} : std::nullopt; };
                const auto a = known(left), b = known(right);
                hold(*side, left, b);
                hold(*side, right, a);
            }
        }
    }

    // Both sides ran the instruction.
    void StoreBoth(const LiftedInstruction &instruction, Knowledge &knowledge) const {
        const auto &ops = instruction.operands;
        const auto write = [&](uint8_t reg) {
            knowledge.differs.reset(reg);
            knowledge.before.Set(reg, std::nullopt);
            knowledge.after.Set(reg, std::nullopt);
        };
        const bool call = instruction.operation == LiftedOperation::CALL || instruction.operation == LiftedOperation::CALLFB;
        if (OnlyStores(instruction)) {
            const auto before = Stored(m_before, instruction, knowledge.before), after = Stored(m_after, instruction, knowledge.after);
            write(ops[0].value.reg);
            knowledge.before.Set(ops[0].value.reg, before);
            knowledge.after.Set(ops[0].value.reg, after);
            return;
        }
        for (size_t index = 0; index < ops.size(); ++index)
            if (ops[index].type == LiftedOperandType::Register) {
                const auto access = SSABuilder::GetRegisterAccess(instruction, index);
                if (access == AccessType::Write || access == AccessType::ReadWrite)
                    write(ops[index].value.reg);
            }
        for (const int reg : SSABuilder::GetImplicitDefinitions(instruction))
            if (reg >= 0 && reg < 256)
                write(static_cast<uint8_t>(reg));
        // the callee's frame starts there
        if (!ops.empty() && (call || (instruction.operation == LiftedOperation::GETVARARGS && ops.size() > 1 && ops[1].value.imm.n == 0))) {
            knowledge.before.DropFrom(ops[0].value.reg);
            knowledge.after.DropFrom(ops[0].value.reg);
        }
    }

    // Where `before` goes from `at` past the tests `after` leaves out. Empty when it can go round them for good.
    [[nodiscard]] std::vector<int32_t> PastTests(int32_t at) const {
        std::vector<int32_t> arrivals;
        std::vector<std::pair<int32_t, bool>> pending{{at, false}};
        boost::unordered_flat_map<int32_t, bool> open; // on the way down, or done
        while (!pending.empty()) {
            const auto [pc, closing] = pending.back();
            pending.pop_back();
            if (closing) {
                open[pc] = false;
                continue;
            }
            int32_t closed = 256;
            bool jumped = false;
            const int32_t here = Settle(m_before, pc, closed, jumped);
            if (here < 0 || closed != 256 || open.size() > 64)
                return {};
            if (const auto known = open.find(here); known != open.end()) {
                if (known->second)
                    return {};
                continue;
            }
            const auto &instruction = m_before.code[here];
            if (!FlagTest(instruction)) {
                open.emplace(here, false);
                arrivals.push_back(here);
                continue;
            }
            open.emplace(here, true);
            pending.emplace_back(here, true);
            pending.emplace_back(JumpTargetOf(instruction, here), false);
            pending.emplace_back(here + 1, false);
        }
        return arrivals;
    }

    // Whether some way round leads back to the same places with one side having run nothing: the other may never leave it.
    static bool OneSideCircles(const std::vector<Step> &steps, size_t places, bool Step::*ran) {
        std::vector<uint32_t> entries(places, 0), ready;
        std::vector<std::vector<uint32_t>> next(places);
        for (const auto &step : steps)
            if (!(step.*ran)) {
                next[step.from].push_back(step.to);
                ++entries[step.to];
            }
        for (uint32_t place = 0; place < places; ++place)
            if (entries[place] == 0)
                ready.push_back(place);
        size_t left = places;
        while (!ready.empty()) {
            const uint32_t place = ready.back();
            ready.pop_back();
            --left;
            for (const uint32_t to : next[place])
                if (--entries[to] == 0)
                    ready.push_back(to);
        }
        return left != 0;
    }

    bool Walk(int32_t fromA, int32_t fromB, bool knowing, Knowledge known = {}) const {
        const bool sameStream = &m_before.code == &m_after.code;
        struct Place {
            Knowledge knowledge;
            uint32_t index;
        };
        boost::unordered_flat_map<std::pair<int32_t, int32_t>, Place> seen;
        std::vector<Step> steps;
        std::vector<Point> pending;
        pending.push_back({fromA, fromB, std::move(known)});
        size_t budget = 64 + 32 * (m_before.code.size() + m_after.code.size());
        while (!pending.empty()) {
            auto [x, y, knowledge, from, ranX, ranY] = std::move(pending.back());
            pending.pop_back();
            const auto after = [](const LiftedInstruction &instruction, int32_t at) {
                return instruction.operation == LiftedOperation::LOADNJUMP ? JumpTargetOf(instruction, at) : at + 1;
            };
            for (bool arrived = true;; arrived = false) {
                if (--budget == 0)
                    return false;
                int32_t closedX = 256, closedY = 256;
                x = Settle(m_before, x, closedX, arrived);
                y = Settle(m_after, y, closedY, arrived);
                if (x < 0 || y < 0) {
                    if (x != kNever || y != kNever)
                        return false;
                    break;
                }
                const auto &p = m_before.code[x], &q = m_after.code[y];
                // what a return closes is closed by returning
                if (closedX != closedY && (p.operation != LiftedOperation::RETURN || q.operation != LiftedOperation::RETURN))
                    return false;
                if (sameStream && x == y && knowledge.differs.none())
                    break;
                if (arrived) {
                    // the start is place 0
                    const auto [known, fresh] = seen.try_emplace({x, y}, Place{knowledge, static_cast<uint32_t>(seen.size()) + 1});
                    if (knowing)
                        steps.push_back({std::exchange(from, known->second.index), known->second.index, std::exchange(ranX, false), std::exchange(ranY, false)});
                    if (!fresh) {
                        if (!knowing || !known->second.knowledge.Meet(knowledge))
                            break;
                        knowledge = known->second.knowledge;
                    }
                }
                bool same = SameInstruction(p, q);
                const bool negated = !same && SameInstruction(p, q, true);
                if (knowing) {
                    const auto decidedY = Decides(m_after, q, knowledge.after);
                    // what only `after` keeps is its own business: `before` waits
                    if (!same && !q.operands.empty() && q.operands[0].type == LiftedOperandType::Register && m_added.test(q.operands[0].value.reg) &&
                        (OnlyStores(q) || decidedY)) {
                        ranY = true;
                        if (decidedY) {
                            y = *decidedY ? JumpTargetOf(q, y) : y + 1;
                        } else {
                            StoreAlone(m_after, q, knowledge.after, knowledge);
                            y = after(q, y);
                        }
                        continue;
                    }
                    const auto decidedX = Decides(m_before, p, knowledge.before);
                    if (decidedX || decidedY) {
                        ranX |= decidedX.has_value();
                        ranY |= decidedY.has_value();
                        if (decidedX)
                            x = *decidedX ? JumpTargetOf(p, x) : x + 1;
                        if (decidedY)
                            y = *decidedY ? JumpTargetOf(q, y) : y + 1;
                        continue;
                    }
                    // a list open to the stack's top has the values of the call ahead of it, never what `after` keeps above the frame
                    const auto stops = [&](const LiftedInstruction &instruction) {
                        const auto reads = SSABuilder::GetImplicitReads(instruction);
                        const auto apart = reads && reads->open ? knowledge.differs & ~m_added : knowledge.differs;
                        return apart.any() && ReadsAny(instruction, [&](uint8_t reg) { return apart.test(reg); });
                    };
                    const bool stale = knowledge.differs.any() && (stops(p) || stops(q));
                    if (stale || (!same && !negated)) {
                        const bool storeX = OnlyStores(p), storeY = OnlyStores(q);
                        if (storeX)
                            StoreAlone(m_before, p, knowledge.before, knowledge);
                        if (storeY)
                            StoreAlone(m_after, q, knowledge.after, knowledge);
                        if (storeX || storeY) {
                            ranX |= storeX;
                            ranY |= storeY;
                            x = storeX ? after(p, x) : x;
                            y = storeY ? after(q, y) : y;
                            continue;
                        }
                        if (!FlagTest(p))
                            return false;
                        const auto arrivals = PastTests(x);
                        if (arrivals.empty())
                            return false;
                        for (const int32_t arrival : arrivals)
                            pending.push_back({arrival, y, knowledge, from, true, ranY});
                        break;
                    }
                }
                if (!same && !negated)
                    return false;
                if (p.operation == LiftedOperation::RETURN)
                    break;
                if (knowing)
                    StoreBoth(p, knowledge);
                ranX = ranY = true;
                if (!ControlFlowAnalyzer::JumpOperand(p.operation)) {
                    ++x;
                    ++y;
                    continue;
                }
                const int32_t takenX = JumpTargetOf(p, x), takenY = JumpTargetOf(q, y);
                auto fallen = knowledge;
                if (knowing) {
                    Learn(p, true, knowledge);
                    Learn(p, false, fallen);
                }
                pending.push_back({takenX, same ? takenY : y + 1, std::move(knowledge), from, true, true});
                if (p.operation != LiftedOperation::LOADNJUMP)
                    pending.push_back({x + 1, same ? y + 1 : takenY, std::move(fallen), from, true, true});
                break;
            }
        }
        return !OneSideCircles(steps, seen.size() + 1, &Step::ranA) && !OneSideCircles(steps, seen.size() + 1, &Step::ranB);
    }
};

// An edit that only moves, joins or copies a function's code. Holds() undoes it unless the function still runs the same.
class ProvenEdit {
  public:
    explicit ProvenEdit(AnalyzedFunction &func) : m_func(func) {}

    // call ahead of the first change
    void Begin() {
        if (m_before)
            return;
        const auto &lifted = *m_func.lpLiftedFunction;
        const auto &debug = *lifted.lpDeserialized;
        m_before = State{lifted.instructions, lifted.inlineOrigin, lifted.inlineLine, lifted.recoveredCallAt,  lifted.upvalueCloses,
                         debug.lineinfo,      debug.locvars,       debug.codeMovedTo, debug.abslineinfoOffset, debug.linegaplog2};
        const auto *base = lifted.instructions.data();
        for (const auto &block : m_func.basicBlocks)
            m_spans.emplace_back(block.lpHead ? block.lpHead - base : -1, block.lpTail ? block.lpTail - base : -1);
    }

    [[nodiscard]] bool Begun() const { return m_before.has_value(); }

    // the edit keeps something of its own in `reg`
    void Adds(uint8_t reg) { m_added = reg; }

    // Whether there is a change and it holds.
    [[nodiscard]] bool Holds() {
        if (!m_before)
            return false;
        const auto &lifted = *m_func.lpLiftedFunction;
        const auto &constants = lifted.lpDeserialized->constants;
        ProgramComparison comparison{{m_before->instructions, m_before->upvalueCloses, constants}, {lifted.instructions, lifted.upvalueCloses, constants}};
        if (m_added)
            comparison.Adds(*m_added);
        if (comparison.RunsAlikeKnowingConstants(0, 0))
            return true;
        Undo();
        return false;
    }

  private:
    struct State {
        std::vector<LiftedInstruction> instructions;
        std::vector<int32_t> inlineOrigin, inlineLine, recoveredCallAt;
        std::vector<std::pair<int32_t, uint8_t>> upvalueCloses;
        decltype(DeserializedFunction::lineinfo) lineinfo;
        decltype(DeserializedFunction::locvars) locvars;
        decltype(DeserializedFunction::codeMovedTo) codeMovedTo;
        decltype(DeserializedFunction::abslineinfoOffset) abslineinfoOffset;
        decltype(DeserializedFunction::linegaplog2) linegaplog2;
    };
    AnalyzedFunction &m_func;
    std::optional<State> m_before;
    std::optional<uint8_t> m_added;
    std::vector<std::pair<std::ptrdiff_t, std::ptrdiff_t>> m_spans; // each block's first and last instruction

    void Undo() {
        auto &lifted = *m_func.lpLiftedFunction;
        auto &debug = *lifted.lpDeserialized;
        lifted.instructions = std::move(m_before->instructions);
        lifted.inlineOrigin = std::move(m_before->inlineOrigin);
        lifted.inlineLine = std::move(m_before->inlineLine);
        lifted.recoveredCallAt = std::move(m_before->recoveredCallAt);
        lifted.upvalueCloses = std::move(m_before->upvalueCloses);
        debug.lineinfo = std::move(m_before->lineinfo);
        debug.locvars = std::move(m_before->locvars);
        debug.codeMovedTo = std::move(m_before->codeMovedTo);
        debug.abslineinfoOffset = m_before->abslineinfoOffset;
        debug.linegaplog2 = m_before->linegaplog2;
        m_before.reset();
        auto *base = lifted.instructions.data();
        for (size_t index = 0; index < m_spans.size(); ++index) {
            m_func.basicBlocks[index].lpHead = m_spans[index].first < 0 ? nullptr : base + m_spans[index].first;
            m_func.basicBlocks[index].lpTail = m_spans[index].second < 0 ? nullptr : base + m_spans[index].second;
        }
    }
};

} // namespace Fission
