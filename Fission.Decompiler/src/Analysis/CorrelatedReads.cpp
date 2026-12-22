//
// Created by Dottik on 15/12/2026.
//
#include "Analysis/CorrelatedReads.hpp"

#include "Analysis/ProgramEquivalence.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "DenominatorAnalysis.hpp"
#include "FloatingPointClassify.hpp"
#include "SSABuilder.hpp"

#include <algorithm>
#include <bitset>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <optional>
#include <utility>
#include <vector>

namespace Fission {
    struct ValueKey {
        uint8_t kind = 0; // 1: an SSA value, 2: a constant
        int32_t first = 0, second = 0;
        bool operator==(const ValueKey &) const = default;
    };

    // a branch relation over values: `left` truthy for JUMPIF, `left <op> right` for the comparisons
    struct Atom {
        LiftedOperation relation = LiftedOperation::NOP;
        ValueKey left, right;
        bool operator==(const Atom &) const = default;
    };

    struct AtomHash {
        size_t operator()(const Atom &atom) const {
            size_t hash = static_cast<size_t>(atom.relation);
            for (const auto &key : {atom.left, atom.right})
                hash = hash * 1000003u ^ (static_cast<size_t>(key.kind) << 48 ^ static_cast<size_t>(static_cast<uint32_t>(key.first)) << 20 ^
                                          static_cast<size_t>(static_cast<uint32_t>(key.second)));
            return hash;
        }
    };

    struct CanonicalExpression {
        LiftedOperation operation = LiftedOperation::NOP;
        std::vector<ValueKey> operands;
        bool operator==(const CanonicalExpression &) const = default;
    };

    struct CanonicalExpressionHash {
        size_t operator()(const CanonicalExpression &expression) const {
            size_t hash = static_cast<size_t>(expression.operation);
            for (const auto &key : expression.operands)
                hash = hash * 1000003u ^ (static_cast<size_t>(key.kind) << 48 ^ static_cast<size_t>(static_cast<uint32_t>(key.first)) << 20 ^
                                          static_cast<size_t>(static_cast<uint32_t>(key.second)));
            return hash;
        }
    };

    static bool IsArithmetic(LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::DIV:
        case LiftedOperation::IDIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIVK:
        case LiftedOperation::IDIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
        case LiftedOperation::MINUS:
            return true;
        default:
            return false;
        }
    }

    // results no metamethod can answer for
    static bool SelectsOperand(LiftedOperation operation) {
        return operation == LiftedOperation::AND || operation == LiftedOperation::OR || operation == LiftedOperation::ANDK ||
               operation == LiftedOperation::ORK || operation == LiftedOperation::NOT;
    }

    static bool IsOrder(LiftedOperation operation) {
        return operation == LiftedOperation::JUMPIFLT || operation == LiftedOperation::JUMPIFNOTLT || operation == LiftedOperation::JUMPIFLE ||
               operation == LiftedOperation::JUMPIFNOTLE;
    }

    static std::optional<ValueKey> ConstantKey(const LiftedOperand &operand) {
        switch (operand.type) {
        case LiftedOperandType::ImmediateNil:
            return ValueKey{2, 0, 0};
        case LiftedOperandType::ImmediateBool:
            return ValueKey{2, 1, operand.value.imm.b ? 1 : 0};
        case LiftedOperandType::ImmediateInteger:
            return ValueKey{2, 2, operand.value.imm.n};
        case LiftedOperandType::ImmediateConstant:
            return ValueKey{2, 3, operand.value.imm.k};
        default:
            return std::nullopt;
        }
    }

    // known outcome of an atom: the bits a path may carry
    enum : uint8_t { kHolds = 1, kFails = 2, kUnknown = 4 };

    std::vector<SSARef> SpecializeCorrelatedReads(AnalyzedFunction &function) {
        std::vector<SSARef> specialized;
        auto &blocks = function.basicBlocks;
        auto &instructions = function.lpLiftedFunction->instructions;
        // the register allocator never shares one between live locals when the debug info names them
        if (blocks.empty() || instructions.empty() || !function.lpLiftedFunction->lpDeserialized || !function.lpLiftedFunction->lpDeserialized->locvars.empty())
            return specialized;
        const size_t count = blocks.size();
        // a closure writes these between two reads of one version
        const std::bitset<256> shared = SharedCells(instructions);
        const auto isShared = [&](const LiftedOperand &operand) { return operand.type == LiftedOperandType::Register && shared.test(operand.value.reg); };

        std::vector<int32_t> blockOfIndex(instructions.size(), -1);
        boost::unordered_flat_map<const LiftedInstruction *, uint32_t> phiBlock;
        for (auto &block : blocks) {
            for (auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst)
                blockOfIndex[static_cast<size_t>(inst - instructions.data())] = static_cast<int32_t>(block.dwBlockId);
            for (auto &phi : block.phiNodes)
                phiBlock.emplace(&phi, block.dwBlockId);
        }
        const auto blockOf = [&](const LiftedInstruction *inst) -> int32_t {
            if (const auto phi = phiBlock.find(inst); phi != phiBlock.end())
                return static_cast<int32_t>(phi->second);
            const auto at = inst - instructions.data();
            return at >= 0 && static_cast<size_t>(at) < blockOfIndex.size() ? blockOfIndex[static_cast<size_t>(at)] : -1;
        };

        // blocks on a cycle run more than once per call
        std::vector<uint8_t> cyclic(count, 0);
        {
            std::vector<int32_t> index(count, -1), low(count, 0);
            std::vector<uint8_t> onStack(count, 0);
            std::vector<uint32_t> stack;
            int32_t next = 0;
            std::vector<std::pair<uint32_t, size_t>> frames;
            for (uint32_t root = 0; root < count; ++root) {
                if (index[root] != -1)
                    continue;
                frames.emplace_back(root, 0);
                index[root] = low[root] = next++;
                stack.push_back(root);
                onStack[root] = 1;
                while (!frames.empty()) {
                    auto &[node, edge] = frames.back();
                    if (edge < blocks[node].successors.size()) {
                        const uint32_t succ = blocks[node].successors[edge++];
                        if (succ >= count)
                            continue;
                        if (succ == node)
                            cyclic[node] = 1;
                        if (index[succ] == -1) {
                            index[succ] = low[succ] = next++;
                            stack.push_back(succ);
                            onStack[succ] = 1;
                            frames.emplace_back(succ, 0);
                        } else if (onStack[succ])
                            low[node] = std::min(low[node], index[succ]);
                        continue;
                    }
                    const uint32_t done = node;
                    frames.pop_back();
                    if (!frames.empty())
                        low[frames.back().first] = std::min(low[frames.back().first], low[done]);
                    if (low[done] == index[done]) {
                        std::vector<uint32_t> component;
                        uint32_t member;
                        do {
                            member = stack.back();
                            stack.pop_back();
                            onStack[member] = 0;
                            component.push_back(member);
                        } while (member != done);
                        if (component.size() > 1)
                            for (const uint32_t id : component)
                                cyclic[id] = 1;
                    }
                }
            }
        }

        const auto idom = ImmediateDominators(function);
        const DominatorIntervals dominance{idom};
        const auto &constants = function.lpLiftedFunction->lpDeserialized->constants;
        const auto numeral = [&](const LiftedOperand &operand) {
            if (operand.type == LiftedOperandType::ImmediateInteger)
                return true;
            if (operand.type != LiftedOperandType::ImmediateConstant || operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= constants.size())
                return false;
            const auto *value = std::get_if<double>(&constants[static_cast<size_t>(operand.value.imm.k)].constantData);
            return value && !IsNaNDouble(*value);
        };
        // the value an operand holds, seen through copies
        const auto origin = [&](LiftedOperand operand) {
            for (int depth = 0; depth < 48 && operand.type == LiftedOperandType::Register; ++depth) {
                const auto *definition = function.GetDefinition(operand);
                if (isShared(operand) || !definition || definition->operands.size() < 2 || isShared(definition->operands[1]) ||
                    !(definition->operation == LiftedOperation::LOAD ||
                      (definition->operation == LiftedOperation::MOVE && definition->operands[1].type == LiftedOperandType::Register)))
                    break;
                operand = definition->operands[1];
            }
            return operand;
        };
        const auto refOf = [](const LiftedOperand &operand) { return SSARef{operand.value.reg, operand.ssaVersion}; };
        // blocks past which a value has proven itself a number, as ordering it against one fails otherwise, and where it is not NaN
        boost::unordered_flat_map<SSARef, std::vector<uint32_t>, std::hash<SSARef>> comparedAt, orderedFrom;
        for (const auto &block : blocks) {
            const auto *tail = block.lpTail;
            if (!tail || tail->operands.size() < 3 || block.successors.size() != 2 || block.successors[0] == block.successors[1])
                continue;
            const bool equality = tail->operation == LiftedOperation::JUMPIFEQ || tail->operation == LiftedOperation::JUMPIFNOTEQ;
            if (!equality && !IsOrder(tail->operation))
                continue;
            const auto left = origin(tail->operands[0]), right = origin(tail->operands[2]);
            const bool itself = left.type == LiftedOperandType::Register && right.type == LiftedOperandType::Register && refOf(left) == refOf(right);
            for (const auto &[value, other] : {std::pair{&left, &right}, std::pair{&right, &left}}) {
                if (value->type != LiftedOperandType::Register || isShared(*value) || (equality && !itself && !numeral(*other)))
                    continue;
                if (!equality && numeral(*other))
                    comparedAt[refOf(*value)].push_back(block.dwBlockId);
                if (!equality && !numeral(*other))
                    continue;
                const auto jump = ControlFlowAnalyzer::JumpOperand(tail->operation);
                const auto *target = tail + tail->operands[jump->first].value.imm.n + jump->second;
                const bool takenWhenTrue = tail->operation == LiftedOperation::JUMPIFEQ || tail->operation == LiftedOperation::JUMPIFLT ||
                                           tail->operation == LiftedOperation::JUMPIFLE;
                for (const uint32_t succ : block.successors)
                    if (succ < count && (blocks[succ].lpHead == target) == takenWhenTrue &&
                        std::ranges::all_of(
                            blocks[succ].predecessors, [&](uint32_t pred) { return pred == block.dwBlockId || dominance.Dominates(succ, pred); }
                        ))
                        orderedFrom[refOf(*value)].push_back(succ);
            }
        }
        const auto proven = [&](const auto &facts, const LiftedOperand &value, uint32_t at, bool strictly) {
            const auto listed = facts.find(refOf(value));
            return listed != facts.end() &&
                   std::ranges::any_of(listed->second, [&](uint32_t from) { return (!strictly || from != at) && dominance.Dominates(from, at); });
        };
        const auto counts = [](const LiftedInstruction &definition) {
            return definition.operation == LiftedOperation::FORNPREP || definition.operation == LiftedOperation::FORNLOOP;
        };
        // whether the operand is a number whenever `at` reads it
        const auto number = [&](const auto &self, const LiftedOperand &operand, uint32_t at,
                                boost::unordered_flat_set<SSARef, std::hash<SSARef>> &assumed) -> bool {
            const auto value = origin(operand);
            if (value.type != LiftedOperandType::Register)
                return numeral(value);
            if (isShared(value))
                return false;
            if (proven(comparedAt, value, at, true) || !assumed.insert(refOf(value)).second)
                return true;
            const auto *definition = function.GetDefinition(value);
            const int32_t where = definition ? blockOf(definition) : -1;
            if (where < 0 || assumed.size() > 64)
                return false;
            if (counts(*definition) || definition->operation == LiftedOperation::LENGTH)
                return true;
            if (!IsArithmetic(definition->operation) && definition->operation != LiftedOperation::PHI)
                return false;
            const auto &origins = blocks[static_cast<size_t>(where)].predecessors;
            for (size_t i = 1; i < definition->operands.size(); ++i) {
                const bool merges = definition->operation == LiftedOperation::PHI;
                if (merges && (i > origins.size() || origins[i - 1] >= count))
                    return false;
                if (!self(self, definition->operands[i], merges ? origins[i - 1] : static_cast<uint32_t>(where), assumed))
                    return false;
            }
            return definition->operands.size() > 1;
        };
        const auto isNumber = [&](const LiftedOperand &operand, uint32_t at) {
            boost::unordered_flat_set<SSARef, std::hash<SSARef>> assumed;
            return number(number, operand, at, assumed);
        };
        const auto comparable = [&](const LiftedOperand &operand, uint32_t at) {
            const auto value = origin(operand);
            if (value.type != LiftedOperandType::Register)
                return numeral(value);
            const auto *definition = function.GetDefinition(value);
            return !isShared(value) && (proven(orderedFrom, value, at, false) || (definition && counts(*definition)));
        };

        // A value defined once per call is the same value through every copy of it, and pure expressions built from the
        // same values have the same canonical key wherever they are recomputed. One defined on a cycle is a new value
        // each pass, and a copy of it may hold an older pass's, so it stands for itself and is renewed where defined.
        boost::unordered_flat_map<CanonicalExpression, int32_t, CanonicalExpressionHash> canonicalExpressions;
        int32_t nextCanonicalExpression = 0;
        const auto canonical = [&](const auto &self, LiftedOperand operand, std::vector<uint32_t> &renewed, int depth) -> std::optional<ValueKey> {
            if (operand.type != LiftedOperandType::Register)
                return ConstantKey(operand);
            if (isShared(operand))
                return std::nullopt;
            const auto *definition = function.GetDefinition(operand);
            if (!definition)
                return operand.ssaVersion == 0 && operand.value.reg < function.lpLiftedFunction->lpDeserialized->numparams
                           ? std::optional{ValueKey{1, operand.value.reg, 0}}
                           : std::nullopt;
            const int32_t tested = blockOf(definition);
            if (tested < 0)
                return std::nullopt;
            if (depth >= 48)
                return ValueKey{1, operand.value.reg, operand.ssaVersion};
            if (definition->operation == LiftedOperation::LOAD && definition->operands.size() > 1)
                if (const auto constant = ConstantKey(definition->operands[1]))
                    return constant;
            if (definition->operation == LiftedOperation::MOVE && definition->operands.size() > 1 &&
                definition->operands[1].type == LiftedOperandType::Register)
                if (const auto key = self(self, definition->operands[1], renewed, depth + 1))
                    return key;
            if ((SelectsOperand(definition->operation) || IsArithmetic(definition->operation)) && definition->operands.size() > 1) {
                CanonicalExpression expression;
                expression.operation = definition->operation;
                bool complete = SelectsOperand(definition->operation) ||
                                std::all_of(definition->operands.begin() + 1, definition->operands.end(), [&](const LiftedOperand &input) {
                                    return isNumber(input, static_cast<uint32_t>(tested));
                                });
                for (size_t i = 1; complete && i < definition->operands.size(); ++i) {
                    const auto &input = definition->operands[i];
                    const auto key = input.type == LiftedOperandType::Register ? self(self, input, renewed, depth + 1) : ConstantKey(input);
                    if (!key) {
                        complete = false;
                        break;
                    }
                    expression.operands.push_back(*key);
                }
                if (complete) {
                    const auto [found, inserted] = canonicalExpressions.emplace(std::move(expression), nextCanonicalExpression);
                    if (inserted)
                        ++nextCanonicalExpression;
                    return ValueKey{3, found->second, 0};
                }
            }
            if (cyclic[static_cast<size_t>(tested)])
                renewed.push_back(static_cast<uint32_t>(tested));
            return ValueKey{1, operand.value.reg, operand.ssaVersion};
        };

        struct Site {
            int32_t atom = -1;
            uint32_t taken = 0;
            bool takenHolds = false;
        };
        // the relations the branches test, and for each the outcomes a block can be entered with
        struct Relations {
            std::vector<Site> siteOf;
            std::vector<std::vector<uint32_t>> renewedAt;
            std::vector<int32_t> repeated;
            std::vector<std::vector<uint8_t>> renews, entering;
        };
        // the outcome bits a path leaving `from` for `to` carries, given the bits it entered `from` with
        const auto transfer = [](const Relations &relations, int32_t atom, uint32_t from, uint32_t to, uint8_t bits) -> uint8_t {
            if (!bits)
                return 0;
            if (relations.renews[static_cast<size_t>(atom)][from])
                bits = kUnknown;
            if (const auto &site = relations.siteOf[from]; site.atom == atom) {
                const uint8_t outcome = (to == site.taken) == site.takenHolds ? kHolds : kFails;
                return bits & (outcome | kUnknown) ? outcome : 0;
            }
            return bits;
        };
        const Relations relations = [&] {
            Relations relations;
            auto &siteOf = relations.siteOf;
            auto &renewedAt = relations.renewedAt;
            siteOf.resize(count);
            std::vector<uint32_t> sitesPerAtom;
            boost::unordered_flat_map<Atom, int32_t, AtomHash> atomIndex;
            for (auto &block : blocks) {
                const auto *tail = block.lpTail;
                if (!tail || block.successors.size() != 2 || block.successors[0] == block.successors[1])
                    continue;
                const auto jump = ControlFlowAnalyzer::JumpOperand(tail->operation);
                if (!jump || tail->operands.size() <= jump->first)
                    continue;
                Atom atom;
                bool takenHolds = true;
                std::vector<uint32_t> renewed;
                std::optional<ValueKey> left, right = ValueKey{};
                switch (tail->operation) {
                case LiftedOperation::JUMPIF:
                case LiftedOperation::JUMPIFNOT:
                    atom.relation = LiftedOperation::JUMPIF;
                    takenHolds = tail->operation == LiftedOperation::JUMPIF;
                    left = canonical(canonical, tail->operands[0], renewed, 0);
                    break;
                case LiftedOperation::JUMPIFEQ:
                case LiftedOperation::JUMPIFNOTEQ:
                case LiftedOperation::JUMPIFLT:
                case LiftedOperation::JUMPIFNOTLT:
                case LiftedOperation::JUMPIFLE:
                case LiftedOperation::JUMPIFNOTLE: {
                    if (tail->operands.size() < 3)
                        continue;
                    left = canonical(canonical, tail->operands[0], renewed, 0);
                    right = canonical(canonical, tail->operands[2], renewed, 0);
                    // two tables, or one with itself, compare as a metamethod answers, which may differ each time
                    if (left && right && left->kind != 2 && right->kind != 2 && !isNumber(tail->operands[0], block.dwBlockId) &&
                        !isNumber(tail->operands[2], block.dwBlockId))
                        continue;
                    const bool takenWhenConditionTrue = tail->operation == LiftedOperation::JUMPIFEQ || tail->operation == LiftedOperation::JUMPIFLT ||
                                                        tail->operation == LiftedOperation::JUMPIFLE;
                    if (tail->operation == LiftedOperation::JUMPIFEQ || tail->operation == LiftedOperation::JUMPIFNOTEQ) {
                        atom.relation = LiftedOperation::JUMPIFEQ;
                        takenHolds = takenWhenConditionTrue;
                        break;
                    }
                    // order predicates are canonicalized to `<`/`<=` with a constant on the right; flipping a constant-left
                    // comparison complements it, carried into whether the branch edge holds the atom. Every order test fails on NaN.
                    const bool strict = tail->operation == LiftedOperation::JUMPIFLT || tail->operation == LiftedOperation::JUMPIFNOTLT;
                    bool complemented = false;
                    if (left && right && left->kind == 2 && right->kind != 2 && comparable(tail->operands[0], block.dwBlockId) &&
                        comparable(tail->operands[2], block.dwBlockId)) {
                        std::swap(*left, *right);
                        complemented = true;
                    }
                    atom.relation = strict != complemented ? LiftedOperation::JUMPIFLT : LiftedOperation::JUMPIFLE;
                    takenHolds = takenWhenConditionTrue != complemented;
                    break;
                }
                case LiftedOperation::JUMPXEQK:
                    if (tail->operands.size() < 4)
                        continue;
                    atom.relation = LiftedOperation::JUMPXEQK;
                    takenHolds = !tail->operands[3].value.imm.b;
                    left = canonical(canonical, tail->operands[0], renewed, 0);
                    right = ConstantKey(tail->operands[2]);
                    break;
                default:
                    continue;
                }
                if (!left || !right)
                    continue;
                atom.left = *left;
                atom.right = *right;
                const auto *target = tail + tail->operands[jump->first].value.imm.n + jump->second;
                int32_t taken = -1;
                for (const uint32_t succ : block.successors)
                    if (succ < count && blocks[succ].lpHead == target)
                        taken = static_cast<int32_t>(succ);
                if (taken < 0)
                    continue;
                const auto [found, fresh] = atomIndex.try_emplace(atom, static_cast<int32_t>(sitesPerAtom.size()));
                if (fresh) {
                    renewedAt.emplace_back();
                    sitesPerAtom.push_back(0);
                }
                const int32_t id = found->second;
                ++sitesPerAtom[static_cast<size_t>(id)];
                renewedAt[static_cast<size_t>(id)].insert(renewedAt[static_cast<size_t>(id)].end(), renewed.begin(), renewed.end());
                siteOf[block.dwBlockId] = {id, static_cast<uint32_t>(taken), takenHolds};
            }
            // a relation tested once correlates nothing
            const size_t atoms = sitesPerAtom.size();
            relations.renews.resize(atoms);
            relations.entering.resize(atoms);
            for (size_t id = 0; id < atoms; ++id) {
                if (sitesPerAtom[id] < 2)
                    continue;
                relations.repeated.push_back(static_cast<int32_t>(id));
                relations.renews[id].assign(count, 0);
                for (const uint32_t block : renewedAt[id])
                    relations.renews[id][block] = 1;
                auto &in = relations.entering[id];
                in.assign(count, 0);
                in[0] = kUnknown;
                std::vector<uint32_t> pending{0};
                while (!pending.empty()) {
                    const uint32_t block = pending.back();
                    pending.pop_back();
                    for (const uint32_t succ : blocks[block].successors) {
                        if (succ >= count)
                            continue;
                        const uint8_t bits = in[succ] | transfer(relations, static_cast<int32_t>(id), block, succ, in[block]);
                        if (bits != in[succ]) {
                            in[succ] = bits;
                            pending.push_back(succ);
                        }
                    }
                }
            }
            return relations;
        }();
        // a register no way here has written
        const auto unwritten = [&](const LiftedOperand &operand) {
            return operand.type != LiftedOperandType::Register ||
                   (!function.GetDefinition(operand) && (operand.ssaVersion != 0 || operand.value.reg >= function.lpLiftedFunction->lpDeserialized->numparams));
        };

        const auto mapImplicit = [](const LiftedInstruction &user, size_t slot) -> int32_t {
            if (user.operands.empty())
                return -1;
            switch (user.operation) {
            case LiftedOperation::CALL:
            case LiftedOperation::CALLFB:
                return user.operands[0].value.reg + 1 + static_cast<int32_t>(slot);
            case LiftedOperation::RETURN:
                return user.operands[0].value.reg + static_cast<int32_t>(slot);
            case LiftedOperation::CONCAT:
            case LiftedOperation::SETLIST:
                return user.operands.size() > 1 ? user.operands[1].value.reg + static_cast<int32_t>(slot) : -1;
            default:
                return -1;
            }
        };
        const auto readsOf = [&](LiftedInstruction &user, const SSARef &value, bool rewrite, int32_t to) {
            int32_t reads = 0;
            for (size_t i = 0; i < user.operands.size(); ++i) {
                auto &operand = user.operands[i];
                if (operand.type != LiftedOperandType::Register || operand.value.reg != value.regIndex || operand.ssaVersion != value.version)
                    continue;
                const auto access = SSABuilder::GetRegisterAccess(user, i);
                if (access != AccessType::Read && access != AccessType::ReadWrite)
                    continue;
                ++reads;
                if (rewrite)
                    operand.ssaVersion = to;
            }
            if (const auto implicit = function.implicitUses.find(&user); implicit != function.implicitUses.end())
                for (size_t slot = 0; slot < implicit->second.size(); ++slot)
                    if (implicit->second[slot] == value.version && mapImplicit(user, slot) == value.regIndex) {
                        // a CONCAT range repeats its two ends, which its operands already read
                        if (user.operation != LiftedOperation::CONCAT || (slot != 0 && slot + 1 != implicit->second.size()))
                            ++reads;
                        if (rewrite)
                            implicit->second[slot] = to;
                    }
            return reads;
        };
        const auto move = [&](LiftedInstruction *user, const SSARef &from, const SSARef &to, int32_t reads) {
            auto &listed = function.users[from];
            for (int32_t n = 0; n < reads; ++n)
                if (const auto it = std::ranges::find(listed, user); it != listed.end())
                    listed.erase(it);
            if (listed.empty())
                function.users.erase(from);
            if ((function.useCounts[from] -= reads) <= 0)
                function.useCounts.erase(from);
            auto &target = function.users[to];
            target.insert(target.end(), static_cast<size_t>(reads), user);
            function.useCounts[to] += reads;
        };

        // the guards' operands are not listed among a value's users
        boost::unordered_flat_map<SSARef, std::vector<std::pair<LiftedInstruction *, size_t>>, std::hash<SSARef>> guardUses;
        for (auto &inst : function.lpLiftedFunction->instructions)
            if (inst.operation == LiftedOperation::FASTCALL1 || inst.operation == LiftedOperation::FASTCALL2 || inst.operation == LiftedOperation::FASTCALL2K ||
                inst.operation == LiftedOperation::FASTCALL3)
                for (size_t i = 1; i < inst.operands.size(); ++i)
                    if (inst.operands[i].type == LiftedOperandType::Register)
                        guardUses[SSARef{inst.operands[i].value.reg, inst.operands[i].ssaVersion}].emplace_back(&inst, i);
        size_t budget = 4'000'000;
        boost::unordered_flat_set<const LiftedInstruction *> emptied;
        for (auto &block : blocks) {
            const size_t origins = block.predecessors.size();
            if (origins < 2)
                continue;
            for (auto &phi : block.phiNodes) {
                if (phi.operands.size() < origins + 1)
                    continue;
                const SSARef merged{phi.operands[0].value.reg, phi.operands[0].ssaVersion};
                if (isShared(phi.operands[0]))
                    continue;
                const auto listed = function.users.find(merged);
                if (listed == function.users.end() || listed->second.empty())
                    continue;
                bool differs = false;
                for (size_t i = 1; i < origins; ++i)
                    differs |= phi.operands[i + 1].ssaVersion != phi.operands[1].ssaVersion;
                if (!differs)
                    continue;

                // per use (and per phi slot for a merge it feeds), the origins some atom has not ruled out
                std::vector<LiftedInstruction *> readers(listed->second.begin(), listed->second.end());
                std::ranges::sort(readers);
                readers.erase(std::unique(readers.begin(), readers.end()), readers.end());
                const auto guardList = guardUses.find(merged);
                std::vector<int32_t> guardChoices;
                if (guardList != guardUses.end()) {
                    guardChoices.assign(guardList->second.size(), -1);
                }
                std::vector<std::vector<uint8_t>> feasible(readers.size(), std::vector<uint8_t>(origins, 1));
                std::vector<std::vector<std::vector<uint8_t>>> feasibleSlots(readers.size());
                for (size_t r = 0; r < readers.size(); ++r)
                    if (readers[r]->operation == LiftedOperation::PHI)
                        feasibleSlots[r].assign(readers[r]->operands.size(), std::vector<uint8_t>(origins, 1));

                {
                    for (const int32_t atom : relations.repeated) {
                        if (budget < count * origins)
                            break;
                        budget -= count * origins;
                        // bits per block and origin, along paths from this merge that do not pass it again
                        std::vector<uint8_t> bits(count * origins, 0);
                        const auto &in = relations.entering[static_cast<size_t>(atom)];
                        for (size_t i = 0; i < origins; ++i) {
                            const uint32_t pred = block.predecessors[i];
                            if (pred < count)
                                bits[block.dwBlockId * origins + i] = transfer(relations, atom, pred, block.dwBlockId, in[pred]);
                        }
                        std::vector<uint32_t> pending{block.dwBlockId};
                        while (!pending.empty()) {
                            const uint32_t from = pending.back();
                            pending.pop_back();
                            for (const uint32_t succ : blocks[from].successors) {
                                if (succ >= count || succ == block.dwBlockId)
                                    continue;
                                bool grew = false;
                                for (size_t i = 0; i < origins; ++i) {
                                    const uint8_t carried = transfer(relations, atom, from, succ, bits[from * origins + i]);
                                    auto &slot = bits[succ * origins + i];
                                    if ((slot | carried) != slot) {
                                        slot |= carried;
                                        grew = true;
                                    }
                                }
                                if (grew)
                                    pending.push_back(succ);
                            }
                        }
                        for (size_t r = 0; r < readers.size(); ++r) {
                            auto *reader = readers[r];
                            if (reader->operation == LiftedOperation::PHI) {
                                const int32_t at = blockOf(reader);
                                if (at < 0)
                                    continue;
                                const auto &joined = blocks[static_cast<size_t>(at)];
                                for (size_t p = 0; p < joined.predecessors.size() && p + 1 < reader->operands.size(); ++p) {
                                    const uint32_t pred = joined.predecessors[p];
                                    if (pred >= count || reader->operands[0].value.reg != merged.regIndex ||
                                        reader->operands[p + 1].ssaVersion != merged.version)
                                        continue;
                                    for (size_t i = 0; i < origins; ++i)
                                        if (!transfer(relations, atom, pred, static_cast<uint32_t>(at), bits[pred * origins + i]))
                                            feasibleSlots[r][p + 1][i] = 0;
                                }
                                continue;
                            }
                            const int32_t at = blockOf(reader);
                            if (at < 0)
                                continue;
                            for (size_t i = 0; i < origins; ++i)
                                if (!bits[static_cast<size_t>(at) * origins + i])
                                    feasible[r][i] = 0;
                        }
                    }
                }

                const auto single = [&](const std::vector<uint8_t> &allowed) -> std::optional<int32_t> {
                    std::optional<int32_t> version;
                    for (size_t i = 0; i < origins; ++i) {
                        if (!allowed[i])
                            continue;
                        const int32_t input = phi.operands[i + 1].ssaVersion;
                        if (version && *version != input)
                            return std::nullopt;
                        version = input;
                    }
                    return version && *version >= 0 && *version != merged.version ? version : std::nullopt;
                };
                // values carried through merges on a cycle may still be split by the condition context of their
                // defining arm: a read under one outcome takes the only leaf not defined under the other.
                std::vector<SSARef> leafVersions;
                bool leavesKnown = true, leavesFound = false, someUnwritten = false;
                const auto findLeaves = [&] {
                    if (std::exchange(leavesFound, true))
                        return;
                    boost::unordered_flat_set<SSARef, std::hash<SSARef>> seen;
                    const auto collectLeaves = [&](const auto &self, SSARef ref, int depth) -> void {
                        if (!seen.insert(ref).second)
                            return;
                        if (depth > 16) {
                            leavesKnown = false;
                            return;
                        }
                        LiftedOperand operand{};
                        operand.type = LiftedOperandType::Register;
                        operand.value.reg = static_cast<uint8_t>(ref.regIndex);
                        operand.ssaVersion = ref.version;
                        const auto *definition = function.GetDefinition(operand);
                        if (!definition) {
                            if (unwritten(operand))
                                someUnwritten = true;
                            else
                                leavesKnown = false;
                            return;
                        }
                        if (definition->operation == LiftedOperation::PHI) {
                            for (size_t p = 1; p < definition->operands.size(); ++p)
                                if (definition->operands[p].type == LiftedOperandType::Register)
                                    self(self, SSARef{definition->operands[p].value.reg, definition->operands[p].ssaVersion}, depth + 1);
                            return;
                        }
                        leafVersions.push_back(ref);
                    };
                    for (size_t p = 1; p < phi.operands.size(); ++p)
                        if (phi.operands[p].type == LiftedOperandType::Register)
                            collectLeaves(collectLeaves, SSARef{phi.operands[p].value.reg, phi.operands[p].ssaVersion}, 0);
                };
                const auto syncGuards = [&](const LiftedInstruction *reader, int32_t version) -> bool {
                    if (guardList == guardUses.end())
                        return true;
                    const int32_t block = blockOf(reader);
                    if (block < 0)
                        return true;
                    std::vector<size_t> matching;
                    for (size_t g = 0; g < guardList->second.size(); ++g)
                        if (blockOf(guardList->second[g].first) == block) {
                            if (guardChoices[g] >= 0 && guardChoices[g] != version)
                                return false;
                            matching.push_back(g);
                        }
                    for (const size_t g : matching)
                        guardChoices[g] = version;
                    return true;
                };
                for (size_t r = 0; r < readers.size(); ++r) {
                    auto *reader = readers[r];
                    if (reader == &phi)
                        continue;
                    if (reader->operation == LiftedOperation::PHI) {
                        for (size_t p = 1; p < reader->operands.size(); ++p) {
                            if (reader->operands[0].value.reg != merged.regIndex || reader->operands[p].ssaVersion != merged.version)
                                continue;
                            if (const auto version = single(feasibleSlots[r][p])) {
                                if (!syncGuards(reader, *version))
                                    continue;
                                reader->operands[p].ssaVersion = *version;
                                move(reader, merged, {merged.regIndex, *version}, 1);
                                specialized.emplace_back(merged.regIndex, *version);
                            }
                        }
                        continue;
                    }
                    std::optional<int32_t> version = single(feasible[r]);
                    const int32_t at = blockOf(reader);
                    if (!version && at >= 0) {
                        findLeaves();
                        std::optional<SSARef> only;
                        std::vector<uint32_t> cleared;
                        bool several = !leavesKnown, ruled = false;
                        const auto valueOf = [](const SSARef &leaf) {
                            LiftedOperand operand{};
                            operand.type = LiftedOperandType::Register;
                            operand.value.reg = static_cast<uint8_t>(leaf.regIndex);
                            operand.ssaVersion = leaf.version;
                            return operand;
                        };
                        const auto neverRuns = [&](int32_t id) {
                            return id >= 0 && std::ranges::any_of(relations.repeated, [&](int32_t atom) {
                                       return !relations.entering[static_cast<size_t>(atom)][static_cast<size_t>(id)];
                                   });
                        };
                        // a read that never runs may take any value; the one set in an arm as dead is the source's
                        if (neverRuns(at))
                            if (const auto twin = std::ranges::find_if(
                                    leafVersions, [&](const SSARef &leaf) { return neverRuns(blockOf(function.GetDefinition(valueOf(leaf)))); }
                                );
                                twin != leafVersions.end())
                                version = twin->version;
                        for (const SSARef &leaf : leafVersions) {
                            const int32_t where = blockOf(function.GetDefinition(valueOf(leaf)));
                            const bool excluded = where >= 0 && std::ranges::any_of(relations.repeated, [&](int32_t atom) {
                                                      const auto &in = relations.entering[static_cast<size_t>(atom)];
                                                      const uint8_t read = in[static_cast<size_t>(at)], defined = in[static_cast<size_t>(where)];
                                                      return relations.renewedAt[static_cast<size_t>(atom)].empty() &&
                                                             ((read == kHolds && defined == kFails) || (read == kFails && defined == kHolds));
                                                  });
                            ruled |= excluded;
                            if (excluded)
                                continue;
                            if (where >= 0 && origin(valueOf(leaf)).type == LiftedOperandType::ImmediateNil) {
                                cleared.push_back(static_cast<uint32_t>(where));
                                continue;
                            }
                            several |= only && !(*only == leaf);
                            only = leaf;
                        }
                        // a variable of its own starts out nil, so a nil loaded only ahead of it is what it already holds
                        if (!version && (ruled || someUnwritten) && !several && only) {
                            const auto home = static_cast<uint32_t>(blockOf(function.GetDefinition(valueOf(*only))));
                            std::vector<uint8_t> seen(count, 0);
                            std::vector<uint32_t> pending{home};
                            while (!cleared.empty() && !pending.empty()) {
                                const uint32_t from = pending.back();
                                pending.pop_back();
                                for (const uint32_t succ : blocks[from].successors)
                                    if (succ < count && !std::exchange(seen[succ], 1))
                                        pending.push_back(succ);
                            }
                            if (std::ranges::none_of(cleared, [&](uint32_t nil) { return seen[nil] || nil == home; }))
                                version = only->version;
                        }
                    }
                    if (!version)
                        continue;
                    const int32_t reads = readsOf(*reader, merged, false, 0);
                    // a read the instruction does not carry where this pass can find it stays on the merge
                    if (reads == 0 || reads != static_cast<int32_t>(std::ranges::count(function.users[merged], reader)))
                        continue;
                    if (!syncGuards(reader, *version))
                        continue;
                    readsOf(*reader, merged, true, *version);
                    move(reader, merged, {merged.regIndex, *version}, reads);
                    specialized.emplace_back(merged.regIndex, *version);
                }
                if (guardList != guardUses.end())
                    for (size_t g = 0; g < guardList->second.size(); ++g)
                        if (guardChoices[g] >= 0)
                            guardList->second[g].first->operands[guardList->second[g].second].ssaVersion = guardChoices[g];
                if (!function.users.contains(merged))
                    emptied.insert(&phi);
            }
        }
        function.phiConsumed.reset();
        if (emptied.empty())
            return specialized;

        // a merge nothing reads no longer reads its inputs, which may leave merges feeding it unread too
        std::vector<const LiftedInstruction *> pending(emptied.begin(), emptied.end());
        boost::unordered_flat_set<const LiftedInstruction *> dropped;
        while (!pending.empty()) {
            const auto *phi = pending.back();
            pending.pop_back();
            if (!dropped.insert(phi).second)
                continue;
            const uint8_t reg = phi->operands[0].value.reg;
            for (size_t p = 1; p < phi->operands.size(); ++p) {
                const SSARef input{reg, phi->operands[p].ssaVersion};
                const auto listed = function.users.find(input);
                if (listed == function.users.end())
                    continue;
                if (const auto it = std::ranges::find(listed->second, phi); it != listed->second.end())
                    listed->second.erase(it);
                if (listed->second.empty())
                    function.users.erase(input);
                if (const auto counted = function.useCounts.find(input); counted != function.useCounts.end() && --counted->second <= 0)
                    function.useCounts.erase(counted);
                if (function.users.contains(input))
                    continue;
                LiftedOperand operand{};
                operand.type = LiftedOperandType::Register;
                operand.value.reg = reg;
                operand.ssaVersion = input.version;
                if (const auto *definition = function.GetDefinition(operand); definition && definition->operation == LiftedOperation::PHI)
                    pending.push_back(definition);
            }
        }
        function.phiConsumed.reset();
        return specialized;
    }
} // namespace Fission
