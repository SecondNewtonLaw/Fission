//
// Created by Dottik on 22/12/2026.
//

#pragma once

#include "Analysis/LoopInfo.hpp"
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <utility>
#include <vector>

namespace Fission {

// The one condition a loop's tests come to: true where a While goes on, or where a Repeat is done.
struct LoopCondition {
    struct Term {
        enum class Kind : uint8_t { Test, And, Or, Choice } kind = Kind::Test;
        uint32_t block = 0;
        // indexes into `terms`, each with whether it counts negated
        std::array<std::pair<size_t, bool>, 3> parts{};
    };
    static constexpr uint32_t kNowhere = UINT32_MAX;

    std::vector<Term> terms;
    std::pair<size_t, bool> whole{};
    // where a While goes on to
    uint32_t body = kNowhere;
};

// Empty when no condition a source can spell decides as the loop's tests do.
inline std::optional<LoopCondition> FoldLoopTests(const std::vector<BasicBlock> &blocks, const LoopInfo &loop) {
    constexpr uint32_t kLeft = LoopCondition::kNowhere - 1, kAgain = LoopCondition::kNowhere - 2;
    const bool first = loop.kind == LoopInfo::Kind::While;
    const uint32_t entry = first ? loop.header : loop.continueAt;
    uint32_t body = LoopCondition::kNowhere;

    const auto endOf = [&](uint32_t to) {
        if (to != loop.header && std::ranges::contains(loop.tests, to))
            return to;
        const uint32_t way = to;
        for (size_t hops = 0; hops <= blocks.size(); ++hops) {
            if (to == loop.follow)
                return kLeft;
            if (to == loop.header)
                return kAgain;
            const auto &block = blocks[to];
            if (block.successors.size() != 1 || !block.lpHead || !std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
                    return instruction.operation == LiftedOperation::NOP || instruction.operation == LiftedOperation::JUMP;
                }))
                break;
            to = block.successors.front();
        }
        body = way;
        return way;
    };

    struct Way {
        size_t term;
        uint32_t onTrue, onFalse;
    };
    using Term = LoopCondition::Term;
    LoopCondition condition;
    auto &terms = condition.terms;
    std::map<uint32_t, Way> ways;
    std::map<uint32_t, size_t> entered{{entry, 1}};
    for (const uint32_t id : loop.tests) {
        const auto &block = blocks[id];
        if (!block.ifStatementTrue || !block.ifStatementFalse)
            return std::nullopt;
        const Way way{terms.size(), endOf(*block.ifStatementTrue), endOf(*block.ifStatementFalse)};
        ++entered[way.onTrue];
        ++entered[way.onFalse];
        ways.emplace(id, way);
        terms.push_back(Term{Term::Kind::Test, id, {}});
    }
    const auto onlyWay = [&](uint32_t id) { return id != entry && ways.contains(id) && entered[id] == 1; };
    const auto joined = [&](Way &at, Term term, uint32_t onTrue, uint32_t onFalse) {
        terms.push_back(term);
        at = Way{terms.size() - 1, onTrue, onFalse};
    };
    const auto fold = [&](Way &at) {
        for (const bool taken : {false, true}) {
            const uint32_t next = taken ? at.onTrue : at.onFalse, other = taken ? at.onFalse : at.onTrue;
            if (!onlyWay(next))
                continue;
            const Way way = ways.at(next);
            if (way.onTrue != other && way.onFalse != other)
                continue;
            if (way.onTrue == other)
                joined(at, Term{Term::Kind::Or, 0, {{{at.term, taken}, {way.term, false}}}}, other, way.onFalse);
            else
                joined(at, Term{Term::Kind::And, 0, {{{at.term, !taken}, {way.term, false}}}}, way.onTrue, other);
            ways.erase(next);
            --entered[other];
            return true;
        }
        if (at.onTrue == at.onFalse || !onlyWay(at.onTrue) || !onlyWay(at.onFalse))
            return false;
        const uint32_t whenTrue = at.onTrue, whenFalse = at.onFalse;
        const Way yes = ways.at(whenTrue), no = ways.at(whenFalse);
        const bool same = yes.onTrue == no.onTrue && yes.onFalse == no.onFalse;
        if (!same && (yes.onTrue != no.onFalse || yes.onFalse != no.onTrue))
            return false;
        joined(at, Term{Term::Kind::Choice, 0, {{{at.term, false}, {yes.term, false}, {no.term, !same}}}}, yes.onTrue, yes.onFalse);
        ways.erase(whenTrue);
        ways.erase(whenFalse);
        --entered[yes.onTrue];
        --entered[yes.onFalse];
        return true;
    };
    for (bool changed = true; changed;) {
        changed = false;
        for (const uint32_t id : loop.tests)
            if (ways.contains(id))
                while (fold(ways.at(id)))
                    changed = true;
    }

    const Way whole = ways.at(entry);
    const uint32_t wanted = first ? body : kLeft, unwanted = first ? kLeft : kAgain;
    const bool negated = whole.onFalse == wanted;
    if (ways.size() != 1 || (negated ? whole.onTrue : whole.onFalse) != unwanted || (!negated && whole.onTrue != wanted))
        return std::nullopt;
    condition.body = body;
    condition.whole = {whole.term, negated};
    return condition;
}

} // namespace Fission
