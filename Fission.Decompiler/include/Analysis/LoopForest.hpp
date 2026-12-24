//
// Created by Dottik on 22/12/2026.
//

#pragma once

#include "Analysis/InstructionEffects.hpp"
#include "Analysis/LoopCondition.hpp"
#include "Analysis/LoopInfo.hpp"
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "DenominatorAnalysis.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <bitset>
#include <cstdint>
#include <format>
#include <functional>
#include <iterator>
#include <optional>
#include <queue>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>

namespace Fission {

// Finds the loops of a function, which blocks each holds, where it goes on once left and what kind it is. Throws where the graph has
// loops no source could.
class LoopForest {
  public:
    // `relaid`: the analyzer laid the code out, so where a returning arm stands says nothing about the source.
    LoopForest(const AnalyzedFunction &func, bool relaid)
        : m_func(func), m_blocks(func.basicBlocks), m_relaid(relaid), m_idom(ImmediateDominators(func)), m_intervals(m_idom), m_inside(m_blocks.size()),
          m_seen(m_blocks.size()), m_marked(m_blocks.size()), m_reached(m_blocks.size()) {
        for (const auto &block : m_blocks)
            if (!OnlyJumps(block))
                m_lastCode = block.dwBlockId;
        FindCounted();
        FindNatural();
        SpreadBodies();
        BuildTable();
        for (uint32_t index = 0; index < m_loops.size(); ++index) {
            FindFollow(index);
            Classify(index);
        }
        FindTails();
    }
    LoopForest(const LoopForest &) = delete;
    LoopForest &operator=(const LoopForest &) = delete;

    static bool Prepares(LiftedOperation operation) {
        return operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT ||
               operation == LiftedOperation::FORGPREP_NEXT;
    }
    static bool EndsPass(LiftedOperation operation) { return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP; }

    [[nodiscard]] const LoopTable &Table() const { return m_table; }

    // the blocks jumping back to the loop's header, in code order
    [[nodiscard]] const std::vector<uint32_t> &JumpsBack(uint32_t loop) const { return m_loops[loop].back; }

    // the edges of conditional jumps back to a header that are no part of an `until`
    [[nodiscard]] const std::vector<std::pair<uint32_t, uint32_t>> &LooseJumpsBack() const { return m_loose; }

    // the loop a `break` in the block would leave: the innermost it is in, or the one it is run on the way out of
    [[nodiscard]] uint32_t OpenAt(uint32_t block) const { return m_open[block]; }

    // whether nothing but jumps lies between the two
    [[nodiscard]] bool LeadsTo(uint32_t from, uint32_t to) const {
        for (size_t hops = 0; hops <= m_blocks.size(); ++hops) {
            if (from == to)
                return true;
            if (!IsGlue(from))
                return false;
            from = m_blocks[from].successors.front();
        }
        return false;
    }

  private:
    struct Loop : LoopInfo {
        std::vector<uint32_t> members; // ascending
        std::vector<uint32_t> back;
        // how many loops with this header are inside it
        uint32_t holds = 0;
        // a counted loop whose body never gets to the latch
        bool once = false;
    };

    class Marks {
      public:
        explicit Marks(size_t size) : m_stamp(size, 0) {}
        void Clear() {
            if (++m_epoch != 0)
                return;
            std::ranges::fill(m_stamp, 0);
            m_epoch = 1;
        }
        [[nodiscard]] bool Has(uint32_t id) const { return m_stamp[id] == m_epoch; }
        // whether it was not marked yet
        bool Add(uint32_t id) { return std::exchange(m_stamp[id], m_epoch) != m_epoch; }

      private:
        std::vector<uint32_t> m_stamp;
        uint32_t m_epoch = 1;
    };

    const AnalyzedFunction &m_func;
    const std::vector<BasicBlock> &m_blocks;
    bool m_relaid;
    std::vector<int32_t> m_idom;
    DominatorIntervals m_intervals;
    Marks m_inside, m_seen, m_marked, m_reached;
    // jumps behind this block were appended to the code: they stand for an edge, not for a place in the source
    uint32_t m_lastCode = 0;
    std::vector<Loop> m_loops;
    LoopTable m_table;
    std::vector<uint32_t> m_open;
    std::vector<std::pair<uint32_t, uint32_t>> m_loose;
    // filled on first use
    std::vector<std::bitset<256>> m_live, m_cells;

    static bool OnlyJumps(const BasicBlock &block) {
        return block.lpHead && std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
                   return instruction.operation == LiftedOperation::NOP || instruction.operation == LiftedOperation::JUMP;
               });
    }

    [[nodiscard]] bool IsGlue(uint32_t id) const { return m_blocks[id].successors.size() == 1 && OnlyJumps(m_blocks[id]); }

    [[nodiscard]] bool Live(uint32_t id) const { return id < m_blocks.size() && m_blocks[id].lpHead && m_blocks[id].lpTail && DominatorReached(m_idom, id); }

    [[nodiscard]] bool Dominates(uint32_t ancestor, uint32_t block) const { return m_intervals.Dominates(ancestor, block); }

    // a branch on a condition, with two ways to go
    [[nodiscard]] bool IsTest(uint32_t id) const {
        const auto &block = m_blocks[id];
        return block.bTerminator == BlockTerminator::Conditional && block.successors.size() == 2 && block.ifStatementTrue && block.ifStatementFalse &&
               !Prepares(block.lpTail->operation);
    }

    [[nodiscard]] uint32_t PlaceOf(uint32_t id) const {
        if (id <= m_lastCode)
            return id;
        std::optional<uint32_t> from;
        for (const uint32_t pred : m_blocks[id].predecessors)
            if (Live(pred))
                from = (std::max)(from.value_or(0), pred);
        return from.value_or(id);
    }

    // the last of the blocks that stands in its place, or the first of them
    [[nodiscard]] uint32_t LastInPlace(const std::vector<uint32_t> &members) const {
        uint32_t last = members.front();
        for (const uint32_t id : members)
            if (id <= m_lastCode)
                last = (std::max)(last, id);
        return last;
    }

    // adds `from` and every block that gets to it without passing one already inside
    void Climb(uint32_t from, std::vector<uint32_t> &into) {
        std::vector<uint32_t> pending{from};
        while (!pending.empty()) {
            CheckDecompileDeadline();
            const uint32_t id = pending.back();
            pending.pop_back();
            if (!m_inside.Add(id))
                continue;
            into.push_back(id);
            for (const uint32_t pred : m_blocks[id].predecessors)
                if (Live(pred) && !m_inside.Has(pred))
                    pending.push_back(pred);
        }
    }

    void FindCounted() {
        std::vector<std::pair<uint32_t, uint32_t>> pairs; // prep, latch
        for (const auto &block : m_blocks) {
            if (!block.lpTail || !EndsPass(block.lpTail->operation))
                continue;
            const uint32_t latch = block.dwBlockId;
            const bool paired = block.loopHeader && Live(*block.loopHeader) && Prepares(m_blocks[*block.loopHeader].lpTail->operation);
            if (Live(latch) && (!paired || !Dominates(*block.loopHeader, latch)))
                throw DecompilerError(std::format("no loop begins where B{} ends one", latch));
            if (paired)
                pairs.emplace_back(*block.loopHeader, latch);
        }
        std::ranges::sort(pairs);
        for (const auto &block : m_blocks) {
            const uint32_t header = block.dwBlockId;
            if (!Live(header) || !Prepares(block.lpTail->operation))
                continue;
            Loop loop;
            for (const auto &pair : std::ranges::equal_range(pairs, header, {}, &std::pair<uint32_t, uint32_t>::first))
                loop.back.push_back(pair.second);
            if (loop.back.empty())
                throw DecompilerError(std::format("the loop B{} begins never ends", header));
            if (std::ranges::any_of(loop.back, [&](uint32_t id) { return Live(id); }))
                std::erase_if(loop.back, [&](uint32_t id) { return !Live(id); });
            loop.kind = block.lpTail->operation == LiftedOperation::FORNPREP ? LoopInfo::Kind::Numeric : LoopInfo::Kind::Generic;
            loop.header = header;
            loop.latch = loop.continueAt = loop.back.back();
            loop.members.push_back(header);
            m_inside.Clear();
            m_inside.Add(header);
            for (const uint32_t latch : loop.back)
                if (Live(latch))
                    Climb(latch, loop.members);
            if (const auto body = block.ifStatementFalse; body && Live(*body) && !m_inside.Has(*body) && Dominates(header, *body)) {
                // the prep skips to what follows, so all that only the body gets to is inside
                loop.once = true;
                std::vector<uint32_t> pending{*body};
                while (!pending.empty()) {
                    CheckDecompileDeadline();
                    const uint32_t id = pending.back();
                    pending.pop_back();
                    if (!m_inside.Add(id))
                        continue;
                    loop.members.push_back(id);
                    for (const uint32_t to : m_blocks[id].successors)
                        if (Dominates(*body, to) && !m_inside.Has(to))
                            pending.push_back(to);
                }
            }
            m_loops.push_back(std::move(loop));
        }
    }

    void FindNatural() {
        std::vector<uint32_t> countedAt(m_blocks.size(), LoopTable::kNone);
        for (uint32_t index = 0; index < m_loops.size(); ++index)
            countedAt[m_loops[index].header] = index;
        for (const auto &block : m_blocks) {
            const uint32_t header = block.dwBlockId;
            if (!Live(header))
                continue;
            std::vector<uint32_t> sources;
            for (const uint32_t pred : block.predecessors)
                if (Live(pred) && Dominates(header, pred) && !(EndsPass(m_blocks[pred].lpTail->operation) && m_blocks[pred].loopHeader == header))
                    sources.push_back(pred);
            if (sources.empty())
                continue;
            std::ranges::sort(sources, {}, [&](uint32_t id) { return std::pair{PlaceOf(id), id}; });
            Loop loop;
            loop.header = header;
            if (countedAt[header] == LoopTable::kNone) {
                loop.members.push_back(header);
            } else {
                loop.members = m_loops[countedAt[header]].members;
                loop.holds = 1;
            }
            m_inside.Clear();
            for (const uint32_t id : loop.members)
                m_inside.Add(id);
            for (const uint32_t source : sources) {
                std::vector<uint32_t> rest;
                Climb(source, rest);
                std::ranges::sort(rest);
                if (!rest.empty() && !loop.back.empty() && Nests(loop, rest)) {
                    m_loops.push_back(loop);
                    ++loop.holds;
                    loop.back.clear();
                }
                loop.members.insert(loop.members.end(), rest.begin(), rest.end());
                loop.back.push_back(source);
            }
            m_loops.push_back(std::move(loop));
        }
        for (auto &loop : m_loops)
            std::ranges::sort(loop.members);
    }

    // Whether `inner` is a loop of its own inside the one that also holds `rest`, ascending: it is left for one place there, or by returning.
    [[nodiscard]] bool Nests(const Loop &inner, const std::vector<uint32_t> &rest) {
        const auto inRest = [&](uint32_t id) { return std::ranges::binary_search(rest, id); };
        std::vector<uint32_t> into, out;
        for (const uint32_t id : inner.members)
            for (const uint32_t to : m_blocks[id].successors) {
                const bool stays = inRest(to);
                auto &ways = stays ? into : out;
                if ((stays || !m_inside.Has(to)) && !std::ranges::contains(ways, to))
                    ways.push_back(to);
            }
        return std::ranges::all_of(Landings(out, inner.header, LastInPlace(inner.members)), [&](uint32_t id) { return OnlyReturns(id); }) &&
               Meeting(into, inRest).has_value();
    }

    static bool Absorb(Loop &outer, const Loop &inner) {
        if (outer.header == inner.header ? outer.holds <= inner.holds : !std::ranges::binary_search(outer.members, inner.header))
            return false;
        if (std::ranges::includes(outer.members, inner.members))
            return false;
        std::vector<uint32_t> all;
        std::ranges::set_union(outer.members, inner.members, std::back_inserter(all));
        outer.members = std::move(all);
        return true;
    }

    // What never comes back to a latch is in no natural loop, so a body that always leaves has to be added to the loops around it.
    void SpreadBodies() {
        std::vector<uint32_t> once;
        for (uint32_t index = 0; index < m_loops.size(); ++index)
            if (m_loops[index].once)
                once.push_back(index);
        for (bool changed = !once.empty(); changed;) {
            changed = false;
            for (const uint32_t at : once)
                for (uint32_t other = 0; other < m_loops.size(); ++other) {
                    CheckDecompileDeadline();
                    if (other == at)
                        continue;
                    changed |= Absorb(m_loops[other], m_loops[at]);
                    changed |= Absorb(m_loops[at], m_loops[other]);
                }
        }
    }

    void BuildTable() {
        std::ranges::stable_sort(m_loops, [](const Loop &a, const Loop &b) {
            return a.members.size() != b.members.size() ? a.members.size() > b.members.size() : a.holds > b.holds;
        });
        m_table.innermost.assign(m_blocks.size(), LoopTable::kNone);
        for (uint32_t index = 0; index < m_loops.size(); ++index) {
            CheckDecompileDeadline();
            auto &loop = m_loops[index];
            const uint32_t around = m_table.innermost[loop.header];
            if (around != LoopTable::kNone)
                loop.parent = around;
            for (const uint32_t id : loop.members) {
                if (m_table.innermost[id] != around || !Dominates(loop.header, id))
                    throw DecompilerError(std::format("the loop at B{} overlaps another at B{}", loop.header, id));
                m_table.innermost[id] = index;
            }
            if (!Live(loop.back.back()))
                m_table.innermost[loop.back.back()] = index;
            m_table.loops.push_back(loop);
        }
        // how many loops each holds, then the numbers, handed out to a loop before those inside it
        std::vector<uint32_t> holds(m_loops.size(), 0);
        for (size_t index = m_loops.size(); index-- > 0;)
            if (m_loops[index].parent)
                holds[*m_loops[index].parent] += holds[index] + 1;
        std::vector<uint32_t> next(m_loops.size(), 0);
        uint32_t outside = 0;
        for (size_t index = 0; index < m_loops.size(); ++index) {
            auto &from = m_loops[index].parent ? next[*m_loops[index].parent] : outside;
            m_table.nesting.emplace_back(from, from + holds[index]);
            next[index] = from + 1;
            from += holds[index] + 1;
        }
    }

    [[nodiscard]] std::vector<uint32_t> WaysOut(uint32_t index) {
        std::vector<uint32_t> ways;
        m_seen.Clear();
        for (const uint32_t id : m_loops[index].members)
            for (const uint32_t to : m_blocks[id].successors)
                if (!m_table.Contains(index, to) && m_seen.Add(to))
                    ways.push_back(to);
        return ways;
    }

    // Where code entered at `from` first gets past what is laid out from `first` to `last`, or turns back ahead of it. What returns
    // from in between gets nowhere, and what is also entered around the loop's header `first` is past it wherever it was moved.
    [[nodiscard]] std::vector<uint32_t> Landings(const std::vector<uint32_t> &from, uint32_t first, uint32_t last) {
        std::vector<uint32_t> found, pending = from;
        m_seen.Clear();
        while (!pending.empty()) {
            CheckDecompileDeadline();
            const uint32_t id = pending.back();
            pending.pop_back();
            if (!m_seen.Add(id))
                continue;
            const bool appended = id > m_lastCode && IsGlue(id);
            bool lands = id <= first || (!appended && (id > last || !Dominates(first, id)));
            if (!lands) {
                for (const uint32_t to : m_blocks[id].successors) {
                    if (to <= first)
                        lands = true;
                    else
                        pending.push_back(to);
                }
            }
            if (lands)
                found.push_back(id);
        }
        std::ranges::sort(found);
        return found;
    }

    // The first block all code entered at `starts` comes to, leaving aside the paths that return. Looks no further than `within`.
    template <class Within> [[nodiscard]] std::optional<uint32_t> Meeting(const std::vector<uint32_t> &starts, const Within &within) {
        std::priority_queue<uint32_t, std::vector<uint32_t>, std::greater<>> ahead;
        m_seen.Clear();
        m_marked.Clear();
        for (const uint32_t start : starts)
            if (m_seen.Add(start))
                ahead.push(start);
        const auto settle = [&](uint32_t met) {
            m_reached.Clear();
            std::vector<uint32_t> pending{met};
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (!m_reached.Add(id))
                    continue;
                for (const uint32_t pred : m_blocks[id].predecessors)
                    if (m_marked.Has(pred) && !m_reached.Has(pred))
                        pending.push_back(pred);
            }
            return std::ranges::all_of(starts, [&](uint32_t start) { return m_reached.Has(start); }) ? std::optional{met} : std::nullopt;
        };
        while (ahead.size() > 1) {
            CheckDecompileDeadline();
            const uint32_t id = ahead.top();
            ahead.pop();
            m_marked.Add(id);
            for (const uint32_t to : m_blocks[id].successors) {
                if (Dominates(to, id) || !within(to))
                    continue;
                if (m_seen.Add(to))
                    ahead.push(to);
                else if (m_marked.Has(to))
                    return settle(to);
            }
        }
        return ahead.empty() ? std::nullopt : settle(ahead.top());
    }

    [[nodiscard]] bool OnlyReturns(uint32_t id) const {
        const auto &block = m_blocks[id];
        return block.successors.empty() && std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
                   return instruction.operation == LiftedOperation::NOP || instruction.operation == LiftedOperation::LOAD ||
                          instruction.operation == LiftedOperation::MOVE || instruction.operation == LiftedOperation::RETURN;
               });
    }

    // where a counted loop goes when its count is done
    [[nodiscard]] std::optional<uint32_t> ExitOf(const Loop &loop, uint32_t latch) const {
        if (!Live(latch))
            return m_blocks[loop.header].ifStatementTrue;
        for (const uint32_t to : m_blocks[latch].successors)
            if (to != loop.header)
                return to;
        return std::nullopt;
    }

    void FindFollow(uint32_t index) {
        auto &loop = m_loops[index];
        const auto ways = WaysOut(index);
        const uint32_t last = LastInPlace(loop.members);
        auto places = Landings(ways, loop.header, last);
        // the loop around it can end its pass in between where the code was moved
        const auto between = [&](uint32_t id) { return id > loop.header && id <= last && m_seen.Has(id); };
        const bool passes = loop.parent && (between(m_table.loops[*loop.parent].continueAt) || std::ranges::any_of(m_table.loops[*loop.parent].tests, between));
        std::optional<uint32_t> done;
        if (loop.IsCounted()) {
            done = ExitOf(loop, loop.latch);
            for (const uint32_t latch : loop.back)
                if (const auto exit = ExitOf(loop, latch); exit != done && (!exit || !done || (!LeadsTo(*exit, *done) && !LeadsTo(*done, *exit))))
                    throw DecompilerError(std::format("the loop at B{} is done at B{} as well as B{}", loop.header, loop.latch, latch));
            if (done && m_table.Contains(index, *done))
                done.reset();
            if (done && !std::ranges::binary_search(places, *done))
                places.insert(std::ranges::upper_bound(places, *done), *done);
        }

        const auto held = [&](uint32_t id) { return m_table.Contains(*loop.parent, id); };
        if (passes) {
            const uint32_t end = m_table.loops[*loop.parent].continueAt;
            const auto inPass = [&](uint32_t id) { return held(id) && (id == end || !Dominates(end, id)); };
            auto follow = Meeting(ways, inPass);
            // a way that leaves both loops meets nothing in the outer one
            if (std::vector<uint32_t> staying; !follow) {
                std::ranges::copy_if(ways, std::back_inserter(staying), held);
                follow = Meeting(staying, inPass);
            }
            if (follow && held(*follow) && !m_table.Contains(index, *follow)) {
                loop.follow = follow;
                return;
            }
        }

        // a loop inside another goes on inside it if it can
        bool inParent = false;
        if (loop.parent) {
            std::vector<uint32_t> inside;
            std::ranges::copy_if(places, std::back_inserter(inside), held);
            if (inside.empty() && !m_loops[*loop.parent].once)
                std::ranges::copy_if(ways, std::back_inserter(inside), held);
            if (!inside.empty()) {
                inParent = true;
                std::ranges::sort(inside);
                places = std::move(inside);
            }
        }
        const auto within = [&](uint32_t id) { return !inParent || held(id); };
        const auto meeting = [&]() -> std::optional<uint32_t> {
            for (const uint32_t place : places)
                if (std::ranges::all_of(places, [&](uint32_t other) { return LeadsTo(other, place); }))
                    return place;
            return Meeting(places, within);
        };
        loop.follow = meeting();
        if (!loop.follow && !places.empty()) {
            // a place that only returns is a `return` in the loop, unless there is no other
            std::vector<uint32_t> going;
            std::ranges::copy_if(places, std::back_inserter(going), [&](uint32_t id) { return id == done || !OnlyReturns(id); });
            if (!going.empty() && going.size() < places.size()) {
                places = std::move(going);
                loop.follow = meeting();
            }
            if (!loop.follow)
                loop.follow = Nearest(loop, places, done, last);
        }
        if (places.empty() && m_relaid && IsTest(loop.header) && m_table.LoopOf(loop.header) == index)
            for (const uint32_t to : m_blocks[loop.header].successors)
                if (!m_table.Contains(index, to))
                    loop.follow = to;
        if (loop.follow && (m_table.Contains(index, *loop.follow) || (loop.parent && !held(*loop.follow) && m_loops[*loop.parent].follow != loop.follow)))
            loop.follow.reset();
    }

    // Of places the ways out do not share, the one the loop's own test names, else the next in the code. The code at the others returns.
    [[nodiscard]] uint32_t Nearest(const Loop &loop, const std::vector<uint32_t> &places, std::optional<uint32_t> done, uint32_t last) const {
        if (done && std::ranges::binary_search(places, *done))
            return *done;
        for (const uint32_t test : {loop.header, loop.back.back()})
            for (const uint32_t to : m_blocks[test].successors)
                if (std::ranges::binary_search(places, to))
                    return to;
        const auto after = std::ranges::upper_bound(places, last);
        return after != places.end() ? *after : places.front();
    }

    void Classify(uint32_t index) {
        auto &loop = m_loops[index];
        if (!loop.IsCounted()) {
            loop.latch = loop.continueAt = loop.back.back();
            std::vector<uint32_t> tests;
            if (loop.follow) {
                tests = LastTests(index);
                // with no body at all, what the first test does not leave is an `until`
                const auto leaves = [&](uint32_t to) { return LeadsTo(to, *loop.follow); };
                const bool onlyTests = !tests.empty() && tests.back() == loop.header &&
                                       (tests.size() == 1 || std::ranges::none_of(m_blocks[loop.header].successors, leaves));
                const bool endsInTest = onlyTests || (!tests.empty() && IsTest(loop.latch));
                if (auto first = endsInTest ? std::vector<uint32_t>{} : FirstTests(index); !first.empty()) {
                    loop.kind = LoopInfo::Kind::While;
                    loop.tests = std::move(first);
                    tests.clear();
                } else if (!tests.empty()) {
                    loop.kind = LoopInfo::Kind::Repeat;
                    loop.latch = tests.front();
                    loop.continueAt = tests.back();
                    loop.tests.assign(tests.rbegin(), tests.rend());
                    loop.joinsAtTest = !Folds(loop.continueAt);
                }
            }
            for (const uint32_t from : loop.back)
                if (m_blocks[from].successors.size() > 1 && !std::ranges::contains(tests, from))
                    m_loose.emplace_back(from, loop.header);
        }
        m_table.loops[index] = loop;
    }

    [[nodiscard]] bool OneCondition(LoopInfo loop, LoopInfo::Kind kind, std::vector<uint32_t> tests) const {
        loop.kind = kind;
        loop.continueAt = tests.front();
        loop.tests = std::move(tests);
        return FoldLoopTests(m_blocks, loop).has_value();
    }

    // The tests all ways round the loop end in, the last one first and the one they are entered at last. Empty when they are no `until`.
    [[nodiscard]] std::vector<uint32_t> LastTests(uint32_t index) {
        const auto &loop = m_loops[index];
        // from these the next pass starts with nothing run on the way
        auto &round = m_inside;
        round.Clear();
        round.Add(loop.header);
        m_seen.Clear();
        std::vector<uint32_t> sources, pending = loop.back;
        while (!pending.empty()) {
            CheckDecompileDeadline();
            const uint32_t id = pending.back();
            pending.pop_back();
            if (!m_seen.Add(id))
                continue;
            if (id == loop.header || !IsGlue(id)) {
                sources.push_back(id);
                continue;
            }
            round.Add(id);
            for (const uint32_t pred : m_blocks[id].predecessors)
                if (Live(pred))
                    pending.push_back(pred);
        }
        const auto leaves = [&](uint32_t to) { return LeadsTo(to, *loop.follow); };
        std::optional<uint32_t> last;
        for (const uint32_t id : sources) {
            if (!IsTest(id) || m_table.LoopOf(id) != index)
                return {};
            const auto &to = m_blocks[id].successors;
            if ((round.Has(to[0]) && leaves(to[1])) || (round.Has(to[1]) && leaves(to[0])))
                last = (std::max)(last.value_or(0), id);
        }
        if (!last)
            return {};

        auto &taken = m_marked;
        taken.Clear();
        std::vector<uint32_t> tests;
        // tests with a way in from elsewhere, and those going round that are not taken yet
        size_t entered = 0, missing = sources.size();
        std::vector<size_t> whole;
        struct Taken {
            size_t waysIn = 0;
            bool folds = false;
        };
        boost::unordered_flat_map<uint32_t, Taken> state;
        std::priority_queue<uint32_t> above;
        above.push(*last);
        while (!above.empty()) {
            CheckDecompileDeadline();
            const uint32_t id = above.top();
            above.pop();
            if (taken.Has(id) || !IsTest(id) || m_table.LoopOf(id) != index)
                continue;
            const auto &next = m_blocks[id].successors;
            if (!std::ranges::all_of(next, [&](uint32_t to) { return taken.Has(to) || round.Has(to) || leaves(to); }))
                continue;
            taken.Add(id);
            tests.push_back(id);
            if (std::ranges::contains(sources, id))
                --missing;
            const bool folds = Folds(id);
            const auto waysIn = std::ranges::count_if(m_blocks[id].predecessors, [&](uint32_t pred) { return Live(pred); });
            state[id] = {static_cast<size_t>(waysIn), folds};
            ++entered;
            bool runsNothing = true;
            for (const uint32_t to : next)
                if (to != loop.header && taken.Has(to))
                    if (auto &test = state[to]; --test.waysIn == 0) {
                        --entered;
                        runsNothing &= test.folds;
                    }
            // only the block they are entered at may run anything of the body
            if (!runsNothing)
                break;
            if (entered == 1 && missing == 0)
                whole.push_back(tests.size());
            if (id == loop.header || !folds)
                continue;
            for (const uint32_t pred : m_blocks[id].predecessors)
                if (Live(pred))
                    above.push(pred);
        }
        for (; !whole.empty(); whole.pop_back()) {
            tests.resize(whole.back());
            if (OneCondition(loop, LoopInfo::Kind::Repeat, {tests.rbegin(), tests.rend()}))
                return tests;
        }
        return {};
    }

    // The tests of the one condition the loop opens with, which either leaves it or goes on to its body. Empty when it opens with none.
    [[nodiscard]] std::vector<uint32_t> FirstTests(uint32_t index) {
        const auto &loop = m_loops[index];
        auto &taken = m_marked;
        taken.Clear();
        std::vector<uint32_t> tests, ahead{loop.header};
        for (bool leaves = false;;) {
            CheckDecompileDeadline();
            std::optional<uint32_t> joins;
            size_t bodies = 0;
            for (const uint32_t id : ahead) {
                if (id != loop.header && std::ranges::any_of(m_blocks[id].predecessors, [&](uint32_t pred) { return Live(pred) && !taken.Has(pred); }))
                    continue;
                if (IsTest(id) && m_table.LoopOf(id) == index && Folds(id)) {
                    joins = id;
                    break;
                }
                ++bodies;
            }
            if (!joins || bodies > 1)
                return {};
            taken.Add(*joins);
            tests.push_back(*joins);
            std::erase(ahead, *joins);
            for (const uint32_t to : m_blocks[*joins].successors) {
                if (LeadsTo(to, *loop.follow))
                    leaves = true;
                else if (to == loop.header || !m_table.Contains(index, to))
                    return {};
                else if (!std::ranges::contains(ahead, to))
                    ahead.push_back(to);
            }
            if (leaves && ahead.size() == 1)
                return OneCondition(loop, LoopInfo::Kind::While, tests) ? tests : std::vector<uint32_t>{};
        }
    }

    static std::bitset<256> Written(const LiftedInstruction &instruction) {
        std::bitset<256> written;
        SSABuilder::ForEachWrite(instruction, [&](int reg) {
            if (reg >= 0 && reg < 256)
                written.set(static_cast<size_t>(reg));
        });
        return written;
    }

    // whether the debug info opens a local on one of the registers inside the block
    [[nodiscard]] bool OpensLocal(const BasicBlock &block, const std::bitset<256> &registers) const {
        const auto *code = m_func.lpLiftedFunction->instructions.data();
        const auto head = block.lpHead - code, tail = block.lpTail - code;
        return std::ranges::any_of(m_func.lpLiftedFunction->lpDeserialized->locvars, [&](const LuauLocalVar &local) {
            return registers.test(local.reg) && local.startpc > head && local.startpc <= tail;
        });
    }

    // Whether the block can stand inside a condition: all it computes is used once, in the order it was made, and by its test alone.
    [[nodiscard]] bool Folds(uint32_t id) {
        const auto &block = m_blocks[id];
        std::bitset<256> made;
        for (const auto *at = block.lpHead; at != block.lpTail; ++at)
            made |= Written(*at);
        if (made.any()) {
            if ((made & CellsIn(id)).any() || OpensLocal(block, made))
                return false;
            for (const uint32_t to : block.successors)
                if ((made & LiveInto(to)).any())
                    return false;
        }

        // registers whose value is still to be made, is read twice, or cannot be made here; tables with fields to be filled in
        std::bitset<256> wanted, twice, older, filled;
        const auto read = [&](const LiftedInstruction &instruction) {
            std::bitset<256> named;
            for (size_t index = 0; index < instruction.operands.size(); ++index) {
                const auto access = SSABuilder::GetRegisterAccess(instruction, index);
                const auto &operand = instruction.operands[index];
                if (operand.type != LiftedOperandType::Register || (access != AccessType::Read && access != AccessType::ReadWrite))
                    continue;
                if (named.test(operand.value.reg))
                    twice.set(operand.value.reg);
                named.set(operand.value.reg);
            }
            const auto reads = RegistersRead(instruction);
            twice |= wanted & reads;
            wanted |= reads;
        };
        read(*block.lpTail);
        for (const auto *at = block.lpTail; at != block.lpHead;) {
            --at;
            const auto operation = at->operation;
            const auto &ops = at->operands;
            switch (operation) {
            case LiftedOperation::NOP:
            case LiftedOperation::FASTCALL:
            case LiftedOperation::FASTPCALL:
            case LiftedOperation::FASTCALL1:
            case LiftedOperation::FASTCALL2:
            case LiftedOperation::FASTCALL2K:
            case LiftedOperation::FASTCALL3:
                continue;
            case LiftedOperation::CAPTURE:
                // a closure holds a variable, never a value on its way
                older |= RegistersRead(*at);
                read(*at);
                continue;
            case LiftedOperation::SETTABLE:
            case LiftedOperation::SETTABLEKS:
            case LiftedOperation::SETTABLEN:
            case LiftedOperation::SETLIST: {
                const uint8_t table = ops[operation == LiftedOperation::SETLIST ? 0 : 1].value.reg;
                if (!wanted.test(table))
                    return false;
                const bool readTwice = twice.test(table);
                read(*at);
                twice.set(table, readTwice);
                filled.set(table);
                continue;
            }
            default:
                break;
            }
            const auto writes = Written(*at);
            const bool method = operation == LiftedOperation::NAMECALL || operation == LiftedOperation::NAMECALLUDATA;
            if ((writes & wanted).none() || (writes & (twice | older)).any() || (writes.count() > 1 && !method))
                return false;
            if ((writes & filled).any() && operation != LiftedOperation::NEWTABLE && operation != LiftedOperation::DUPTABLE)
                return false;
            filled &= ~writes;
            wanted &= ~(writes | RegistersChanged(*at));
            // values waiting to be used stack up, so a register above holds one made later; a builtin alone is loaded after its arguments
            const bool loads = operation == LiftedOperation::GETIMPORT || operation == LiftedOperation::MOVE || operation == LiftedOperation::GETUPVAL;
            size_t lowest = 0;
            while (!writes.test(lowest))
                ++lowest;
            if (!loads && ((wanted & made) >> (lowest + 1)).any())
                return false;
            if (operation != LiftedOperation::CONDVALUE && ops.size() > 2 && ops[1].type == LiftedOperandType::Register &&
                ops[2].type == LiftedOperandType::Register && ops[1].value.reg > ops[2].value.reg)
                older.set(ops[2].value.reg);
            read(*at);
        }
        return filled.none() && (wanted & made).none();
    }

    // registers whose value the block or what runs after it may read
    [[nodiscard]] const std::bitset<256> &LiveInto(uint32_t id) {
        if (!m_live.empty())
            return m_live[id];
        m_live.resize(m_blocks.size());
        std::vector<std::bitset<256>> changed(m_blocks.size());
        std::vector<uint8_t> queued(m_blocks.size(), 0);
        std::vector<uint32_t> pending;
        for (const auto &block : m_blocks) {
            if (!Live(block.dwBlockId))
                continue;
            CheckDecompileDeadline();
            auto &live = m_live[block.dwBlockId];
            for (const auto *at = block.lpTail + 1; at != block.lpHead;) {
                --at;
                const auto changes = RegistersChanged(*at);
                live = (live & ~changes) | RegistersRead(*at);
                changed[block.dwBlockId] |= changes;
            }
            queued[block.dwBlockId] = 1;
            pending.push_back(block.dwBlockId);
        }
        while (!pending.empty()) {
            CheckDecompileDeadline();
            const uint32_t at = pending.back();
            pending.pop_back();
            queued[at] = 0;
            std::bitset<256> after;
            for (const uint32_t to : m_blocks[at].successors)
                after |= m_live[to];
            const auto live = m_live[at] | (after & ~changed[at]);
            if (live == m_live[at])
                continue;
            m_live[at] = live;
            for (const uint32_t pred : m_blocks[at].predecessors)
                if (Live(pred) && !std::exchange(queued[pred], 1))
                    pending.push_back(pred);
        }
        return m_live[id];
    }

    // registers a closure may share when the block is entered
    [[nodiscard]] const std::bitset<256> &CellsIn(uint32_t id) {
        if (!m_cells.empty())
            return m_cells[id];
        m_cells.resize(m_blocks.size());
        const auto &lifted = *m_func.lpLiftedFunction;
        if (SharedCells(lifted.instructions).none())
            return m_cells[id];
        std::vector<size_t> closedFrom(lifted.instructions.size(), 256);
        for (const auto &close : lifted.upvalueCloses)
            if (close.first >= 0 && static_cast<size_t>(close.first) < closedFrom.size())
                closedFrom[close.first] = (std::min)(closedFrom[close.first], static_cast<size_t>(close.second));
        std::vector<uint32_t> pending;
        for (const auto &block : m_blocks)
            if (Live(block.dwBlockId))
                pending.push_back(block.dwBlockId);
        std::ranges::reverse(pending);
        while (!pending.empty()) {
            CheckDecompileDeadline();
            const uint32_t from = pending.back();
            pending.pop_back();
            auto cells = m_cells[from];
            for (const auto *at = m_blocks[from].lpHead; at <= m_blocks[from].lpTail; ++at) {
                if (const size_t closed = closedFrom[static_cast<size_t>(at - lifted.instructions.data())]; closed < 256)
                    cells &= ~std::bitset<256>{} >> (256 - closed);
                if (at->operation == LiftedOperation::CAPTURE && at->operands.size() > 1 && EffectiveCaptureMode(*at) == LCT_REF)
                    cells.set(at->operands[1].value.reg);
            }
            for (const uint32_t to : m_blocks[from].successors)
                if ((cells & ~m_cells[to]).any()) {
                    m_cells[to] |= cells;
                    pending.push_back(to);
                }
        }
        return m_cells[id];
    }

    // Code run on the way out of a loop ends in a `break` of it, though it is no part of it.
    void FindTails() {
        m_open = m_table.innermost;
        for (uint32_t index = 0; index < m_loops.size(); ++index) {
            const auto &loop = m_loops[index];
            const uint32_t last = LastInPlace(loop.members);
            auto pending = WaysOut(index);
            m_seen.Clear();
            for (std::optional<uint32_t> around = index; around; around = m_loops[*around].parent) {
                const auto &outer = m_loops[*around];
                m_seen.Add(outer.header);
                m_seen.Add(outer.latch);
                m_seen.Add(outer.continueAt);
                if (outer.follow)
                    m_seen.Add(*outer.follow);
            }
            // a jump the loop is left through behind its end is laid out after it
            for (uint32_t &way : pending)
                while (way > last && way <= m_lastCode && IsGlue(way) && m_seen.Add(way))
                    way = m_blocks[way].successors.front();
            while (!pending.empty()) {
                CheckDecompileDeadline();
                const uint32_t id = pending.back();
                pending.pop_back();
                if (!Dominates(loop.header, id) || !m_seen.Add(id))
                    continue;
                auto &open = m_open[id];
                if (open == LoopTable::kNone || (m_loops[open].header == loop.header ? open < index : Dominates(m_loops[open].header, loop.header)))
                    open = index;
                const auto &next = m_blocks[id].successors;
                pending.insert(pending.end(), next.begin(), next.end());
            }
        }
    }
};

} // namespace Fission
