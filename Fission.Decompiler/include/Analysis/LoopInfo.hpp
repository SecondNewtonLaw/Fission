//
// Created by Dottik on 22/12/2026.
//

#pragma once

#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace Fission {

// One loop as the control-flow analyzer settled it; blocks are named by id.
struct LoopInfo {
    enum class Kind : uint8_t {
        Numeric,
        Generic,
        // the header's own test leaves
        While,
        // the last test leaves or goes round again
        Repeat,
        // neither: `while true`
        Endless,
    };

    Kind kind = Kind::Endless;
    // where each pass starts; for a counted loop, the block ending in its FORNPREP or FORGPREP
    uint32_t header = 0;
    // where a pass ends: the FORNLOOP or FORGLOOP block, a Repeat's test, else the block jumping back
    uint32_t latch = 0;
    // where a `continue` goes: the latch, or the first block of a Repeat's test
    uint32_t continueAt = 0;
    // the code after the loop, where a `break` goes; none when only a return leaves it
    std::optional<uint32_t> follow;
    // the blocks of a While's or a Repeat's condition, the one it is entered at first
    std::vector<uint32_t> tests;
    // the block `continueAt` still runs code of the body, so what comes to it joins there: no `continue` goes to the middle of a block
    bool joinsAtTest = false;
    // the loop around it, by index
    std::optional<uint32_t> parent;

    [[nodiscard]] bool IsCounted() const { return kind == Kind::Numeric || kind == Kind::Generic; }
};

// What going to a block does to the loop being run.
enum class EdgeRole : uint8_t {
    Plain,
    Break,
    Continue,
    // out of the loop but not to its follow: to an outer loop, a return, or code run before a `break`
    Leaves,
};

// The loops of a function, a loop before those inside it. Any two are nested or apart; of several with one header, the one whose
// latch comes first in the code is the innermost.
struct LoopTable {
    static constexpr uint32_t kNone = UINT32_MAX;

    std::vector<LoopInfo> loops;
    // per block, the innermost loop it is in: header and latch are, as is what can reach the latch without leaving; a block that
    // only returns is not. Where nothing reaches the latch of a counted loop, all its body is.
    std::vector<uint32_t> innermost;
    // per loop, its number and the last one of a loop in it, counted so that what a loop holds follows it
    std::vector<std::pair<uint32_t, uint32_t>> nesting;

    [[nodiscard]] uint32_t LoopOf(uint32_t block) const { return block < innermost.size() ? innermost[block] : kNone; }

    [[nodiscard]] bool Contains(uint32_t loop, uint32_t block) const {
        const uint32_t at = LoopOf(block);
        return at != kNone && nesting[loop].first <= nesting[at].first && nesting[at].first <= nesting[loop].second;
    }

    [[nodiscard]] EdgeRole RoleOf(uint32_t loop, uint32_t to) const {
        const auto &around = loops[loop];
        if (around.follow == to)
            return EdgeRole::Break;
        if (to == around.continueAt || to == around.latch)
            return EdgeRole::Continue;
        return Contains(loop, to) ? EdgeRole::Plain : EdgeRole::Leaves;
    }
};

} // namespace Fission
