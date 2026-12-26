// Assert graph invariants after the full control-flow analysis pipeline.

#include "../Decompiler/IntegrationTestSupport.hpp"
#include "ASTLifter.hpp"
#include "Analysis/ProgramEquivalence.hpp"
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Deserializer.hpp"
#include "InstructionDecoder.hpp"
#include "Luau/Common.h"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-parameter"
#include "Luau/BytecodeBuilder.h"
#include "Luau/Compiler.h"
#pragma clang diagnostic pop

#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <cstring>
#include <map>
#include <memory>
#include <optional>
#include <queue>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {

    // Holds owning storage for every stage of the pipeline so the
    // non-owning pointers inside AnalyzedFunction / BasicBlock stay valid for the
    // lifetime of the test case.
    struct AnalyzedSnippet {
        std::optional<DeserializedBytecode> deserialized;
        std::unique_ptr<LiftedFunction> lifted;
        AnalyzedFunction analyzed;
    };

    void EnableLuauFFlagsOnce() {
        static bool enabled = false;
        if (enabled)
            return;
        enabled = true;
        for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
            if (std::strncmp(flag->name, "Luau", 4) == 0)
                flag->value = true;
    }

    std::unique_ptr<AnalyzedSnippet> CompileAndAnalyze(const std::string &source) {
        EnableLuauFFlagsOnce();

        auto snippet = std::make_unique<AnalyzedSnippet>();

        Luau::CompileOptions opts{};
        opts.optimizationLevel = 1;
        opts.debugLevel = 2;
        const auto compiled = Luau::compile(source, opts);

        Deserializer deserializer{};
        snippet->deserialized = deserializer.Deserialize(compiled);
        REQUIRE(snippet->deserialized.has_value());
        REQUIRE_FALSE(snippet->deserialized->functions.empty());

        Fission::InstructionDecoder decoder{};
        BytecodeLifter lifter{&decoder};
        snippet->lifted = std::make_unique<LiftedFunction>(lifter.LiftDeserializedBytecode(*snippet->deserialized));

        ControlFlowAnalyzer cfa{};
        snippet->analyzed = cfa.DetermineBasicBlocks(snippet->lifted.get());
        cfa.OptimizeGraph(snippet->analyzed);
        cfa.PruneUnreachable(snippet->analyzed);
        cfa.IdentifyStructures(snippet->analyzed);

        return snippet;
    }

    bool IsAlive(const BasicBlock &b) { return b.bType != BlockType::Dead && b.bType != BlockType::Error; }

    // Every alive block must hold valid instruction range.
    void CheckHeadTailValid(const AnalyzedFunction &f) {
        for (const auto &blk : f.basicBlocks) {
            if (!IsAlive(blk))
                continue;
            INFO("Block " << blk.dwBlockId << " type=" << BlockTypeToString(blk.bType) << " should have valid lpHead/lpTail");
            CHECK(blk.lpHead != nullptr);
            CHECK(blk.lpTail != nullptr);
            if (blk.lpHead && blk.lpTail)
                CHECK(blk.lpHead <= blk.lpTail);
        }
    }

    // Edge symmetry: every successor edge has a matching predecessor edge and vice versa.
    void CheckEdgeSymmetry(const AnalyzedFunction &f) {
        for (const auto &blk : f.basicBlocks) {
            if (!IsAlive(blk))
                continue;
            for (auto sid : blk.successors) {
                REQUIRE(sid < f.basicBlocks.size());
                const auto &s = f.basicBlocks[sid];
                INFO("Block " << blk.dwBlockId << " -> succ " << sid << " is missing the reverse edge in succ.predecessors");
                CHECK(std::find(s.predecessors.begin(), s.predecessors.end(), blk.dwBlockId) != s.predecessors.end());
            }
            for (auto pid : blk.predecessors) {
                REQUIRE(pid < f.basicBlocks.size());
                const auto &p = f.basicBlocks[pid];
                INFO("Block " << blk.dwBlockId << " <- pred " << pid << " is missing the reverse edge in pred.successors");
                CHECK(std::find(p.successors.begin(), p.successors.end(), blk.dwBlockId) != p.successors.end());
            }
        }
    }

    // Every alive block must be reachable from the entry block (id 0).
    void CheckReachability(const AnalyzedFunction &f) {
        if (f.basicBlocks.empty())
            return;
        std::set<uint32_t> seen;
        std::queue<uint32_t> q;
        seen.insert(0);
        q.push(0);
        while (!q.empty()) {
            const auto id = q.front();
            q.pop();
            for (auto sid : f.basicBlocks[id].successors) {
                if (seen.insert(sid).second)
                    q.push(sid);
            }
        }
        for (const auto &blk : f.basicBlocks) {
            if (!IsAlive(blk))
                continue;
            INFO("Block " << blk.dwBlockId << " type=" << BlockTypeToString(blk.bType) << " is alive but unreachable from entry");
            CHECK(seen.count(blk.dwBlockId) == 1u);
        }
    }

    // IfHeader blocks must always have both branch targets recorded.
    void CheckIfHeaderHasBranches(const AnalyzedFunction &f) {
        for (const auto &blk : f.basicBlocks) {
            if (blk.bType != BlockType::IfHeader)
                continue;
            INFO("IfHeader block " << blk.dwBlockId << " missing ifStatementTrue/ifStatementFalse");
            CHECK(blk.ifStatementTrue.has_value());
            CHECK(blk.ifStatementFalse.has_value());
            // Both branch targets must reference existing blocks and appear as successors.
            if (blk.ifStatementTrue.has_value()) {
                CHECK(*blk.ifStatementTrue < f.basicBlocks.size());
                CHECK(std::find(blk.successors.begin(), blk.successors.end(), *blk.ifStatementTrue) != blk.successors.end());
            }
            if (blk.ifStatementFalse.has_value()) {
                CHECK(*blk.ifStatementFalse < f.basicBlocks.size());
                CHECK(std::find(blk.successors.begin(), blk.successors.end(), *blk.ifStatementFalse) != blk.successors.end());
            }
        }
    }

    // LoopHeader/LoopLatch pairs must be mutually linked.
    void CheckLoopHeaderLatchPair(const AnalyzedFunction &f) {
        for (const auto &blk : f.basicBlocks) {
            if (blk.bType != BlockType::LoopHeader)
                continue;
            INFO("LoopHeader block " << blk.dwBlockId << " missing loopLatch");
            CHECK(blk.loopLatch.has_value());
            if (blk.loopLatch.has_value()) {
                REQUIRE(*blk.loopLatch < f.basicBlocks.size());
                const auto &latch = f.basicBlocks[*blk.loopLatch];
                INFO("LoopLatch " << *blk.loopLatch << " should point back to header " << blk.dwBlockId);
                CHECK(latch.loopHeader.has_value());
                if (latch.loopHeader.has_value())
                    CHECK(*latch.loopHeader == blk.dwBlockId);
            }
        }
    }

    // Return blocks terminate the function and must have no successors.
    void CheckReturnHasNoSuccessors(const AnalyzedFunction &f) {
        for (const auto &blk : f.basicBlocks) {
            if (blk.bType != BlockType::Return)
                continue;
            INFO("Return block " << blk.dwBlockId << " unexpectedly has successors");
            CHECK(blk.successors.empty());
            CHECK(blk.bTerminator == BlockTerminator::Return);
        }
    }

    // Block IDs must equal their index in the basicBlocks vector (LinkBasicBlocks relies on this).
    void CheckBlockIdsMatchIndices(const AnalyzedFunction &f) {
        for (size_t i = 0; i < f.basicBlocks.size(); ++i) {
            INFO("Block at vector index " << i << " has dwBlockId=" << f.basicBlocks[i].dwBlockId);
            CHECK(f.basicBlocks[i].dwBlockId == i);
        }
    }

    void RunStandardCoherenceChecks(const AnalyzedFunction &f) {
        CheckBlockIdsMatchIndices(f);
        CheckHeadTailValid(f);
        CheckEdgeSymmetry(f);
        CheckReachability(f);
        CheckReturnHasNoSuccessors(f);
        CheckIfHeaderHasBranches(f);
        CheckLoopHeaderLatchPair(f);
    }

    size_t CountBlocksByType(const AnalyzedFunction &f, BlockType t) {
        size_t n = 0;
        for (const auto &b : f.basicBlocks)
            if (b.bType == t)
                ++n;
        return n;
    }

} // namespace

TEST_CASE("CFG: empty function itself has entry as the return", "[CFG]") {
    auto snip = CompileAndAnalyze("return");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    // A bare `return` should collapse to a single block that is both entry and return.
    CHECK(CountBlocksByType(f, BlockType::Return) >= 1);
}

TEST_CASE("CFG: linear straight-line code has a single live block", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local a = 1
        local b = 2
        print(a + b)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    size_t alive = 0;
    for (const auto &b : f.basicBlocks)
        if (IsAlive(b))
            ++alive;
    INFO("Straight-line code should collapse to a single alive block after CFA optimization");
    CHECK(alive == 1u);
}

TEST_CASE("CFG: if/then without else produces a recognizable IfHeader", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local x = ...
        if x then
            print("a")
        end
        print("b")
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("Expected at least one IfHeader block for `if x then ... end`");
    CHECK(CountBlocksByType(f, BlockType::IfHeader) >= 1);
}

TEST_CASE("CFG: if/else has IfHeader with two distinct branch targets", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local x = ...
        if x then
            print("a")
        else
            print("b")
        end
        print("c")
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    REQUIRE(CountBlocksByType(f, BlockType::IfHeader) >= 1);

    for (const auto &b : f.basicBlocks) {
        if (b.bType != BlockType::IfHeader)
            continue;
        REQUIRE(b.ifStatementTrue.has_value());
        REQUIRE(b.ifStatementFalse.has_value());
        INFO("IfHeader true/false branches should be distinct blocks for an if/else");
        CHECK(*b.ifStatementTrue != *b.ifStatementFalse);
    }
}

TEST_CASE("CFG: while loop emits a LoopHeader/LoopLatch pair", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        while i < 10 do
            i = i + 1
        end
        print(i)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("`while` loop should produce at least one LoopHeader and one LoopLatch");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
}

TEST_CASE("CFG: numeric for loop is identified as a ForNumeric structure", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        for i = 1, 10 do
            print(i)
        end
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    bool sawNumericLoop = false;
    for (const auto &b : f.basicBlocks) {
        if ((b.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::ForNumericLoop)) != 0u) {
            sawNumericLoop = true;
            break;
        }
    }
    INFO("Expected at least one block flagged with LoopBlockFlags::ForNumericLoop");
    CHECK(sawNumericLoop);
}

TEST_CASE("CFG: generic for (pairs) is identified as a ForGeneral structure", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        for k, v in pairs({1, 2, 3}) do
            print(k, v)
        end
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    constexpr uint32_t anyGenericMask = static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop) | static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop_Pairs) |
                                        static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop_Indexed);
    bool sawGeneric = false;
    for (const auto &b : f.basicBlocks) {
        if ((b.dwBlockFlags & anyGenericMask) != 0u) {
            sawGeneric = true;
            break;
        }
    }
    INFO("Expected at least one block flagged as a ForGeneralLoop variant");
    CHECK(sawGeneric);
}

TEST_CASE("CFG: nested if statements both yield IfHeader blocks", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local a = ...
        local b = ...
        if a then
            if b then
                print("ab")
            else
                print("a only")
            end
        end
        print("done")
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("Two nested if statements should produce at least two IfHeader blocks");
    CHECK(CountBlocksByType(f, BlockType::IfHeader) >= 2);
}

TEST_CASE("CFG: early return inside `if` produces a reachable Return block", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local function f(x)
            if x then
                return 42
            end
            return 0
        end
        print(f(true))
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    // The lifter recurses into inner functions; check at least one of them
    // (or the main) ends up with two Return blocks (the early one + the tail one).
    auto countReturns = [](const AnalyzedFunction &fn) { return CountBlocksByType(fn, BlockType::Return); };
    bool anyHasTwoReturns = countReturns(f) >= 2;
    for (const auto &inner : f.innerFunctions)
        anyHasTwoReturns = anyHasTwoReturns || countReturns(inner) >= 2;

    INFO("Expected at least one function (main or inner) to expose 2 Return blocks");
    CHECK(anyHasTwoReturns);
}

TEST_CASE("CFG: every alive block has a defined terminator", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local s = 0
        for i = 1, 5 do
            if i % 2 == 0 then
                s = s + i
            else
                s = s - i
            end
        end
        print(s)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    for (const auto &b : f.basicBlocks) {
        if (!IsAlive(b))
            continue;
        INFO("Block " << b.dwBlockId << " has BlockTerminator::Error (terminator never set)");
        CHECK(b.bTerminator != BlockTerminator::Error);
    }
}

TEST_CASE("CFG: inner function CFAs satisfy the same invariants as main", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local function inner(x)
            if x > 0 then
                return x * 2
            end
            return -1
        end
        print(inner(5))
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    REQUIRE_FALSE(f.innerFunctions.empty());
    for (const auto &inner : f.innerFunctions) {
        RunStandardCoherenceChecks(inner);
    }
}

TEST_CASE("CFG: repeat-until loop produces LoopHeader/LoopLatch", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        repeat
            i = i + 1
        until i >= 10
        print(i)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("repeat-until should produce at least one LoopHeader and one LoopLatch");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
}

TEST_CASE("CFG: break inside while exits the loop correctly", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        while i < 100 do
            if i > 10 then
                break
            end
            i = i + 1
        end
        print(i)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    // The Luau compiler may merge `if cond then break end` into a single JUMPIF
    // when break is the last statement before the back-edge. The critical invariant
    // is that the IfHeader's exit branch reaches post-loop code (verified by reachability).
    INFO("`break` inside while should have LoopHeader and reachable Return");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);

    bool foundReturn = false;
    for (const auto &b : f.basicBlocks) {
        if (b.bType == BlockType::Return) {
            foundReturn = true;
            break;
        }
    }
    CHECK(foundReturn);
}

TEST_CASE("CFG: continue inside while jumps back to loop header", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        local s = 0
        while i < 10 do
            i = i + 1
            if i % 2 == 0 then
                continue
            end
            s = s + i
        end
        print(s)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("`continue` inside while should produce at least one LoopHeader/LoopLatch pair");
    INFO("(continue block may be merged with back-edge by the Luau compiler)");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
}

TEST_CASE("CFG: conditional break in a numeric for loop", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        for i = 1, 100 do
            if i * i > 50 then
                break
            end
        end
        print("done")
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    // The Luau compiler may merge the break into the if-condition.
    // Verify structural coherence and that post-loop code is reachable.
    bool foundReturn = false;
    for (const auto &b : f.basicBlocks) {
        if (b.bType == BlockType::Return) {
            foundReturn = true;
            break;
        }
    }
    CHECK(foundReturn);
}

TEST_CASE("CFG: nested loops (for inside while)", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local s = 0
        local outer = 0
        while outer < 3 do
            for inner = 1, 5 do
                s = s + inner
            end
            outer = outer + 1
        end
        print(s)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("nested while/for should produce at least 2 LoopHeader blocks");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 2);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 2);
}

TEST_CASE("CFG: if-elseif-else chain produces multiple IfHeaders", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local x = ...
        if x < 0 then
            print("neg")
        elseif x == 0 then
            print("zero")
        elseif x > 100 then
            print("large")
        else
            print("normal")
        end
        print("done")
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("if-elseif-elseif-else should produce at least 3 IfHeader blocks");
    CHECK(CountBlocksByType(f, BlockType::IfHeader) >= 3);
}

TEST_CASE("CFG: loop with if/else inside both branches runnable", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local s = 0
        for i = 1, 10 do
            if i % 2 == 0 then
                s = s + i
            else
                s = s - i
            end
        end
        print(s)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("for loop with if/else inside should have IfHeader and LoopHeader");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::IfHeader) >= 1);
}

TEST_CASE("CFG: break inside nested if inside while", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        local found = false
        while i < 100 do
            if i > 10 then
                if i % 7 == 0 then
                    found = true
                    break
                end
            end
            i = i + 1
        end
        print(found, i)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("nested if inside while should produce multiple IfHeader blocks");
    CHECK(CountBlocksByType(f, BlockType::IfHeader) >= 2);
}

TEST_CASE("CFG: two sequential while loops produce separate headers", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        while i < 5 do
            i = i + 1
        end
        local j = 0
        while j < 5 do
            j = j + 1
        end
        print(i, j)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("two sequential while loops should produce at least 2 LoopHeader blocks");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 2);
}

TEST_CASE("CFG: repeat-until with continue", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        local s = 0
        repeat
            i = i + 1
            if i % 2 == 0 then
                continue
            end
            s = s + i
        until i >= 10
        print(s)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("repeat-until with continue should have LoopHeader, LoopLatch");
    INFO("(continue block may be merged with back-edge by the Luau compiler)");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
}

TEST_CASE("CFG: multiple continues in a while loop", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        while i < 20 do
            i = i + 1
            if i % 2 == 0 then
                continue
            end
            local x = i * 3
            if x > 30 then
                continue
            end
            print(i)
        end
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("two continues in one loop should produce LoopHeader, LoopLatch");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
}

TEST_CASE("CFG: while true do break end", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        while true do
            if i > 10 then
                break
            end
            i = i + 1
        end
        print(i)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("`break` in while-true loop should still produce coherent CFG");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
    CHECK(CountBlocksByType(f, BlockType::Return) >= 1);
}

TEST_CASE("CFG: break in middle of loop body", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local i = 0
        while i < 100 do
            i = i + 1
            if i > 50 then
                break
            end
            print(i)
        end
        print("done")
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("break in the middle should still allow coherence");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 1);
    CHECK(CountBlocksByType(f, BlockType::LoopLatch) >= 1);
    CHECK(CountBlocksByType(f, BlockType::Return) >= 1);
}

TEST_CASE("CFG: triple-nested loops", "[CFG]") {
    auto snip = CompileAndAnalyze(R"(
        local s = 0
        for a = 1, 5 do
            local b = 0
            while b < a do
                b = b + 1
                repeat
                    s = s + b
                until s > 100
            end
        end
        print(s)
    )");
    const auto &f = snip->analyzed;

    REQUIRE_FALSE(f.basicBlocks.empty());
    RunStandardCoherenceChecks(f);

    INFO("triple-nested for/while/repeat loops should produce at least 3 LoopHeaders");
    CHECK(CountBlocksByType(f, BlockType::LoopHeader) >= 3);
    CHECK(CountBlocksByType(f, BlockType::Return) >= 1);
}

TEST_CASE("CFG: version parent chains thousands long resolve without overflowing", "[CFG]") {
    // Regression: VariableOf recursed once per parent link. One loop-carried register across
    // thousands of sequential loops links every version forward into a single chain, and
    // debug-local resolution reads the oldest versions first, overflowing the native stack
    // (observed as 0xC00000FD past ~13k loops at --debug 2). Resolution must be iterative
    // with path compression and return the ultimate root.
    ASTLifterFunctionState state{};
    constexpr int kChain = 60000;
    for (int i = 0; i < kChain; ++i)
        state.m_variableParent[SSARef{0, i}] = SSARef{0, i + 1};
    const SSARef root = state.VariableOf(SSARef{0, 0});
    CHECK(root.regIndex == 0);
    CHECK(root.version == kChain);
    // the read flattened the entry onto the root
    CHECK(state.m_variableParent[SSARef{0, 0}].version == kChain);
}

TEST_CASE("CFG: unreachable trailing instructions preserve returned value", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 7);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    SECTION("Dead predecessor cycle") { builder.emitAD(LOP_JUMPIF, 0, -1); }
    SECTION("Dead cleanup after return") {}
    builder.emitAD(LOP_LOADN, 0, 9);
    builder.endFunction(1, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("CFG: SETLIST with a shifted AUX start keeps its positions", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitABC(LOP_NEWTABLE, 0, 0, 0);
    builder.emitAux(3);
    builder.emitAD(LOP_LOADN, 1, 10);
    builder.emitAD(LOP_LOADN, 2, 20);
    builder.emitAD(LOP_LOADN, 3, 30);
    builder.emitABC(LOP_SETLIST, 0, 1, 4);
    builder.emitAux(2);
    builder.emitABC(LOP_GETTABLEN, 1, 0, 0);
    builder.emitABC(LOP_GETTABLEN, 2, 0, 1);
    builder.emitABC(LOP_GETTABLEN, 3, 0, 3);
    builder.emitABC(LOP_RETURN, 1, 4, 0);
    builder.endFunction(4, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("CFG: FORNPREP whose skip falls through enters an empty range once", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 1);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 10);
    builder.emitAD(LOP_FORNPREP, 1, 0);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_FORNLOOP, 1, -2);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(4, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("CFG: a jump to a FORNLOOP without back edge leaves the loop", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 12);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_FORNPREP, 1, 5);
    builder.emitAD(LOP_LOADN, 4, 5);
    builder.emitAD(LOP_JUMPIFLT, 3, 2);
    builder.emitAux(4);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_FORNLOOP, 1, 0);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2});
}

static void CheckDecompiles(Luau::BytecodeBuilder &builder) {
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    INFO(result.decompilationOutput);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("CFG: a FORNLOOP on a shifted register window repeats on its own registers", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 5);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_FORNPREP, 1, 3);
    builder.emitABC(LOP_ADD, 4, 3, 3);
    builder.emitABC(LOP_ADD, 0, 0, 4);
    SECTION("One register up") { builder.emitAD(LOP_FORNLOOP, 2, -3); }
    SECTION("One register down") { builder.emitAD(LOP_FORNLOOP, 0, -3); }
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: reachable fallthrough is rejected through decompiler API", "[CFG][Safety][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    SECTION("Entry falls through") {}
    SECTION("Jump bypasses return") {
        builder.emitAD(LOP_JUMP, 0, 1);
        builder.emitABC(LOP_RETURN, 0, 1, 0);
    }
    builder.emitAD(LOP_LOADN, 0, 9);
    builder.endFunction(1, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode());
    // Malformed control flow is a property of the input, so the boundary reports a rejected input
    // rather than an internal decompiler failure.
    CHECK(result.resultCode == DecompileResult::FailedToDeserialize);
}

TEST_CASE("Operands match on the bits their type gives a meaning", "[CFG]") {
    // identical functions folded differently between runs: a bool operand was compared with the stale bytes beside it
    const auto operand = [](int stale, LiftedOperandType type) {
        LiftedOperand made{};
        std::memset(&made.value, stale, sizeof(made.value));
        made.type = type;
        return made;
    };
    auto clean = operand(0x00, LiftedOperandType::ImmediateBool), dirty = operand(0xCD, LiftedOperandType::ImmediateBool);
    clean.value.imm.b = dirty.value.imm.b = true;
    CHECK(clean.Matches(dirty));
    CHECK(clean.Payload() == dirty.Payload());
    dirty.value.imm.b = false;
    CHECK_FALSE(clean.Matches(dirty));

    CHECK(operand(0x00, LiftedOperandType::ImmediateNil).Matches(operand(0xCD, LiftedOperandType::ImmediateNil)));

    auto first = operand(0x00, LiftedOperandType::Register), second = operand(0xCD, LiftedOperandType::Register);
    first.value.reg = second.value.reg = 7;
    CHECK(first.Matches(second));
    CHECK_FALSE(first.Matches(operand(0x07, LiftedOperandType::ImmediateInteger)));
}

static std::pair<DeserializedBytecode, std::unique_ptr<LiftedFunction>> LiftOnly(const std::string &source) {
    EnableLuauFFlagsOnce();
    Deserializer deserializer{};
    std::pair<DeserializedBytecode, std::unique_ptr<LiftedFunction>> program{*deserializer.Deserialize(Luau::compile(source, {1, 0})), nullptr};
    Fission::InstructionDecoder decoder{};
    BytecodeLifter lifter{&decoder};
    program.second = std::make_unique<LiftedFunction>(lifter.LiftDeserializedBytecode(program.first));
    return program;
}

static Fission::ProgramComparison::Program ProgramOf(const LiftedFunction &lifted) {
    return {lifted.instructions, lifted.upvalueCloses, lifted.lpDeserialized->constants};
}

TEST_CASE("Two programs run alike only when neither can loop alone", "[CFG][Equivalence]") {
    const auto looping = LiftOnly("local f = ... while f do local x = not f end print(f)");
    const auto plain = LiftOnly("local f = ... print(f)");
    const auto stored = LiftOnly("local f = ... if f then local x = not f end print(f)");
    CHECK_FALSE(Fission::ProgramComparison{ProgramOf(*looping.second), ProgramOf(*plain.second)}.RunsAlikeKnowingConstants(0, 0));
    CHECK_FALSE(Fission::ProgramComparison{ProgramOf(*plain.second), ProgramOf(*looping.second)}.RunsAlikeKnowingConstants(0, 0));
    CHECK(Fission::ProgramComparison{ProgramOf(*looping.second), ProgramOf(*looping.second)}.RunsAlikeKnowingConstants(0, 0));
    CHECK(Fission::ProgramComparison{ProgramOf(*stored.second), ProgramOf(*plain.second)}.RunsAlikeKnowingConstants(0, 0));
}

TEST_CASE("A way past the end of a captured local's scope is not the way through it", "[CFG][Equivalence]") {
    const auto program = LiftOnly("if ... then local x = 1 keep(function() x += 1 return x end) end print(1)");
    const auto &closes = program.second->upvalueCloses;
    REQUIRE_FALSE(closes.empty());
    const int32_t close = closes.front().first;
    const Fission::ProgramComparison comparison{ProgramOf(*program.second), ProgramOf(*program.second)};
    CHECK(Fission::ProgramComparison{comparison}.RunsAlike(close, close));
    CHECK_FALSE(Fission::ProgramComparison{comparison}.RunsAlike(close, close + 1));
}

TEST_CASE("What an equality test shows holds on the edge it is taken", "[CFG][Equivalence]") {
    const auto alike = [](const std::string &first, const std::string &second) {
        const auto a = LiftOnly(first), b = LiftOnly(second);
        return Fission::ProgramComparison{ProgramOf(*a.second), ProgramOf(*b.second)}.RunsAlikeKnowingConstants(0, 0);
    };
    CHECK(alike("local x = ... if x == 3 then local y = x keep(y) end", "local x = ... if x == 3 then local y = 3 keep(y) end"));
    CHECK_FALSE(alike("local x = ... if x ~= 3 then local y = x keep(y) end", "local x = ... if x ~= 3 then local y = 3 keep(y) end"));
    // 0 == -0, and 1 / x tells them apart
    CHECK_FALSE(alike("local x = ... if x == 0 then local y = x keep(y) end", "local x = ... if x == 0 then local y = 0 keep(y) end"));
}

TEST_CASE("CFG: a loop whose latch goes on at a copy of its body is one loop", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 5);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_FORNPREP, 1, 5);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_FORNLOOP, 1, 1);
    builder.emitAD(LOP_JUMP, 0, 2);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_FORNLOOP, 1, -2);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(4, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: two loop entries ahead of one body make one loop", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, true);
    builder.emitABC(LOP_PREPVARARGS, 0, 0, 0);
    builder.emitABC(LOP_GETVARARGS, 4, 2, 0);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 5);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_JUMPIF, 4, 2);
    builder.emitAD(LOP_FORNPREP, 1, 5);
    builder.emitAD(LOP_JUMP, 0, 2);
    builder.emitAD(LOP_LOADN, 0, 100);
    builder.emitAD(LOP_FORNPREP, 1, 2);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_FORNLOOP, 1, -2);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

// a function of one parameter in register 0, called with nil, 0 and 8; the main chunk returns what each call gave
static void CheckParameterized(Luau::BytecodeBuilder &builder, uint32_t function) {
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_NEWCLOSURE, 0, builder.addChildFunction(function));
    builder.emitABC(LOP_MOVE, 1, 0, 0);
    builder.emitABC(LOP_LOADNIL, 2, 0, 0);
    builder.emitABC(LOP_CALL, 1, 2, 2);
    builder.emitABC(LOP_MOVE, 2, 0, 0);
    builder.emitAD(LOP_LOADN, 3, 0);
    builder.emitABC(LOP_CALL, 2, 2, 2);
    builder.emitABC(LOP_MOVE, 3, 0, 0);
    builder.emitAD(LOP_LOADN, 4, 8);
    builder.emitABC(LOP_CALL, 3, 2, 2);
    builder.emitABC(LOP_RETURN, 1, 4, 0);
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: a for whose body moves its counter or limit runs the passes it ran", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 10);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_FORNPREP, 1, 6);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_LOADN, 4, 5);
    builder.emitAD(LOP_JUMPIFLT, 3, 2);
    builder.emitAux(4);
    SECTION("The counter") { builder.emitABC(LOP_ADD, 3, 3, 2); }
    SECTION("The limit") { builder.emitABC(LOP_SUB, 1, 1, 2); }
    builder.emitAD(LOP_FORNLOOP, 1, -6);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: a loop started in the one arm that stays keeps counting in its own variable", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(1, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_JUMPIF, 0, 1);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    builder.emitABC(LOP_MOVE, 2, 0, 0);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_LOADN, 4, 1);
    builder.emitAD(LOP_FORNPREP, 2, 7);
    builder.emitABC(LOP_ADD, 1, 1, 4);
    builder.emitAD(LOP_LOADN, 5, 5);
    builder.emitAD(LOP_JUMPIFLT, 4, 2);
    builder.emitAux(5);
    builder.emitABC(LOP_ADD, 4, 4, 3);
    builder.emitAD(LOP_FORNLOOP, 2, -6);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    builder.emitAD(LOP_LOADN, 1, -1);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    builder.endFunction(6, 0);
    CheckParameterized(builder, child);
}

TEST_CASE("CFG: a loop with two copies of its end is one loop", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 9);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_FORNPREP, 1, 8);
    builder.emitAD(LOP_LOADN, 4, 5);
    builder.emitAD(LOP_JUMPIFLT, 3, 4);
    builder.emitAux(4);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_FORNLOOP, 1, -5);
    builder.emitAD(LOP_JUMP, 0, 2);
    builder.emitABC(LOP_MUL, 0, 3, 4);
    builder.emitAD(LOP_FORNLOOP, 1, -8);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: a counter tested against itself does not hide its loop", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 4);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_FORNPREP, 1, 5);
    builder.emitABC(LOP_ADD, 0, 0, 3);
    builder.emitAD(LOP_JUMPIFEQ, 3, 2);
    builder.emitAux(3);
    builder.emitABC(LOP_ADD, 3, 0, 0);
    builder.emitAD(LOP_FORNLOOP, 1, -5);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(4, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: arms that end in one shared read of an open list each read their own", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(0, true);
    builder.emitABC(LOP_PREPVARARGS, 0, 0, 0);
    builder.emitABC(LOP_GETVARARGS, 0, 2, 0);
    builder.emitAD(LOP_JUMPIF, 0, 3);
    builder.emitAD(LOP_LOADN, 1, 3);
    builder.emitABC(LOP_GETVARARGS, 2, 0, 0);
    builder.emitAD(LOP_JUMP, 0, 2);
    builder.emitAD(LOP_LOADN, 1, 7);
    builder.emitABC(LOP_GETVARARGS, 2, 0, 0);
    builder.emitABC(LOP_RETURN, 1, 0, 0);
    builder.endFunction(3, 0);
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_NEWCLOSURE, 0, builder.addChildFunction(child));
    builder.emitABC(LOP_MOVE, 1, 0, 0);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitAD(LOP_LOADN, 3, 2);
    builder.emitABC(LOP_CALL, 1, 3, 4);
    builder.emitABC(LOP_MOVE, 4, 0, 0);
    builder.emitABC(LOP_LOADNIL, 5, 0, 0);
    builder.emitAD(LOP_LOADN, 6, 9);
    builder.emitABC(LOP_CALL, 4, 3, 4);
    builder.emitABC(LOP_RETURN, 1, 7, 0);
    builder.endFunction(7, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("CFG: what follows an inner loop may be laid out ahead of it", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 4, 1);
    builder.emitAD(LOP_LOADN, 5, 4);
    builder.emitAD(LOP_JUMPIFNOTLT, 1, 12); // 4: the outer test
    builder.emitAux(5);
    builder.emitABC(LOP_ADD, 1, 1, 4);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_JUMP, 0, 2);
    builder.emitABC(LOP_ADD, 0, 0, 1); // 9: after the inner loop
    builder.emitAD(LOP_JUMPBACK, 0, -7);
    builder.emitAD(LOP_JUMPIFNOTLT, 2, -3); // 11: the inner test
    builder.emitAux(1);
    builder.emitABC(LOP_ADD, 2, 2, 4);
    builder.emitAD(LOP_JUMPIFEQ, 2, -6);
    builder.emitAux(5);
    builder.emitAD(LOP_JUMPBACK, 0, -6);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(6, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

static std::string DecompiledFrom(Luau::BytecodeBuilder &builder) {
    CheckDecompiles(builder);
    Decompiler decompiler;
    return decompiler.DecompileVanillaBytecode(builder.getBytecode()).decompilationOutput;
}

TEST_CASE("CFG: a generic loop with its body away from its prep, or code ahead of its end, stays a loop", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    const auto table = [&] {
        builder.emitAD(LOP_LOADN, 0, 0);
        builder.emitAD(LOP_LOADN, 7, 1);
        builder.emitABC(LOP_NEWTABLE, 1, 0, 0);
        builder.emitAux(0);
        builder.emitAD(LOP_LOADN, 5, 3);
        builder.emitABC(LOP_SETTABLEN, 5, 1, 0);
        builder.emitABC(LOP_SETTABLEN, 5, 1, 1);
        builder.emitABC(LOP_MOVE, 2, 1, 0);
        builder.emitABC(LOP_LOADNIL, 3, 0, 0);
        builder.emitABC(LOP_LOADNIL, 4, 0, 0);
    };
    SECTION("Something else behind the prep") {
        table();
        builder.emitAD(LOP_FORGPREP, 2, 4);
        builder.emitABC(LOP_RETURN, 0, 2, 0);
        builder.emitABC(LOP_ADD, 0, 0, 7);
        builder.emitABC(LOP_ADD, 0, 0, 6);
        builder.emitAD(LOP_LOADN, 7, 100);
        builder.emitAD(LOP_FORGLOOP, 2, -4);
        builder.emitAux(2);
    }
    // the store ahead of the end runs before the first pass as well
    SECTION("A store ahead of the end") {
        table();
        builder.emitAD(LOP_FORGPREP, 2, 3);
        builder.emitABC(LOP_ADD, 0, 0, 7);
        builder.emitABC(LOP_ADD, 0, 0, 6);
        builder.emitAD(LOP_LOADN, 7, 100);
        builder.emitAD(LOP_LOADN, 7, 7);
        builder.emitAD(LOP_FORGLOOP, 2, -5);
        builder.emitAux(2);
    }
    SECTION("Both") {
        table();
        builder.emitAD(LOP_FORGPREP, 2, 4);
        builder.emitABC(LOP_RETURN, 0, 2, 0);
        builder.emitABC(LOP_ADD, 0, 0, 7);
        builder.emitABC(LOP_ADD, 0, 0, 6);
        builder.emitAD(LOP_LOADN, 7, 100);
        builder.emitAD(LOP_LOADN, 7, 7);
        builder.emitAD(LOP_FORGLOOP, 2, -5);
        builder.emitAux(2);
    }
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(8, 0);
    builder.setMainFunction(main);
    builder.finalize();
    const std::string output = DecompiledFrom(builder);
    CHECK(output.contains(" in v"));
}

TEST_CASE("CFG: a test that goes one way between a prep and its body does not take the loop apart", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitABC(LOP_NEWTABLE, 1, 0, 0);
    builder.emitAux(0);
    builder.emitABC(LOP_NEWTABLE, 2, 0, 0);
    builder.emitAux(0);
    builder.emitABC(LOP_NOT, 3, 1, 0);
    builder.emitAD(LOP_LOADN, 4, 3);
    builder.emitAD(LOP_LOADN, 5, 1);
    builder.emitAD(LOP_LOADN, 6, 1);
    SECTION("Whether a table is nil") {
        builder.emitAD(LOP_FORNPREP, 4, 6);
        builder.emitAD(LOP_JUMPXEQKNIL, 1, 5);
        builder.emitAux(0);
    }
    SECTION("Whether two tables are one") {
        builder.emitAD(LOP_FORNPREP, 4, 6);
        builder.emitAD(LOP_JUMPIFEQ, 1, 5);
        builder.emitAux(2);
    }
    SECTION("What a negation gives") {
        builder.emitAD(LOP_FORNPREP, 4, 6);
        builder.emitAD(LOP_JUMPIFEQ, 3, 5);
        builder.emitAux(1);
    }
    builder.emitAD(LOP_JUMP, 0, 1);
    builder.emitABC(LOP_RETURN, 6, 2, 0);
    builder.emitABC(LOP_ADD, 0, 0, 6);
    builder.emitAD(LOP_FORNLOOP, 4, -2);
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(7, 0);
    builder.setMainFunction(main);
    builder.finalize();
    const std::string output = DecompiledFrom(builder);
    CHECK(output.contains("for i = 1, 3 do"));
}

TEST_CASE("CFG: a test of a parameter between a prep and its body decides whether the loop runs", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(1, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 3);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitAD(LOP_LOADN, 4, 1);
    builder.emitAD(LOP_FORNPREP, 2, 6);
    builder.emitAD(LOP_JUMPXEQKNIL, 0, 2);
    builder.emitAux(0);
    builder.emitAD(LOP_JUMP, 0, 1);
    builder.emitABC(LOP_RETURN, 4, 2, 0);
    builder.emitABC(LOP_ADD, 1, 1, 4);
    builder.emitAD(LOP_FORNLOOP, 2, -2);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    builder.endFunction(5, 0);
    CheckParameterized(builder, child);
}

TEST_CASE("CFG: every list that shares an element holds it", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(1, false);
    builder.emitABC(LOP_NEWTABLE, 1, 0, 0);
    builder.emitAux(2);
    builder.emitAD(LOP_LOADN, 2, 5);
    builder.emitAD(LOP_JUMPIF, 0, 5);
    builder.emitAD(LOP_LOADN, 3, 6);
    builder.emitABC(LOP_SETLIST, 1, 2, 3);
    builder.emitAux(1);
    builder.emitABC(LOP_GETTABLEN, 4, 1, 0);
    builder.emitABC(LOP_RETURN, 4, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 7);
    builder.emitABC(LOP_SETLIST, 1, 2, 3);
    builder.emitAux(1);
    builder.emitABC(LOP_GETTABLEN, 4, 1, 0);
    builder.emitABC(LOP_RETURN, 4, 2, 0);
    builder.endFunction(5, 0);
    CheckParameterized(builder, child);
}

TEST_CASE("CFG: a loop table tells nested loops from loops side by side", "[CFG]") {
    const auto snippet = CompileAndAnalyze(R"LUA(
local a, b = ...
while a do
    for i = 1, 3 do
        repeat a = f(i) until a
        while b do b = f(i) end
    end
    for k in b do f(k) end
end
repeat a = f(a) until a
)LUA");
    const auto &table = snippet->analyzed.loopTable;
    REQUIRE(table.loops.size() == 6);
    for (uint32_t loop = 0; loop < table.loops.size(); ++loop)
        for (uint32_t block = 0; block < table.innermost.size(); ++block) {
            bool inside = false;
            for (std::optional<uint32_t> at = table.LoopOf(block); at && *at != Fission::LoopTable::kNone; at = table.loops[*at].parent)
                inside = inside || *at == loop;
            CHECK(table.Contains(loop, block) == inside);
        }
}

// Code with jumps to named places; a word of 0 behind a two-word instruction is its second one.
class LabelledCode {
  public:
    explicit LabelledCode(Luau::BytecodeBuilder &builder) : m_builder(builder) {}
    void Global(uint8_t reg, const char *name) {
        const auto constant = m_builder.addConstantString({name, std::strlen(name)});
        m_builder.emitABC(LOP_GETGLOBAL, reg, 0, 0);
        m_builder.emitAux(static_cast<uint32_t>(constant));
    }
    void Jump(LuauOpcode op, uint8_t reg, const char *to) {
        m_jumps.emplace_back(m_builder.emitLabel(), to);
        m_builder.emitAD(op, reg, 0);
    }
    void JumpWith(LuauOpcode op, uint8_t reg, const char *to, uint32_t second) {
        Jump(op, reg, to);
        m_builder.emitAux(second);
    }
    void Place(const char *name) { m_places[name] = m_builder.emitLabel(); }
    void Link() {
        for (const auto &[at, to] : m_jumps)
            REQUIRE(m_builder.patchJumpD(at, m_places.at(to)));
    }

  private:
    Luau::BytecodeBuilder &m_builder;
    std::vector<std::pair<size_t, std::string>> m_jumps;
    std::map<std::string, size_t> m_places;
};

TEST_CASE("A function that takes itself by value is itself in a merged register too", "[CFG][Closures][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    // function(n) if n <= 0 then return 0 end return 1 + self(n - 1) end
    const auto counts = builder.beginFunction(1, false);
    LabelledCode inner{builder};
    builder.emitAD(LOP_LOADN, 1, 0);
    inner.JumpWith(LOP_JUMPIFNOTLE, 0, "goes on", 1);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    inner.Place("goes on");
    builder.emitABC(LOP_GETUPVAL, 2, 0, 0);
    builder.emitAD(LOP_LOADN, 4, 1);
    builder.emitABC(LOP_SUB, 3, 0, 4);
    builder.emitABC(LOP_CALL, 2, 2, 2);
    builder.emitAD(LOP_LOADN, 4, 1);
    builder.emitABC(LOP_ADD, 1, 4, 2);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    inner.Link();
    builder.endFunction(5, 1);
    const auto main = builder.beginFunction(0, false);
    LabelledCode code{builder};
    builder.emitAD(LOP_LOADN, 0, 0);
    builder.emitAD(LOP_LOADN, 1, 5);
    builder.emitAD(LOP_LOADN, 4, 1);
    code.Place("loop");
    code.JumpWith(LOP_JUMPIFNOTLT, 0, "out", 4);
    builder.emitAD(LOP_NEWCLOSURE, 1, builder.addChildFunction(counts));
    builder.emitABC(LOP_CAPTURE, LCT_VAL, 1, 0);
    builder.emitABC(LOP_ADD, 0, 0, 4);
    code.Jump(LOP_JUMPBACK, 0, "loop");
    code.Place("out");
    builder.emitABC(LOP_MOVE, 2, 1, 0);
    builder.emitAD(LOP_LOADN, 3, 3);
    builder.emitABC(LOP_CALL, 2, 2, 2);
    builder.emitABC(LOP_RETURN, 2, 2, 0);
    code.Link();
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}

TEST_CASE("A merge an older value comes to through a loop keeps that value's variable", "[CFG][Regression][Integration]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    LabelledCode code{builder};
    code.Global(0, "print");
    code.Global(1, "tostring");
    code.Jump(LOP_JUMPIFNOT, 0, "short");
    code.Global(4, "type");
    code.Jump(LOP_JUMPIFNOT, 4, "away");
    builder.emitAD(LOP_LOADN, 2, 2);
    code.Global(3, GENERATE("print", "missing"));
    code.Jump(LOP_JUMPIF, 3, "call");
    code.Jump(LOP_JUMP, 0, "loop");
    code.Place("short");
    builder.emitAD(LOP_LOADN, 2, 2);
    code.Place("call");
    builder.emitABC(LOP_CALL, 1, 2, 2);
    builder.emitABC(LOP_MOVE, 5, 1, 0);
    code.Global(1, "type");
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitABC(LOP_ADD, 2, 2, 3);
    builder.emitAD(LOP_LOADN, 3, 2);
    code.JumpWith(LOP_JUMPIFLE, 3, "end", 2);
    code.Place("loop");
    builder.emitAD(LOP_LOADN, 3, 1);
    builder.emitABC(LOP_ADD, 2, 2, 3);
    builder.emitAD(LOP_LOADN, 3, 3);
    code.JumpWith(LOP_JUMPIFLT, 2, "loop", 3);
    code.Place("end");
    builder.emitABC(LOP_CALL, 1, 2, 2);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    code.Place("away");
    builder.emitABC(LOP_RETURN, 0, 1, 0);
    code.Link();
    builder.endFunction(7, 0);
    builder.setMainFunction(main);
    builder.finalize();
    CheckDecompiles(builder);
}
