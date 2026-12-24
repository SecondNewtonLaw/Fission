//
// Created by Dottik on 15/12/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include "IntegrationTestSupport.hpp"
#include <Luau/BytecodeBuilder.h>
#include <Luau/Compiler.h>
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <string>

// decompiles with the obfuscated-program pruning on and checks the output behaves like the source
static std::string DeepPruned(const std::string &source, const int optimization = 1) {
    fuzz::EnableLuauFlags();
    const Luau::CompileOptions options{optimization, 2};
    const auto bytecode = Luau::compile(source, options);
    DecompilerSettings settings{DecompilerFlags::OmitFissionComments};
    settings.deepDeadArms = true;
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, settings);
    REQUIRE(result.resultCode == DecompileResult::Success);
    const auto &output = result.decompilationOutput;
    INFO(output);
    const auto prelude = Luau::compile(fuzz::kSemPreludes[0], options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(reconstructed.status == original.status);
    CHECK(reconstructed.trace == original.trace);
    return output;
}

TEST_CASE("Deep pruning keeps a store a closure reads after it", "[Decompiler][DeadArmPruner]") {
    DeepPruned(R"(
local x = 1
local f = function() return x end
x = 2
print(f())
)");
}

TEST_CASE("Deep pruning drops a dead loop that runs out on known values", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local q = 1
while q < 60 do
    q = q * 2
end
print("done")
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bwhile\b)")));
}

TEST_CASE("Deep pruning drops a dead chain of compound stores", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local function f(a)
    local count = 1
    count += 2
    count += 3
    return a
end
print(f(4))
)");
    INFO(out);
    CHECK(out.find("+=") == std::string::npos);
}

TEST_CASE("Deep pruning drops a block's dead local whose name the code after the block reuses", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local n = tonumber("2")
for i = 1, n do
    local count = 1
    count += 2
    count += 3
    print(i)
end
local count = n * 5
print(count)
)");
    INFO(out);
    CHECK(out.find("+= 2") == std::string::npos);
}

TEST_CASE("Deep pruning unwraps a one-pass loop whose bound the block computed", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local n = 0
n = n + 1
for i = 1, n do
    print(i)
end
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bfor\b)")));
}

TEST_CASE("Deep pruning drops a dead loop that fills fresh tables of its own", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local v0 = 0 v0 = v0
for k, v in {1, 2} do
    local r = 0.1 + 0.2
    local z = 1
    local q = v0 + 1
    while q < 442 do
        r = {}
        local a
        a = 71
        r[1] = a
        r[2] = 57
        local b = #r
        b = r[1]
        q *= 2
    end
end
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bwhile\b)")));
}

TEST_CASE("Deep pruning sees a forever loop store over a local before it reads it", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local v0 = 0 v0 = v0
local function f(a)
    local c = 0
    for i = 1, 9 do
        c += i
    end
    while true do
        if v0 == 0 then
            c = 0
            print(a, c)
            if a > 5 then
                return a
            end
            a += 1
        else
            return
        end
    end
end
print(f(3))
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bfor\b)")));
}

TEST_CASE("Deep pruning follows a fresh table a reused local takes", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local v0 = 0 v0 = v0
local function f(o)
    local c = 0
    for i = 1, 9 do
        local s = {22, 34, 21}
        local t = 0
        for j = 1, #s do
            t += s[j]
        end
        if t ~= 77 then
            print("dead1")
        end
        if 0 == v0 + 0 then
            c += i
            t = {[1] = 20}
            t[2] = 87
            if #t ~= 2 or t[1] ~= 20 then
                print("dead2")
            end
        else
            print("dead3")
        end
    end
    return o
end
print(f(3))
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bfor\b)")));
}

TEST_CASE("Deep pruning drops an arm's loop over locals nothing after the arm reads", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local v0 = 0 v0 = v0
local function g(a, b)
    local s = 1
    local q = a * 3
    if bit32.band(a, 4) ~= 0 then
        a = -a
        q = v0 + 1
        while q < 69 do
            q *= 2
            s = 1
        end
        a = a + 3
    end
    return a + b
end
print(g(1, 2), g(5, 2))
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bwhile\b)")));
}

TEST_CASE("Deep pruning runs a loop that builds tables with bracketed keys", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local function g(a, r)
    local e = {49, 27}
    local s = #e
    if r % 16 < 1 then
        e = 1
        s = 1
        while e < 79 do
            s = {}
            s[1] = 74
            s[2] = 87
            e *= 2
        end
        e = {}
        a = a + 1
    end
    return a
end
print(g(3, 0), g(3, 5))
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bwhile\b)")));
}

TEST_CASE("Deep pruning keeps a never-written local's value across a dispatcher whose closures read it", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local v0 = 0 v0 = v0
local s = 5
local f
while true do
    if s == 5 then
        f = function() return v0 + 1 end
        s = s * 2 + v0
    elseif s == 10 + v0 then
        print(f())
        s = 3
    elseif s == 3 then
        break
    end
end
print(s)
)");
    INFO(out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bwhile\b)")));
}

TEST_CASE("Deep pruning drops a store into a local no loop around it reads", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local function f(t)
    local w = 0
    local s = 0
    for i = 1, #t do
        local c = t[i] > 2
        if s > 100 then
            c = 0
            w = c
        end
        s += t[i]
    end
    return s
end
print(f({1, 2, 3, 4}))
)");
    INFO(out);
    CHECK(out.find("c = 0") == std::string::npos);
}

TEST_CASE("Deep pruning carries outer fields and loop totals into scoped arms and blocks", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local amount = 0
local set = {}
set.k = amount + 59
if amount == 0 then
    local marker = 1
    set.k = 80
    if set.k ~= 80 then print("dead field") end
end
local items = { amount * 3 + 1, 2, 3 }
local total = 0
do
    for i = 1, #items do
        total += items[i]
    end
    local result = total or false
    if result ~= 6 then print("dead sum") end
end
print(set.k, total)
)");
    INFO(out);
    CHECK(out.find("dead field") == std::string::npos);
    CHECK(out.find("dead sum") == std::string::npos);
}

TEST_CASE("Deep pruning follows plain stores to a local a call declared", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local class Box
    public x
end
local acc = Box({ x = 32 })
acc.x = 36
do
    local items = { 95, 67, 69 }
    acc = 0
    for i = 1, #items do
        acc += items[i]
    end
    if acc ~= 231 then
        print("dead call local")
    end
end
print("alive")
)");
    INFO(out);
    CHECK(out.find("dead call local") == std::string::npos);
}

TEST_CASE("Deep pruning constructs local classes from table locals", "[Decompiler][DeadArmPruner]") {
    const auto out = DeepPruned(R"(
local amount = 0
local class Box
    public x
end
local class Sum
    public x
    function __add(self, other)
        return self.x + other.x
    end
end
local point = { x = 29 }
do
    const box = Box(point)
    box.x = 37 - amount
    if box.x ~= 37 then print("dead field") end
end
do
    local point2 = { x = 29 }
    if Sum({ x = 70 }) + Sum(point2) ~= 99 then print("dead meta") end
end
print("alive")
)");
    INFO(out);
    CHECK(out.find("dead field") == std::string::npos);
    CHECK(out.find("dead meta") == std::string::npos);
}

TEST_CASE("Decompiler: an unread dead write after a jump does not clobber a live local", "[Decompiler][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(1, false);
    builder.emitAD(LOP_LOADN, 1, 20);
    builder.emitAD(LOP_LOADN, 2, 3);
    builder.emitAD(LOP_LOADN, 3, 4);
    builder.emitAD(LOP_JUMPIFNOT, 0, 3);
    builder.emitABC(LOP_ADD, 1, 2, 3);
    builder.emitAD(LOP_LOADN, 4, 0);
    builder.emitABC(LOP_RETURN, 4, 2, 0);
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    builder.endFunction(5, 0);
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_NEWCLOSURE, 0, static_cast<int16_t>(builder.addChildFunction(child)));
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(1, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::OmitFissionComments);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find("    v1 = ") == std::string::npos);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "", "local f=__integration_subject(); print(f(true), f(false))");
}

TEST_CASE("CFA: constant scratch guards and direct loop continues keep the loop", "[Decompiler][CFA][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitABC(LOP_LOADB, 5, 0, 0); // R5 = false
    builder.emitABC(LOP_NOT, 6, 5, 0);   // R6 = true
    builder.emitABC(LOP_NOT, 7, 6, 0);   // R7 = false, a guard branch on it is junk
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 4);
    const size_t loop = builder.emitLabel();
    const size_t headerJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFNOTLT, 1, 0);
    builder.emitAux(3);
    builder.emitAD(LOP_LOADN, 4, 1);
    builder.emitABC(LOP_ADD, 1, 1, 4);
    const size_t guardJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIF, 7, 0);
    builder.emitAD(LOP_LOADN, 4, 2);
    const size_t continueJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFEQ, 1, 0);
    builder.emitAux(4);
    builder.emitABC(LOP_ADD, 2, 2, 1);
    const size_t latchJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t exit = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 2, 2, 0);
    REQUIRE(builder.patchJumpD(headerJump, exit));
    REQUIRE(builder.patchJumpD(guardJump, loop));
    REQUIRE(builder.patchJumpD(continueJump, loop));
    REQUIRE(builder.patchJumpD(latchJump, loop));
    builder.endFunction(8, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "", "print(__integration_subject())");
}

TEST_CASE("CFA: nested loops sharing a latch and header keep their outer repeat", "[Decompiler][CFA][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 0);
    const size_t outerHeader = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 4, 3);
    const size_t outerExitJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFNOTLT, 1, 0);
    builder.emitAux(4);
    builder.emitAD(LOP_LOADN, 5, 1);
    builder.emitABC(LOP_ADD, 1, 1, 5);
    builder.emitAD(LOP_LOADN, 2, 0);
    const size_t innerHeader = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 4, 3);
    const size_t innerExitJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFNOTLT, 2, 0);
    builder.emitAux(4);
    builder.emitAD(LOP_LOADN, 5, 1);
    builder.emitABC(LOP_ADD, 2, 2, 5);
    builder.emitABC(LOP_ADD, 3, 3, 1);
    const size_t innerLatchJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t exit = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 3, 2, 0);
    REQUIRE(builder.patchJumpD(outerExitJump, exit));
    REQUIRE(builder.patchJumpD(innerExitJump, outerHeader));
    REQUIRE(builder.patchJumpD(innerLatchJump, innerHeader));
    builder.endFunction(8, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "", "print(__integration_subject())");
}


TEST_CASE("CFA: inverted loop test before its exit keeps the real exit", "[Decompiler][CFA][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_LOADN, 5, 2);
    const size_t entryJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t innerHeader = builder.emitLabel();
    const size_t innerBodyJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFLT, 2, 0);
    builder.emitAux(5);
    builder.emitLabel();
    builder.emitAD(LOP_LOADN, 7, 10);
    builder.emitABC(LOP_ADD, 2, 2, 7);
    const size_t innerExitJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t outerHeader = builder.emitLabel();
    const size_t outerBodyJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFLT, 1, 0);
    builder.emitAux(5);
    const size_t outerExitJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t outerBody = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 7, 1);
    builder.emitABC(LOP_ADD, 1, 1, 7);
    builder.emitAD(LOP_LOADN, 2, 0);
    const size_t outerBodyJumpInner = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t innerBody = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 7, 1);
    builder.emitABC(LOP_ADD, 2, 2, 7);
    const size_t innerLatchJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t outerExit = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 2, 2, 0);
    REQUIRE(builder.patchJumpD(entryJump, outerHeader));
    REQUIRE(builder.patchJumpD(innerBodyJump, innerBody));
    REQUIRE(builder.patchJumpD(innerExitJump, outerHeader));
    REQUIRE(builder.patchJumpD(outerBodyJump, outerBody));
    REQUIRE(builder.patchJumpD(outerExitJump, outerExit));
    REQUIRE(builder.patchJumpD(outerBodyJumpInner, innerHeader));
    REQUIRE(builder.patchJumpD(innerLatchJump, innerHeader));
    builder.endFunction(8, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "", "print(__integration_subject())");
}

TEST_CASE("CFA: a peeled outer loop body re-enters through its condition", "[Decompiler][CFA][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 0);
    builder.emitAD(LOP_LOADN, 5, 3);
    builder.emitAD(LOP_LOADN, 6, 2);
    const size_t entryJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t outerHeader = builder.emitLabel();
    const size_t outerBodyJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFLT, 1, 0);
    builder.emitAux(5);
    const size_t outerFalseJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t realBody = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 7, 1);
    builder.emitABC(LOP_ADD, 1, 1, 7);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitABC(LOP_ADD, 3, 3, 1);
    const size_t innerBody = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 7, 1);
    builder.emitABC(LOP_ADD, 2, 2, 7);
    const size_t innerLatchJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t innerHeader = builder.emitLabel();
    const size_t innerBodyJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFLT, 2, 0);
    builder.emitAux(6);
    const size_t innerExitJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t exit = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 3, 2, 0);
    const size_t peeledBody = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 7, 1);
    builder.emitABC(LOP_ADD, 1, 1, 7);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitABC(LOP_ADD, 3, 3, 1);
    const size_t peeledInnerJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t deadJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    REQUIRE(builder.patchJumpD(entryJump, peeledBody));
    REQUIRE(builder.patchJumpD(outerBodyJump, realBody));
    REQUIRE(builder.patchJumpD(outerFalseJump, exit));
    REQUIRE(builder.patchJumpD(innerLatchJump, innerHeader));
    REQUIRE(builder.patchJumpD(innerBodyJump, innerBody));
    REQUIRE(builder.patchJumpD(innerExitJump, outerHeader));
    REQUIRE(builder.patchJumpD(peeledInnerJump, innerHeader));
    REQUIRE(builder.patchJumpD(deadJump, peeledBody));
    builder.endFunction(8, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    DecompilerSettings settings{DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables};
    settings.deepDeadArms = true;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), settings);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(std::regex_search(result.decompilationOutput, std::regex(R"(while \w+ < 2 do)")));
    integration_test::CheckOutput(builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "", "print(__integration_subject())");
}
TEST_CASE("AST: an inline condition chain through split setup blocks keeps its else arm", "[Decompiler][AST][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(1, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 5);
    builder.emitABC(LOP_MOD, 3, 0, 2);
    builder.emitAD(LOP_LOADN, 2, 1);
    const size_t firstJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFEQ, 3, 0);
    builder.emitAux(2);
    builder.emitAD(LOP_LOADN, 2, 2);
    builder.emitABC(LOP_MOD, 3, 0, 2);
    builder.emitAD(LOP_LOADN, 2, 1);
    const size_t secondJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFNOTEQ, 3, 0);
    builder.emitAux(2);
    builder.emitAD(LOP_LOADN, 2, 4);
    builder.emitABC(LOP_MOD, 3, 0, 2);
    const size_t compare = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 0);
    const size_t thirdJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFEQ, 3, 0);
    builder.emitAux(2);
    const size_t elseLabel = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 1, 2);
    const size_t toEnd = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t bodyLabel = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 1, 1);
    const size_t endLabel = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    const size_t deadJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    REQUIRE(builder.patchJumpD(firstJump, bodyLabel));
    REQUIRE(builder.patchJumpD(secondJump, elseLabel));
    REQUIRE(builder.patchJumpD(thirdJump, bodyLabel));
    REQUIRE(builder.patchJumpD(toEnd, endLabel));
    REQUIRE(builder.patchJumpD(deadJump, compare));
    builder.endFunction(8, 0);
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_NEWCLOSURE, 0, static_cast<int16_t>(builder.addChildFunction(child)));
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(1, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(
        builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "",
        "local f = __integration_subject(); print(f(1), f(2), f(6), f(7), f(12))"
    );
}

TEST_CASE("CFA: a loop with chained conditional back-edges keeps its exit", "[Decompiler][CFA][Regression]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto child = builder.beginFunction(1, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 1);
    const size_t entryJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t header = builder.emitLabel();
    builder.emitABC(LOP_ADD, 1, 1, 3);
    builder.emitABC(LOP_ADD, 2, 2, 1);
    const size_t firstLatch = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 4, 2);
    const size_t firstBack = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFLT, 1, 0);
    builder.emitAux(4);
    builder.emitAD(LOP_LOADN, 4, 4);
    const size_t secondBack = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFLT, 1, 0);
    builder.emitAux(4);
    builder.emitABC(LOP_RETURN, 2, 2, 0);
    const size_t deadJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    REQUIRE(builder.patchJumpD(entryJump, header));
    REQUIRE(builder.patchJumpD(firstBack, header));
    REQUIRE(builder.patchJumpD(secondBack, header));
    REQUIRE(builder.patchJumpD(deadJump, firstLatch));
    builder.endFunction(8, 0);
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_NEWCLOSURE, 0, static_cast<int16_t>(builder.addChildFunction(child)));
    builder.emitABC(LOP_RETURN, 0, 2, 0);
    builder.endFunction(1, 0);
    builder.setMainFunction(main);
    builder.finalize();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(
        builder.getBytecode(), result.decompilationOutput, Luau::CompileOptions{1, 2}, "", "local f = __integration_subject(); print(f(0))"
    );
}

TEST_CASE("CFA: sequential identical loops keep their own entries", "[Decompiler][CFA][Regression]") {
    fuzz::EnableLuauFlags();
    const auto source = R"LUAU(
local out = {}
for i = 0, 31 do
    out[i] = string.char(i) .. string.format("%03d", i)
end
for i = 127, 255 do
    out[i] = string.char(i) .. string.format("%03d", i)
end
return #out .. ":" .. out[0] .. ":" .. out[127]
)LUAU";
    const Luau::CompileOptions options{1, 2};
    const auto bytecode = Luau::compile(source, options);
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, options, "", "print(__integration_subject())");
}
