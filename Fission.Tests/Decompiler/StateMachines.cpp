//
// Created by Dottik on 22/12/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include <catch2/catch_message.hpp>
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <string>
#include <utility>

static std::string DecompiledAlike(const std::string &source) {
    fuzz::EnableLuauFlags();
    const Luau::CompileOptions options{1, 0};
    Decompiler decompiler;
    auto result = decompiler.DecompileTestCode(
        source, DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops | DecompilerFlags::OptimizeIR, options
    );
    INFO(result.decompilationOutput);
    REQUIRE(result.resultCode == DecompileResult::Success);
    const auto prelude = Luau::compile("");
    CHECK(fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude).trace == fuzz::RunLuauTrace(Luau::compile(source, options), prelude).trace);
    return std::move(result.decompilationOutput);
}

TEST_CASE("A state that only names the next one is passed over", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function weave(items, left, note)
    local at, sum = 0, 0
    local step = 10
    while step ~= -1 do
        if step == 10 then
            if left then step = 20 else step = 30 end
        elseif step == 20 then
            at += 1
            sum += items[at]
            note("left", sum)
            if at == #items then step = 40 elseif sum > 6 then step = 30 else step = 20 end
        elseif step == 30 then
            at += 1
            sum -= items[at]
            note("right", sum)
            if at == #items then step = 40 elseif sum < 2 then step = 20 else step = 30 end
        elseif step == 40 then
            step = -1
        end
    end
    return sum
end
print(weave({ 4, 3, 5, 1, 2 }, true, print))
print(weave({ 4, 3, 5, 1, 2 }, false, print))
print(weave({ 9 }, true, print))
)LUA");
    INFO(output);
    CHECK(output.find("== 10") == std::string::npos);
    CHECK(output.find("40") == std::string::npos);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(elseif \w+ == \d)")));
}

TEST_CASE("A state machine that shows its state keeps every one", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function weave(n, left, note)
    local step = 10
    while step ~= -1 do
        note(step)
        if step == 10 then
            if left then step = 20 else step = 30 end
        elseif step == 20 then
            n -= 1
            if n < 0 then step = 40 elseif note(n) then step = 30 else step = 20 end
        elseif step == 30 then
            n -= 2
            if n < 0 then step = 40 elseif note(n) then step = 30 else step = 20 end
        elseif step == 40 then
            step = -1
        end
    end
    return n
end
print(weave(5, true, print))
print(weave(5, false, function(x) print(x) return x == 3 end))
)LUA");
    INFO(output);
    CHECK(output.find("40") != std::string::npos);
}

TEST_CASE("A flag set on the way out of a threaded loop is returned there", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function scan(bytes, total)
    local i, open = 1, false
    local s = 3
    while s ~= 0 do
        if s == 1 then
            total -= bytes[i]
            i += 1
            s = 3
        elseif s == 2 then
            if bytes[i] == 99 then
                s = 5
            else
                total += bytes[i]
                i += 1
                s = 3
            end
        elseif s == 3 then
            if i <= #bytes then s = 2 else s = 6 end
        elseif s == 5 then
            i += 1
            if i <= #bytes then
                s = 1
            else
                open = true
                s = 6
            end
        elseif s == 6 then
            s = 0
        end
    end
    return total, open
end
print(scan({ 1, 2, 3 }, 10))
print(scan({ 1, 99, 3 }, 10))
print(scan({ 1, 2, 99 }, 10))
print(scan({}, 10))
)LUA");
    INFO(output);
    CHECK(output.find("break") == std::string::npos);
    CHECK(output.find(", true") != std::string::npos);
    CHECK(output.find(", false") != std::string::npos);
}

TEST_CASE("A state loop a call runs in once leaves the call", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local T = setmetatable({}, { __index = function(_, k) return k end })
local mark = function(x) print("mark", x) return x end
local function mul(value, value2)
    local c = 37349
    repeat
        if c == 37349 then
            mark(5 + T[value])
            c = c + -33575
            break
        end
    until c == 3774
    return value2
end
local function le(value, value2)
    local c = 18624
    repeat
        while c == 18624 do
            mark(200 + T[value])
            c = c * 2 + -7154
        end
    until c == 30094
    return value2
end
print(mul(1, 2), le(3, 4), mul, le)
)LUA");
    INFO(output);
    CHECK(output.find("while") == std::string::npos);
    CHECK(output.find("repeat") == std::string::npos);
    CHECK(output.find("37349") == std::string::npos);
    CHECK(output.find("18624") == std::string::npos);
}

TEST_CASE("Loops over tables nothing else sees are dropped", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function check(x, n)
    local a, b, c = 0, 0, 1
    local h = x
    repeat
        c = {}
        for i = 1, 2 do
            c[i] = 92 - i * 21
        end
        c = 33
        a = a + 109
        h = h * 3 + n
    until not (h < 500)
    local k = 0
    while k < 3 do
        if h < a then
            h = h + 46
        end
        k = k + 1
        b = { 51, 28, 33 }
        local s = 0
        for i = 1, #b do
            s += b[i]
        end
        b = 0
    end
    return h, a
end
print(check(tonumber("3"), 4))
print(check(9, 1))
)LUA");
    INFO(output);
    CHECK(output.find("for i") == std::string::npos);
    CHECK(output.find("{") == std::string::npos);
}

TEST_CASE("Loops writing to a table under another name stay", "[Decompiler][StateMachine]") {
    DecompiledAlike(R"LUA(
local function aliased(flag)
    local a = { 1, 2, 3 }
    local b = a
    for i = 1, 3 do
        b[i] = i * 10
    end
    local c = { 1, 2 }
    local d = flag and c or a
    d[1] = 99
    for i = 1, 2 do
        d[2] = i
    end
    b = nil
    return table.concat(a, ","), table.concat(c, ",")
end
local function handed()
    local t, sink = { 1, 2 }, {}
    sink[1] = t
    for i = 1, 2 do
        t[i] = i + 5
    end
    local u = { 4 }
    local get = function() return u end
    for i = 1, 3 do
        u[i] = i * i
    end
    local v = { 7 }
    local w = v
    if #sink == 1 then
        w = { 8 }
    end
    for i = 1, 2 do
        w[1] = i
    end
    return sink[1][1] + sink[1][2], #get(), v[1], w[1]
end
local function swapped()
    local p, q = { 1 }, { 2 }
    p, q = q, p
    for i = 1, 2 do
        p[1] = i + 40
    end
    local r, s = p, p
    r[1] = 77
    return p[1], q[1], s[1]
end
print(aliased(true))
print(aliased(false))
print(handed())
print(swapped())
)LUA");
}

TEST_CASE("Nested counters of a state machine are numeric loops again", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function grid(n, note)
    local state, acc, row, column = 1, n, 0, 0
    while state ~= 0 do
        if state == 1 then
            row += 1
            column = 0
            if row > 3 then state = 0 else state = 2 end
        elseif state == 2 then
            column += 1
            acc += row * column
            if column < 3 then state = 2 else state = 1 end
        end
    end
    note("grid", acc)
    return acc
end
print(grid(4, print), grid(0, print))
)LUA");
    INFO(output);
    CHECK(output.find("while") == std::string::npos);
    CHECK(output.find("repeat") == std::string::npos);
    CHECK(output.find("= 1, 3 do") != std::string::npos);
}

TEST_CASE("One variable that counts several loops becomes one variable for each", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function run(note)
    local state, i, sum = 1, 0, 0
    while state ~= 0 do
        if state == 1 then i = 10 state = 2
        elseif state == 2 then if i >= 1 then state = 3 else state = 4 end
        elseif state == 3 then sum += i note("down", i) i -= 3 state = 2
        elseif state == 4 then note("end", i) i = 2 state = 5
        elseif state == 5 then if i < 9 then state = 6 else state = 7 end
        elseif state == 6 then if sum + i > 27 then state = 7 else note("up", i) state = 8 end
        elseif state == 8 then i += 2 state = 5
        elseif state == 7 then i = 5 state = 9
        elseif state == 9 then if i <= 4 then state = 10 else state = 11 end
        elseif state == 10 then note("never", i) i += 1 state = 9
        elseif state == 11 then note("last", i, sum) state = 0
        end
    end
    return sum
end
print(run(print))
)LUA");
    INFO(output);
    CHECK(output.find("= 10, 1, -3 do") != std::string::npos);
    CHECK(output.find("= 2, 8, 2 do") != std::string::npos);
    CHECK(output.find("never") == std::string::npos);
    CHECK(output.find("while") == std::string::npos);
    CHECK(output.find("repeat") == std::string::npos);
}

TEST_CASE("Stores nothing reads go with the values only they need", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function noisy(items, note)
    local state, last, spare, seen = 11, 0, nil, nil
    while state ~= 0 do
        if state == 11 then
            spare = { 7001 }
            spare[2] = 7002
            last = items[1] + 1
            state = 12
        elseif state == 12 then
            spare = 7003
            seen = spare * 7004
            note("mid", last)
            state = 13
        elseif state == 13 then
            seen = last
            last = seen * 2
            state = 0
        end
    end
    return last
end
print(noisy({ 5 }, print), noisy({ -2 }, print))
)LUA");
    INFO(output);
    CHECK(output.find("700") == std::string::npos);
}

TEST_CASE("A dead store of a value whose making shows keeps what shows", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function kept(source, count)
    local state, last, place = 5, nil, nil
    while state ~= 0 do
        if state == 5 then
            last = source + 1
            last = -(source.first and 28 or 35)
            place = source
            place.second = count
            state = count > 0 and 6 or 7
        elseif state == 6 then
            place = nil
            last = #source
            last = source.third
            state = 7
        elseif state == 7 then
            last = 2
            state = 0
        end
    end
    return last
end
local watched = setmetatable({}, {
    __add = function() print("add") return 1 end,
    __len = function() print("len") return 0 end,
    __index = function(_, key) print("get", key) end,
    __newindex = function(_, key, value) print("set", key, value) end,
})
print(kept(watched, 1), kept(watched, 0))
print((pcall(kept, print, 1)))
)LUA");
    INFO(output);
    CHECK(output.find(".second = ") != std::string::npos);
    CHECK(output.find(".third") != std::string::npos);
    CHECK(output.find(".first") != std::string::npos);
    CHECK(output.find(" + 1") != std::string::npos);
}

TEST_CASE("A state several paths enter is written once", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function route(items, note)
    local state, at, sum = 1, 0, 0
    while state ~= 0 do
        if state == 1 then
            at += 1
            if items[at] == nil then state = 5 elseif items[at] < 0 then state = 2 else state = 3 end
        elseif state == 2 then
            note("low", at)
            state = 4
        elseif state == 3 then
            note("high", at)
            state = 4
        elseif state == 4 then
            sum += items[at]
            note("sum", sum)
            state = 1
        elseif state == 5 then
            state = 0
        end
    end
    return sum
end
print(route({ 3, -1, 4 }, print), route({}, print))
)LUA");
    INFO(output);
    CHECK(output.find("repeat") == std::string::npos);
    CHECK(output.find("~= nil") != std::string::npos);
    CHECK(output.find("\"sum\"") == output.rfind("\"sum\""));
}

TEST_CASE("Two loops that share a test are nested again", "[Decompiler][StateMachine]") {
    const auto output = DecompiledAlike(R"LUA(
local function drain(source, note)
    local state, left, total, turns = 1, 3, 0, 0
    while state ~= 0 do
        if state == 1 then
            if left > 0 then state = 3 else state = 2 end
        elseif state == 2 then
            turns += 1
            note("turn", turns, total)
            if turns == source then state = 0 else left = 2 state = 3 end
        elseif state == 3 then
            left -= 1
            total += left * turns
            note("step", left)
            state = 1
        end
    end
    return total
end
print(drain(2, print), drain(1, print))
)LUA");
    INFO(output);
    CHECK(output.find(" > 0 do") != std::string::npos);
    CHECK(output.find("else") == std::string::npos);
}
