//
// Created by Dottik on 24/9/2026.
// Co-Created using Codex.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "ReplayDivergenceTestSupport.hpp"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <format>
#include <regex>
#include <string>
#include <utility>
#include <vector>

using replay_divergence::CheckSemanticParity;
using replay_divergence::CompileLevels;

TEST_CASE("Compiler audit: closures written in a constructor or a return stay there", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local backing = { value = 8 }
local proxy = setmetatable({}, { __index = function(_, key)
    return backing[key]
end, __newindex = function(_, key, assigned)
    backing[key] = assigned
end })
local list = { function() return 1 end, function() return 2 end }
local M = {}
function M.run()
    return 3
end
local function make(n)
    return function(extra)
        return n + extra
    end
end
proxy.value = 9
print(proxy.value, list[1](), list[2](), M.run(), make(2)(3)))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 2);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    for (const char *expected : {"__index = function(", "__newindex = function(", "return function(", ".run()"})
        CHECK(output.find(expected) != std::string::npos);
    CHECK(output.find("local function __index") == std::string::npos);
    CHECK(output.find("run = function") == std::string::npos);
}

TEST_CASE("Compiler audit: an elseif chain before a return keeps its chain and branch order", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function full(step)
    if step == 0 then
        print("zero")
    elseif step > 0 then
        print("up")
    else
        print("down")
    end
    return step
end
local function partial(step)
    if step == 0 then
        print("zero")
    elseif step > 0 then
        print("up")
    end
    return step
end
print(full(1), full(-1), full(0), partial(1), partial(-1), partial(0)))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    size_t chains = 0;
    for (auto at = output.find("elseif arg0 > 0 then\n        print(\"up\")"); at != std::string::npos;
         at = output.find("elseif arg0 > 0 then\n        print(\"up\")", at + 1))
        ++chains;
    CHECK(chains == 2);
    CHECK(output.find("not (arg0 > 0)") == std::string::npos);
}

TEST_CASE("Compiler audit: an empty while after a loop sharing the repeat header still tests its condition", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local t = setmetatable({}, { __index = function(_, key)
    print("get", key)
    return nil
end })
local rounds = 0
repeat
    while rounds > 5 do
        print("never")
    end
    while t.field do
    end
    rounds += 1
until rounds > 1
print(rounds))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: arms assigning a local before a shared return keep the assignment and the chain", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function advance(value, tag)
    print(tag)
    return value + tag
end
local function dispatch(selector)
    local result = 15
    if selector == 0 then
        result = advance(result, 0)
    elseif selector == 1 then
        result = advance(result, 1)
    elseif selector == 2 then
    else
        result = advance(result, 3)
    end
    return result
end
print(dispatch(0), dispatch(1), dispatch(2), dispatch(3)))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("elseif arg0 == 1 then\n        v1 = advance(v1, 1)") != std::string::npos);
    CHECK(output.find("return v2") == std::string::npos);
}

TEST_CASE("Compiler audit: a nested continue stays a continue instead of copying the loop tail", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(for i = 1, 4 do
    if i > 1 then
        if i == 2 then
            continue
        end
        print("a", i)
    end
    print("b", i)
end)LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("continue") != std::string::npos);
    CHECK(output.find("print(\"b\", i)") == output.rfind("print(\"b\", i)"));
    CHECK(output.find("else") == std::string::npos);
}

TEST_CASE("Compiler audit: a method defined after a mixed constructor stays a definition", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local obj = { value = 6, 6 }
function obj:bump(step)
    self.value += step
    return self.value
end
print(obj:bump(2), obj[1]))LUA";
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);

    const CompileLevels levels(1, 2);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(":bump(") != std::string::npos);
    CHECK(output.find("bump = function") == std::string::npos);
}

TEST_CASE("Compiler audit: a captured local reusing a register stays local in each loop iteration", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local getters = {}
for i = 1, 2 do
    local t = {}
    local x = tostring(i)
    t.f = function()
        return x
    end
    local u = { id = i }
    u.self = function()
        return u
    end
    getters[i] = u.self
end
print(getters[1]().id, getters[2]().id))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: a compound member assignment loads its target before the right-hand side runs", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local backing = { value = 2, 2 }
local proxy = setmetatable({}, { __index = function(ignored, key)
    print("get", key)
    return backing[key]
end, __newindex = function(ignored, key, assigned)
    print("set", key, assigned)
    backing[key] = assigned
end })
local function receiver()
    print("receiver")
    return proxy
end
local function operand(value)
    print("rhs", value)
    return value, 0
end
local total = 0
for outer = 1, 2 do
    for inner = 1, 4 do
        if inner % 2 == 0 then
            continue
        end
        receiver().value += operand(inner)
        total += backing.value
    end
end
local function capture(step)
    total += step
    return total, backing.value
end
print(capture(1))
return total, backing.value)LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: compound assignments to members, upvalues and globals keep their operator", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(X, K = 3, 1
local t = { v = 1, w = 2, 3, 4 }
local x, k = X, K
local function get()
    return t, x, k
end
t.v += x
t.w -= 1
t[k] *= x
t[2] //= 2
get().v += x
t.w = t.w + x
G = 1
G += 1
local total = 0
local function bump(step)
    total += step
    return total, tostring(step)
end
print(bump(2), t.v, t.w, t[1], t[2], G))LUA";
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 2);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    for (const char *expected :
         {"t.v += x", "t.w -= 1", "t[k] *= x", "t[2] //= 2", "get().v += x", "t.w = t.w + x", "G += 1", "total += ", "return total, tostring("})
        CHECK(output.find(expected) != std::string::npos);
}

TEST_CASE("Compiler audit: constructors passed as arguments or holding call results stay in place", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local backing = { value = 8 }
local proxy = setmetatable({}, { __index = function(_, key)
    return backing[key]
end })
local n = 0
local function tick()
    n += 1
    return n
end
local a = math.floor(tick() / 2)
local b = setmetatable({}, nil)
local c = rawlen({ 1, 2 })
local keyed = { k = tostring(1) }
local mixed = { k = tostring(2), 5 }
print({ k = { j = tick() } })
print({ k = tick() }, tick())
local s = { a = tick(), b = { c = tick() } }
print(rawlen({ tick(), tick() }), select("#", { k = tick() }))
print(proxy.value, a, b, c, keyed.k, mixed.k, mixed[1], s.a, s.b.c, n))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    for (const char *expected :
         {"setmetatable({}, {\n    __index = function(", "setmetatable({}, nil)", "rawlen({ 1, 2 })", "{ k = tostring(1) }", "{ k = tostring(2), 5 }",
          "print({ k = { j = tick() } })", "({ k = tick() }, tick())", "{ a = tick(), b = { c = tick() } }",
          "(rawlen({ tick(), tick() }), select(\"#\", { k = tick() }))"})
        CHECK(output.find(expected) != std::string::npos);
}

TEST_CASE("Compiler audit: a table built before a constructor is not moved after that constructor's raising fields", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local made = 0
local function make()
    made += 1
    error("make " .. made, 0)
end
local function build()
    local first = { -38, key = make(), 161 }
    local second = { data = (true).field, false, first(45) }
    return second
end
print(pcall(build))
print(made))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: a constructor field reading earlier locals folds without reading a later value", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local g = tonumber("1")
local t = { x = g }
g = tonumber("5")
local h = tonumber("2")
local u = { h, k = h }
h = tonumber("7")
local w = tonumber("3")
local r = { y = -w }
w = tonumber("8")
print(t.x, g, u[1], u.k, h, r.y, w))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    for (const char *expected : {R"(= \{ x = \w+ \})", R"(= \{ (\w+), k = \1 \})", R"(= \{ y = -\w+ \})"})
        CHECK(std::regex_search(output, std::regex(expected)));
}

TEST_CASE("Compiler audit: code after an if whose arm returns early runs on every path", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local ticks = 0
local function wait()
    ticks += 1
    if ticks > 3 then
        error("stop", 0)
    end
end
local function run(a, b)
    if a then
        print("a")
    else
        if b then
            return
        end
    end
    print("loop")
    while true do
        wait()
    end
end
local function once(a, b)
    if a then
        print("a")
    else
        if b then
            return
        end
    end
    for i = 1, 2 do
        print(i)
    end
end
print(pcall(run, true, false))
ticks = 0
print(pcall(run, false, false))
print(pcall(run, false, true))
once(true, false)
once(false, false)
once(false, true))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: returns copied into an elseif chain's arms converge after the chain", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function advance(value, tag)
    print(tag)
    return value + tag
end
local function dispatch(selector)
    local result = 16
    if selector == 0 then
        result = advance(result, 0)
    elseif selector == 1 then
        result = advance(result, 1)
    elseif selector == 2 then
        result = advance(result, 2)
    else
        result = advance(result, 3)
    end
    return result
end
print(dispatch(0), dispatch(1), dispatch(2), dispatch(3)))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);

    fuzz::EnableLuauFlags();
    {
        const CompileLevels levels(1, 1);
        const auto output = fuzz::FullDecompile(source).output;
        INFO(output);
        CHECK(output.find("local v1 = 16\n\n    if arg0 == 0 then\n        v1 = advance(v1, 0)\n    elseif arg0 == 1 then") != std::string::npos);
        CHECK(
            output.find("    elseif arg0 == 2 then\n        v1 = advance(v1, 2)\n    else\n        v1 = advance(v1, 3)\n    end\n\n    return v1\n") !=
            std::string::npos
        );
    }
    {
        const CompileLevels levels(2, 1);
        const auto output = fuzz::FullDecompile(source).output;
        INFO(output);
        constexpr auto inlined = "            -- Fission: INFO: inlined call to 'advance' (defined at line 1, bytecode ID 0)\n";
        CHECK(
            output.find(std::string("local v1 = 16\n\n    if arg0 == 0 then\n        do\n") + inlined + "            print(0)\n\n            v1 += 0\n        end\n    elseif arg0 == 1 then") !=
            std::string::npos
        );
        CHECK(output.find(std::string("    else\n        do\n") + inlined + "            print(3)\n\n            v1 += 3\n        end\n    end\n\n    return v1\n") != std::string::npos);
    }
}

TEST_CASE("Compiler audit: inlined calls are marked by the line info they keep", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local total = 0
local function step(n)
    local doubled = n * 2
    total = total + doubled
    print("step", doubled)
end
step(math.random(1, 3))
local r = (function(q)
    local t = q + 1
    return t * t
end)(total)
print(total, r))LUA";
    for (const int debug : {0, 1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    {
        const CompileLevels levels(2, 1);
        const auto output = fuzz::FullDecompile(source).output;
        INFO(output);
        CHECK(output.find("-- Fission: INFO: inlined call to 'step' (defined at line 2, bytecode ID 0)") != std::string::npos);
        CHECK(output.find("-- Fission: INFO: inlined call to an anonymous function (defined at line 8, bytecode ID 1)") != std::string::npos);
    }
    {
        const CompileLevels levels(2, 0);
        const auto output = fuzz::FullDecompile(source).output;
        INFO(output);
        CHECK(output.find("no line info (debug level 0)") != std::string::npos);
        CHECK(output.find("inlined call to") == std::string::npos);
    }
    {
        const CompileLevels levels(1, 1);
        const auto output = fuzz::FullDecompile(source).output;
        INFO(output);
        CHECK(output.find("inlined call to") == std::string::npos);
    }
}

TEST_CASE("Compiler audit: RecoverInline turns inlined bodies back into calls", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    const auto dispatch = R"LUA(local function advance(value, by)
    print(by)
    return value + by
end
local function dispatch(selector)
    local result = 16
    if selector == 0 then
        result = advance(result, 0)
    else
        result = advance(result, 3)
    end
    return result
end
print(dispatch(0), dispatch(1)))LUA";
    // the inlined body ends the function, carries the caller's return, folds into a condition, loses its closure to a later use, or
    // becomes a constructor that takes the caller's stores
    const std::vector<std::string> shapes{
        dispatch,
        "local function make()\n    return {}\nend\ntostring(1)\nreturn make()",
        "local function get()\n    return ({ x = 1 }).x\nend\nlocal a = get()\nif not get() then\n    print(a)\nend",
        "local f = function(a)\n    print(a)\nend\nprint(0)\nf(1)\nprint(type(f))",
        "local function make()\n    return {}\nend\nlocal t = make()\nt.a = print(1)\nprint(t.a)",
    };
    for (const auto &shape : shapes)
        for (const int debug : {1, 2})
            CheckSemanticParity(shape, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(dispatch).output;
    INFO(output);
    CHECK(output.find("-- Fission: INFO: call to 'advance' recovered from its inlined body\n        v1 = advance(v1, 0)\n") != std::string::npos);
    CHECK(output.find("v1 = advance(v1, 3)\n") != std::string::npos);
}

TEST_CASE("Compiler audit: a recovered call nested as an argument keeps the source shape", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    const auto source = "local function seed(x, z)\n    return (x * 7 + z) % 13\nend\nlocal function random(x, z)\n    return print(seed(x, z))\nend\n"
                        "random(tonumber(\"2\"), 3)\nlocal alias = random\nreturn alias(4, 5)";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("return print(seed(") != std::string::npos);
}

TEST_CASE("Compiler audit: inlined calls inside a larger expression are recovered", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    // the caller's multiply and return after each inlined body carry the callee's last line
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    const auto source = "local function outer(c)\n    local function amount()\n        assert(c.p, 'never')\n"
                        "        return if c.p.m < 0.1 then 0.1 else c.p.m / 92\n    end\n    local function scale()\n"
                        "        assert(c.p, 'never')\n        return math.clamp(c.p.m / 16, 0.1, 2)\n    end\n"
                        "    return function(t)\n        return math.sin(t) * amount() * scale()\n    end\nend\n"
                        "print(outer({ p = { m = 3 } })(1), outer({ p = { m = 0 } })(2))";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("* amount() * scale()") != std::string::npos);
}

TEST_CASE("Compiler audit: one-line closure factories inlined into each other recover as calls", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    // every body shares its line with the closure it returns, so no line names it; each closure it creates still does
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    std::string chain = "local function f0(x) return function() return x end end\n";
    for (int level = 1; level < 8; ++level)
        chain += std::format("local function f{0}(x) return function() local a, b = f{1}(x), f{1}(x + 1) return a() or b() end end\n", level, level - 1);
    chain += "print(f7(1)()())";
    auto minified = chain;
    std::ranges::replace(minified, '\n', ' ');
    const std::vector<std::string> shapes{
        chain,
        minified,
        "local function counter(n) return function() n = n + 1 return n end end\n"
        "local function pair() local a, b = counter(1), counter(10) return a() + b() + a() end\nprint(pair(), pair())",
        "local function mk(a, b) local s = a * b + 1 return function(y) return s + y end end\n"
        "local function use(v) local f, g = mk(v, 2), mk(3, v) return f(1) - g(2) end\nprint(use(4), use(-1))",
    };
    for (const auto &shape : shapes)
        for (const int debug : {0, 1, 2})
            CheckSemanticParity(shape, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    // each inlined copy printed the closures of the copies inside it: the output doubled with every level
    for (const auto &shape : {chain, minified}) {
        const auto output = fuzz::FullDecompile(shape).output;
        INFO(output);
        // a recovery adds a capture to the closure its callee creates, which the copies inlined into the next level lack
        for (int level = 0; level < 7; ++level)
            CHECK(std::regex_search(output, std::regex(std::format(R"(= f{0}\(\w+\), f{0}\(\w+ \+ 1\)\n)", level))));
        CHECK(output.size() < 12288);
    }
    const auto counters = fuzz::FullDecompile(shapes[2]).output;
    INFO(counters);
    CHECK(std::regex_search(counters, std::regex(R"(= counter\(1\), counter\(10\)|= counter\(1\)\n)")));
}

TEST_CASE("Compiler audit: closures a function creates of its own stay where it creates them", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    // the closure-creation evidence of a one-line body must not claim a function's own closures, nor bodies its lines already name
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    const auto unrolled = "local function run() local t = {} for i = 1, 3 do t[i] = function() return i * 2 end end return t end\n"
                          "local t = run()\nprint(t[1](), t[2](), t[3]())";
    const auto escaping = "local mk = function(x) return function() return x end end\nlocal list = { mk, mk(1), mk(2) }\n"
                          "print(list[1](3)(), list[2](), list[3]())";
    const auto lined = "local function f0(x)\n    return function()\n        return x\n    end\nend\n"
                       "local function f1(x)\n    return function()\n        local a, b = f0(x), f0(x + 1)\n        return a() or b()\n    end\nend\n"
                       "print(f1(1)())";
    for (const auto *shape : {unrolled, escaping, lined})
        for (const int debug : {0, 1, 2})
            CheckSemanticParity(shape, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto loops = fuzz::FullDecompile(unrolled).output;
    INFO(loops);
    CHECK(loops.find("recovered from its inlined body") == std::string::npos);
    const auto values = fuzz::FullDecompile(escaping).output;
    INFO(values);
    CHECK(std::regex_search(values, std::regex(R"(\{ (\w+), \1\(1\), \1\(2\) \})")));
    const auto calls = fuzz::FullDecompile(lined).output;
    INFO(calls);
    CHECK(calls.find("-- Fission: INFO: call to 'f0' recovered from its inlined body\n") != std::string::npos);
    CHECK(std::regex_search(calls, std::regex(R"(= f0\(\w+\), f0\(\w+ \+ 1\)\n)")));
}

TEST_CASE("Compiler audit: a short-circuit value of calls stays one expression", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = "local t = {}\nfunction t.x() print('x') return 1 end\nfunction t.y() print('y') return nil end\n"
                        "local a = t.x() and t.y()\nlocal b = t.y() or t.x()\nprint(a, b)\nassert(t.x() and t.x(), 'm')";
    for (const int optimization : {1, 2})
        CheckSemanticParity(source, optimization, 1);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(".x() and ") != std::string::npos);
    CHECK(output.find(".y() or ") != std::string::npos);
    CHECK(output.find("if ") == std::string::npos);
}

TEST_CASE("Compiler audit: a recovered call stored by an unfolded constructor runs once", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    const auto source = "local get = function()\n    return ({ x = 1 }).x\nend\nlocal t = { { 1 }, get(), y = get == print }\nprint(t[2])";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\{ \{ 1 \}, (\w+)\(\), y = \1 == print \})")));
    CHECK(output.find("[2] = anon") == std::string::npos);
}

TEST_CASE("Compiler audit: a closing if keeps its source arm order without copied returns", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(x)
    if x ~= nil then
        print(1)
    else
        print(2)
    end
end
local function g(x)
    if x == 1 then
        print(1)
    elseif x == 2 then
        print(2)
    else
        print(3)
    end
end
f(nil)
f(1)
g(1)
g(2)
g(3))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("if arg0 ~= nil then\n        print(1)\n    else\n        print(2)\n    end\nend") != std::string::npos);
    CHECK(
        output.find("if arg0 == 1 then\n        print(1)\n    elseif arg0 == 2 then\n        print(2)\n    else\n        print(3)\n    end\nend") !=
        std::string::npos
    );
    CHECK(output.find("return\n") == std::string::npos);
}

TEST_CASE("Compiler audit: a loop condition keeps a raising constructor after the index before it", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local seen = 0
local obj = setmetatable({}, { __index = function(_, key)
    seen += 1
    print("index", key)
    return {}
end })
local ok, message = pcall(function()
    repeat
    until obj[true][{ [nil] = ipairs, y = "hello" }]
end)
print(ok, seen)
ok = pcall(function()
    while obj[false][{ x = true, [nil] = true }] do
    end
end)
print(ok, seen))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: closures past the 256th function keep their own bodies", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local results = {}\n";
    for (int i = 0; i < 300; ++i)
        source += std::format("results[{}] = function(...) return {}, select('#', ...) end\n", i + 1, i);
    source += "local cases = { first = function(x) return x .. 'a' end, rest = function(...) return ... end }\n"
              "print(results[1](), results[257](1, 2), results[300](), cases.first('b'), cases.rest(4, 5))\n";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: a loop variable read inside a materialized boolean term keeps its name", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local parts = { { Name = "Torso", Anchored = false }, { Name = "Other", Anchored = false }, { Name = "Head", Anchored = true } }
local function run(speaker)
    for _, part in pairs(parts) do
        if speaker and part.Anchored == false and part.Name == "Torso" == false and part.Name == "Head" == false then
            print(part.Name)
        end
    end
end
run(true))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    // the materialized boolean term must still read the loop variable's field (name preserved).
    CHECK(output.find("v.Name == \"Torso\" == false") != std::string::npos);
}

TEST_CASE("Compiler audit: a self-referencing local function reassigned in a branch stays local", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f0()
    return f0
end
if not tonumber("1") then
    f0 = 5
end
print(f0 == f0(), rawget(_G, "f0")))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("local function f0()") != std::string::npos);
}

TEST_CASE("Compiler audit: an and-condition holding a constructor keeps its else arm", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local t = { [true] = 1 }
local function check(flag)
    if flag and (t[true] == { [math] = pairs }) then
    else
        print("else", flag)
    end
end
check(false)
check(true))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);

    const CompileLevels levels(1, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    // an empty arm at the end of a function compiles as the guard it amounts to
    CHECK(output.find("if arg0 and v1[true] == { [math] = pairs } then\n        return") != std::string::npos);
}

TEST_CASE("Compiler audit: inlined closures capture distinct arguments", "[Decompiler][ReplayRegress][Semantics]") {
    CheckSemanticParity(
        R"LUA(local function f(n)
    return function() return n end
end
return f(2)(), f(-1)())LUA",
        2, 2
    );
}

TEST_CASE("Compiler audit: variadic SETLIST after a value branch keeps every result", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(c)
    local function multi() return 7, 8, 9 end
    local t = {if c then 1 else 2, multi()}
    return t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: variadic SETLIST keeps preceding keyed and chunk stores", "[Decompiler][ReplayRegress][Semantics]") {
    const auto keyed = R"LUA(local function f(c)
    local function multi() return 7, 8, 9 end
    local t = {x = 5, if c then 1 else 2, multi()}
    return t.x, t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA";
    const auto chunked = R"LUA(local function f(c)
    local function multi() return 7, 8, 9 end
    local t = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, if c then 17 else 18, multi()}
    return t[16], t[17], t[18], t[19], t[20]
end
return f(true), f(false))LUA";
    CheckSemanticParity(keyed, 1, 1);
    CheckSemanticParity(keyed, 2, 2);
    CheckSemanticParity(chunked, 1, 1);
    CheckSemanticParity(chunked, 2, 2);
}

TEST_CASE("Compiler audit: variadic SETLIST keeps a stable computed key", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(c)
    local function multi() return 7, 8, 9 end
    local k = if c then "x" else "y"
    local t = {[k] = 5, if c then 1 else 2, multi()}
    return t.x, t.y, t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);
    CheckSemanticParity(
        R"LUA(local function f(c)
    local function multi() return 7, 8, 9 end
    local t = {[if c then "x" else "y"] = 5, if c then 1 else 2, multi()}
    return t.x, t.y, t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA",
        2, 2
    );
}

TEST_CASE("Compiler audit: variadic SETLIST keeps the stored key after a captured local changes", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(c)
    local k = if c then "x" else "y"
    local function change() k = "z"; return 1 end
    local function multi() return 7, 8, 9 end
    local t = {[k] = 5, if c then change() else 2, multi()}
    return t.x, t.y, t.z, t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: variadic SETLIST keeps a computed key with effects", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(c)
    local k = "x"
    local function key() k = "z"; return "x" end
    local function multi() return 7, 8, 9 end
    local t = {[key()] = 5, if c then 1 else 2, multi()}
    return t.x, t.z, t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: variadic SETLIST keeps a method call key", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(c)
    local calls = 0
    local object = {}
    function object:key() calls += 1; return "x" end
    local function multi() return 7, 8, 9 end
    local t = {[object:key()] = 5, if c then 1 else 2, multi()}
    return calls, t.x, t[1], t[2], t[3], t[4]
end
return f(true), f(false))LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: an O2 inlined return skips a numeric for natural exit", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function probe(limit)
    for i = 1, limit do
        if i == 2 then return 100 + i end
    end
    return -1
end
local limits = {3, 1}
print(probe(limits[1]), probe(limits[2])))LUA";
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: an O2 inlined return skips a generic for natural exit", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function probe(items)
    for _, value in ipairs(items) do
        if value == 2 then return 100 + value end
    end
    return -1
end
local items = {{1, 2, 3}, {1}}
print(probe(items[1]), probe(items[2])))LUA";
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: an O2 inlined nil return remains distinct from a loop break", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function probe(limit, stop)
    for i = 1, limit do
        if i == stop then break end
        if i == 2 then return nil end
    end
    return -1
end
local limits = {3, 3}
print(probe(limits[1], 4), probe(limits[2], 1)))LUA";
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: O2 inline exits keep pairs and custom iterator results", "[Decompiler][ReplayRegress][Semantics]") {
    const auto pairsSource = R"LUA(local function probe(items)
    for key, value in pairs(items) do
        if key == "hit" then return value end
    end
    return -1
end
local items = {{hit = 7}, {miss = 1}}
print(probe(items[1]), probe(items[2])))LUA";
    const auto customSource = R"LUA(local function iter(state, index)
    local nextIndex = index + 1
    if nextIndex > #state then return nil end
    return nextIndex, state[nextIndex]
end
local function probe(items)
    for _, value in iter, items, 0 do
        if value == 2 then return 100 + value end
    end
    return -1
end
local items = {{1, 2, 3}, {1}}
print(probe(items[1]), probe(items[2])))LUA";
    CheckSemanticParity(pairsSource, 2, 1);
    CheckSemanticParity(pairsSource, 2, 2);
    CheckSemanticParity(customSource, 2, 1);
    CheckSemanticParity(customSource, 2, 2);
}

TEST_CASE("Compiler audit: O2 nested for inline exits skip both natural paths", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function probe(limit)
    for i = 1, limit do
        for j = 1, limit do
            if i == 2 and j == 2 then return i * 10 + j end
        end
    end
    return -1
end
print(probe(3), probe(1)))LUA";
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
}

TEST_CASE("Compiler audit: a closure used only as an if-expression condition is truthy", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local calls = 0
local function choose()
    calls += 1
    return calls == 2
end
if choose() or (if choose() then function() end else nil) then
    while next({}) do
        print("body")
    end
    print("then")
else
    print("else")
end)LUA";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 1, 2);
    CheckSemanticParity(source, 2, 1);
    CheckSemanticParity(source, 2, 2);
    std::string capturingSource = source;
    capturingSource.replace(capturingSource.find("function() end"), sizeof("function() end") - 1, "function() return calls end");
    CheckSemanticParity(capturingSource, 1, 1);
    CheckSemanticParity(capturingSource, 1, 2);
    CheckSemanticParity(capturingSource, 2, 1);
    CheckSemanticParity(capturingSource, 2, 2);
}

TEST_CASE("Compiler audit: long call chains lift without expression depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local calls = 0\nlocal function f() calls += 1 return f end\nf";
    for (int i = 0; i < 70; ++i)
        source += "()";
    source += "\nprint(calls)";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 1);

    std::string methods = "local t = {count = 0}\nfunction t:step() self.count += 1 return self end\nt";
    for (int i = 0; i < 70; ++i)
        methods += ":step()";
    methods += "\nprint(t.count)";
    CheckSemanticParity(methods, 1, 1);
    CheckSemanticParity(methods, 2, 1);
    const auto ordered = "local function f(n) print(n) return f end\nf(1)(2)(3)";
    CheckSemanticParity(ordered, 1, 1);
    CheckSemanticParity(ordered, 2, 1);
}

TEST_CASE("Compiler audit: long unary chains lift without expression depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "print(";
    for (int i = 0; i < 70; ++i)
        source += "not ";
    source += "next({}))";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 1);
}

TEST_CASE("Compiler audit: right-nested binary chains lift without expression depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local x = tonumber('1')\nprint(";
    for (int i = 0; i < 70; ++i)
        source += "(x + ";
    source += "x";
    for (int i = 0; i < 70; ++i)
        source += ")";
    source += ")";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 1);
}

TEST_CASE("Compiler audit: constant-index table chains lift without expression depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local t = {}\nt[1] = t\nprint(t";
    for (int i = 0; i < 70; ++i)
        source += "[1]";
    source += " == t)";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 1);
}

TEST_CASE("Compiler audit: mixed unary and binary trees lift without expression depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local x = tonumber('1')\nprint(";
    for (int i = 0; i < 70; ++i)
        source += "-(x + ";
    source += "x";
    for (int i = 0; i < 70; ++i)
        source += ")";
    source += ")";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 1);
}

TEST_CASE("Compiler audit: mixed table and unary trees lift without expression depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local t = {}\nt[1] = t\nsetmetatable(t, {__unm = function(x) return x end})\nprint(";
    std::string expression = "t";
    for (int i = 0; i < 70; ++i)
        expression = "(-" + expression + ")[1]";
    source += expression + " == t)";
    CheckSemanticParity(source, 1, 1);
    CheckSemanticParity(source, 2, 1);
}

TEST_CASE("Compiler audit: nested table constructors keep distant SETLIST stores", "[Decompiler][ReplayRegress][Semantics]") {
    for (const int depth : {27, 70}) {
        std::string source = "local t = ";
        source.append(depth, '{');
        source += "1";
        source.append(depth, '}');
        source += "\nprint(t";
        for (int i = 0; i < depth; ++i)
            source += "[1]";
        source += ")";
        CheckSemanticParity(source, 1, 1);
        CheckSemanticParity(source, 2, 1);
    }
}

TEST_CASE("Compiler audit: alternating table reads and calls lift without depth loss", "[Decompiler][ReplayRegress][Semantics]") {
    for (const int depth : {35, 70}) {
        std::string source = "local t = {}\nt[1] = function() return t end\nprint(t";
        for (int i = 0; i < depth; ++i)
            source += "[1]()";
        source += " == t)";
        CheckSemanticParity(source, 1, 1);
        CheckSemanticParity(source, 2, 1);
    }
}

TEST_CASE("Compiler audit: a constant-folded argument never binds to a register of the caller", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const CompileLevels recover(fuzz::optimizationLevel, fuzz::debugLevel, DecompilerFlags::RecoverInline);
    const auto source = R"LUA(local function ack(m, n)
    if m == 0 then
        return n + 1
    elseif n == 0 then
        return ack(m - 1, 1)
    end
    return ack(m - 1, ack(m, n - 1))
end
print(ack(2, 3)))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1, DecompilerFlags::RecoverInline);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("ack(ack") == std::string::npos);
}

TEST_CASE("Compiler audit: a dead local's register reused by the next local stays its own binding", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function encode(entities, tick)
    local capacity = 16 + #entities * 32
    local buf = buffer.create(capacity)
    local bitCursor = 0
    buffer.writebits(buf, bitCursor, 4, 2)
    bitCursor += 4
    buffer.writebits(buf, bitCursor, 16, tick)
    bitCursor += 16
    local cursor = 4
    for i = 1, #entities do
        buffer.writeu8(buf, cursor, entities[i])
        cursor += 1
    end
    return buffer.len(buf), cursor
end
print(encode({ 1, 2, 3 }, 7)))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    // the constant start of a counter stays a declaration, and neither phase hides behind a do-block
    CHECK(output.find("0 + 4") == std::string::npos);
    CHECK(output.find("\n    do\n") == std::string::npos);
    CHECK(output.find("= 4\n") != std::string::npos);
}

TEST_CASE("Compiler audit: a negated comparison guarding the rest of a loop body is the source's if", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local names = { "a", "", "bc" }
local out = {}
for i = 1, #names do
    local length = #names[i]
    table.insert(out, length)
    if length > 0 then
        table.insert(out, names[i])
        table.insert(out, i)
    end
end
local skipped = 0
for i = 1, 3 do
    if names[i] == "" then
        continue
    end
    skipped += i
end
print(table.concat(out, ","), skipped))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("not (") == std::string::npos);
    CHECK(output.find(" > 0 then\n") != std::string::npos);
}

TEST_CASE("Compiler audit: a guarded call reassigning a declared local stays the source's if", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local cache = { a = 1 }
function make(k) return k .. "!" end
local function get(k)
    local hit = cache[k]
    if not hit then
        hit = make(k)
    end
    return hit
end
local function direct(k)
    local hit = cache[k] or make(k)
    print(hit)
    return hit
end
print(get("a"), get("b"), direct("c")))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    // the if form MOVEs the call's temporary into the local; only a declaration's `or` calls straight into it
    CHECK(output.find("if not ") != std::string::npos);
    CHECK(output.find("] or make(") != std::string::npos);
}

TEST_CASE("Compiler audit: a nested colon method keeps an outer parameter from becoming self", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local M = {}
M.__index = M
function M.new(effects, options)
    local set = setmetatable({ rate = options and options.Rate or 1 }, M)
    function set.Apply(self, name)
        return effects[name] + self.rate
    end
    return set
end
function M.Get(self, k) return self.rate + k end
local s = M.new({ burn = 3 }, { Rate = 2 })
print(s:Apply("burn"), s:Get(4)))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);
}

TEST_CASE("Compiler audit: a for-in generator read once stays in its loop header", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local active = { a = { t = 1 }, b = { t = 5 } }
local function step(dt)
    local expired = {}
    for subject, list in active do
        if list.t <= dt then
            table.insert(expired, subject)
        end
    end
    for _, s in expired do
        print(s)
    end
end
step(2))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 2);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(" in active do") != std::string::npos);
}
TEST_CASE("Compiler audit: an inlined upvalue read does not bind as the recovered call's argument", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local next = next
local function LookupTable(array)
    local Out = {}
    for _, Value in next, array do
        Out[Value] = true
    end
    return Out
end
local K = LookupTable({ "and", "break" })
local T = LookupTable({ "number", "string" })
print(K["and"], T.string, K.number))LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("LookupTable(v0)") == std::string::npos);
    CHECK(output.find("LookupTable(next)") == std::string::npos);
}
TEST_CASE("Compiler audit: a value that can error stays before an assignment target's computed key", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local t = {}
local function key() print("key") return 1 end
local function run(x)
    local v = #x
    t[key()] = v.n
end
print(pcall(run, true))
local Service = { flag = false }
local function set(on)
    Service.flag = on and "a" or "b"
end
set(true)
print(Service.flag))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(".flag = if arg0 then") != std::string::npos);
}
TEST_CASE("Compiler audit: a parameter default rewritten in place stays its own statement", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local S = { Offset = 0, Length = 10 }
function S.seek(self, len)
    len = len or 1
    self.Offset = math.clamp(self.Offset + len, 0, self.Length)
end
S:seek()
S:seek(4)
print(S.Offset))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(" = arg1 or 1\n") != std::string::npos);
}
TEST_CASE("Compiler audit: a constant argument the inlined body loads still recovers the call", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local function clamp(value, low, high)
    if value < low then
        return low
    elseif value > high then
        return high
    end
    return value
end
local function heal(actor)
    actor.health = clamp(actor.health + 40, 0, actor.maxHealth)
    return actor
end
print(heal({ health = 70, maxHealth = 100 }).health))LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(".health = clamp(") != std::string::npos);
}
TEST_CASE("Compiler audit: a call inlined into another inlined body recovers both calls", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local function seed(x, z, s)
    return (x * 7 + z * 3 + s * 5) % 11
end
local function wrap(x, z, s)
    return tostring(seed(x, z, s))
end
local function pick(x, z, dx)
    return wrap(x, z, dx ~= 0 and 2 or 3) .. "!"
end
print(pick(1, 2, 0), pick(3, 4, 1)))LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("wrap(arg0, arg1, if arg2 ~= 0 then 2 else 3)") != std::string::npos);
}
TEST_CASE("Compiler audit: a folded dispatch recovers with the arm its literal selects", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local function advance(value, tag)
    print(tag)
    return value + tag
end
local function dispatch(selector)
    local result = 3
    if selector == 0 then
        result = advance(result, 0)
    elseif selector == 1 then
        result = advance(result, 1)
    elseif selector == 2 then
        result = advance(result, 2)
    end
    return result
end
print(dispatch(0))
print(dispatch(2))
print(dispatch(-1)))LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
}
TEST_CASE("Compiler audit: an or-guarded arm stays an if past a hoisted loop local", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function part(name, size, position)
    local out = {}
    if name == "Wallpaper" or name == "Detached Wall" or name == "Support Column" then
        for _, face in {1, 2, 3, 4} do
            local uStart = if face == 1 then -position.X - size.X / 2
                else -position.Z - size.Z / 2
            out[#out + 1] = -uStart % 16
        end
        local trim = 3
        for _, side in {-1, 1} do
            if size.X >= size.Z then
                out[#out + 1] = trim * side
            end
        end
    end
    return out
end
print(#part("Wallpaper", {X = 2, Y = 1, Z = 1}, {X = 0, Y = 0, Z = 0}), #part("Floor", {X = 1, Y = 1, Z = 1}, {X = 0, Y = 0, Z = 0})))LUA";
    for (const int opt : {1, 2})
        CheckSemanticParity(source, opt, 1);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(1, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("until true") == std::string::npos);
}
TEST_CASE("Compiler audit: a mode arm returning under a comparison keeps its elseif chain", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function step(actor, world, delta)
    local budget = 3
    while budget > 0 do
        budget -= 1
        if actor.mode == 0 then
            actor.x += 1
        elseif actor.mode == 30 then
            actor.despawn = (actor.despawn or 0) + delta
            if actor.despawn > 5 then
                world.remove(actor)
                return actor
            end
        elseif actor.mode == 31 then
            local nextMode = world.scripted(actor, delta)
            if nextMode then
                actor.mode = nextMode
            end
        else
            actor.mode = 0
        end
    end
    return actor
end
local world = { remove = function(a) print("removed", a.mode) end, scripted = function(a, d) return d > 1 and 0 or nil end }
for _, mode in {0, 30, 31, 7} do
    local a = step({ mode = mode, x = 0, despawn = 4 }, world, 2)
    print(a.mode, a.x, a.despawn)
end)LUA";
    for (const int opt : {1, 2})
        CheckSemanticParity(source, opt, 1);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("elseif arg0.mode == 30 then") != std::string::npos);
    CHECK(output.find("continue") == std::string::npos);
}
TEST_CASE("Compiler audit: an inlined body local reusing a dead caller register still recovers", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local function distanceSquared(a, b)
    local dx = a.x - b.x
    local dz = a.z - b.z
    return dx * dx + dz * dz
end
local function walk(actor)
    local route = actor.route
    local first = route and route[1]
    if first then
        actor.x += (first.x - actor.x) * 0.5
        if distanceSquared(actor, first) < 0.5 then
            actor.done = true
        end
    end
    return actor
end
print(walk({ x = 0, z = 0, route = { { x = 0.2, z = 0 } } }).done))LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("if distanceSquared(arg0, ") != std::string::npos);
}
TEST_CASE("Compiler audit: unread result slots below a read one keep the recovered call's base", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local function f()
    return 1, 2, 3
end
local a, b, c, d = f()
local x, y = (f())
print(tostring(d), tostring(y)))LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
}
TEST_CASE("Compiler audit: a closing if/else whose long arm loops keeps its arm order", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(node)
    if type(node) == "table" then
        local out = {}
        for k in pairs(node) do
            table.insert(out, tostring(k))
        end
        print(table.concat(out))
    else
        print(node)
    end
end
f({ a = 1 })
f(3))LUA";
    for (const int opt : {1, 2})
        CheckSemanticParity(source, opt, 1);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("if type(arg0) == \"table\" then") != std::string::npos);
}
TEST_CASE("Compiler audit: an or-default argument fuses into a call declaring its register again", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function summarize(t, a, b)
    return #t, a, b
end
local restored = ...
local total, kinds, best = summarize(restored or {}, "ore", "gem")
print(total, kinds, best))LUA";
    for (const int opt : {0, 1})
        CheckSemanticParity(source, opt, 1);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(1, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(" or {}, \"ore\", \"gem\")") != std::string::npos);
}
TEST_CASE("Compiler audit: a template field computed through a branch returns to its constructor", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function record(parts)
    return { id = 1, meta = parts[5] ~= "" and parts[5] or nil, kind = "x" }
end
print(record({ "a", "b", "c", "d", "" }).meta, record({ "a", "b", "c", "d", "m" }).meta))LUA";
    for (const int opt : {1, 2})
        CheckSemanticParity(source, opt, 1);
    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(".meta =") == std::string::npos);
}
TEST_CASE("Compiler audit: a body split by calls inlined into it recovers whole", "[Decompiler][ReplayRegress][Semantics][Inlining]") {
    const auto source = R"LUA(local function outer()
    local n = 0
    local function mid()
        local function inner()
            n += 1
            return n
        end
        return inner
    end
    return mid(), mid(), function()
        return n
    end
end
local i1, i2, get = outer()
i1()
i2()
i1()
return get())LUA";
    const CompileLevels recover(2, 1, DecompilerFlags::RecoverInline);
    CheckSemanticParity(source, 2, 1);
    fuzz::EnableLuauFlags();
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(" v1, v2, v3 = outer()") != std::string::npos);
}

TEST_CASE("Compiler audit: a guard leaving a loop arm stays before the arm's locals", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function step(actor, delta, g)
    for i = 1, 4 do
        if actor.mode == 0 then
            actor.x += delta
        elseif actor.mode == 1 then
            local target = actor.target
            if not target or not target.alive then
                actor.mode = 0
                break
            end
            local distance = g(actor, target)
            if distance > actor.range * actor.range then
                actor.x += (target.x - actor.x) * delta
            else
                actor.mode = 2
            end
        else
            actor.mode = 0
        end
    end
    return actor
end
local function far() return 100 end
print(step({ mode = 1, x = 0, range = 2, target = { x = 5, alive = true } }, 0.5, far).x)
print(step({ mode = 1, x = 0, range = 2 }, 0.5, far).mode))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("if not target or not target.alive then") != std::string::npos);
    CHECK(output.find(" = far(arg0, target)\n") != std::string::npos);
}
TEST_CASE("Compiler audit: an and-chain test keeps its body first", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local api = { a = true, b = true }
print("start")
if api.a and api.b and print then
    print("testing")
    local x = 1
    local function f() print(x) x = 124 end
    f()
else
    print("skip")
end
print("after"))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("if not (") == std::string::npos);
}
TEST_CASE("Compiler audit: a long method chain stays one expression", "[Decompiler][ReplayRegress][Semantics]") {
    std::string source = "local Q = {}\nQ.__index = Q\nfunction Q.new() return setmetatable({ n = 0 }, Q) end\nfunction Q:w(i) self.n = self.n + i return self end\nprint(Q.new()";
    for (int i = 1; i <= 40; ++i)
        source += ":w(" + std::to_string(i) + ")";
    source += ".n)";
    CheckSemanticParity(source, 2, 1);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(":w(31):w(32)") != std::string::npos);
}
TEST_CASE("Compiler audit: a local kept past its only read stays a local", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local function f(t, i)
    repeat
        local remaining = #t - i
        if remaining <= 0 then
            break
        end
        i += 1
    until i > #t
    return i
end
print(f({ 1, 2, 3 }, 1)))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 1, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(1, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find("repeat") != std::string::npos);
    CHECK(output.find(" - arg1\n") != std::string::npos);
}
TEST_CASE("Compiler audit: a declaration split for a reference capture stays split", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local E
do
    E = setmetatable({}, {})
    E.__index = E
    function E.new() return E end
end
print(E.new() == E))LUA";
    for (const int debug : {1, 2})
        CheckSemanticParity(source, 2, debug);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(2, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(" = setmetatable({}, {})") != std::string::npos);
    CHECK(output.find("local captured0_2_1 = setmetatable") == std::string::npos);
}
TEST_CASE("Compiler audit: a store after a template constructor stays a statement", "[Decompiler][ReplayRegress][Semantics]") {
    const auto source = R"LUA(local A = {}
local B = string.rep("x", 2)
local C = { N = A, P = { ID = 131 }, V = B }
C.E = B
function C.G(x) return A[x] end
print(C.E, C.G(1), C.V))LUA";
    for (const int optimization : {1, 2})
        CheckSemanticParity(source, optimization, 1);

    fuzz::EnableLuauFlags();
    const CompileLevels levels(1, 1);
    const auto output = fuzz::FullDecompile(source).output;
    INFO(output);
    CHECK(output.find(".E = ") != std::string::npos);
}
