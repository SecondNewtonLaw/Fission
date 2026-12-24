#include "Decompiler.hpp"
#include "IntegrationTestSupport.hpp"
#include "Luau/Common.h"
#include "Luau/Compiler.h"
#include <catch2/catch_test_macros.hpp>
#include <cstring>
#include <regex>
#include <string>
#include <unordered_set>

static void EnableLuauFFlagsOnce() {
    static bool enabled = false;
    if (enabled)
        return;
    enabled = true;
    for (Luau::FValue<bool> *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (std::strncmp(flag->name, "Luau", 4) == 0)
            flag->value = true;
}

static std::string DecompileOrFail(const std::string &source, const std::string &driver = "") {
    EnableLuauFFlagsOnce();

    Decompiler decompiler{};
    auto result = decompiler.DecompileTestCode(source);

    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckSource(source, result.decompilationOutput, Luau::CompileOptions{1, 2}, driver);
    return std::move(result.decompilationOutput);
}

static bool ContainsRegex(const std::string &source, const std::regex &pattern) { return std::regex_search(source, pattern); }

static size_t CountRegex(const std::string &source, const std::regex &pattern) {
    return static_cast<size_t>(std::distance(std::sregex_iterator(source.begin(), source.end(), pattern), std::sregex_iterator{}));
}

TEST_CASE("Roundtrip: simple return", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail("return 42");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:^|\n)\s*return\s+42\s*$)")));
}

TEST_CASE("Roundtrip: omitted IR preserves source and captures", "[Decompiler][Roundtrip][OmitIR]") {
    EnableLuauFFlagsOnce();
    const std::string source = "local total = 0; for i = 1, 10 do total += i end; return total";
    const auto flags = DecompilerFlags::CaptureAST | DecompilerFlags::CaptureCFGGraph | DecompilerFlags::FissionDebugNotes;
    Decompiler baseline{}, omitted{};
    const auto expected = baseline.DecompileTestCode(source, flags);
    const auto actual = omitted.DecompileTestCode(source, flags | DecompilerFlags::OmitIR);
    REQUIRE(expected.resultCode == DecompileResult::Success);
    REQUIRE(actual.resultCode == expected.resultCode);
    CHECK_FALSE(expected.irOutput.empty());
    CHECK(actual.irOutput.empty());
    CHECK(actual.decompilationOutput == expected.decompilationOutput);
    CHECK(actual.astJson == expected.astJson);
    CHECK(actual.cfgGraph == expected.cfgGraph);
    CHECK(actual.debugNotes == expected.debugNotes);
    integration_test::CheckSource(source, expected.decompilationOutput, Luau::CompileOptions{1, 2});
    integration_test::CheckSource(source, actual.decompilationOutput, Luau::CompileOptions{1, 2});
}

TEST_CASE("Roundtrip: while loop", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local i = 0
        while i < 10 do
            i = i + 1
        end
        return i
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:while|repeat)[\s\S]*i\s*\+=\s*1[\s\S]*return\s+i)")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"((?:while|repeat)[\s\S]*\breturn\s+i[\s\S]*(?:until|end))")));
}

TEST_CASE("Roundtrip: nested calls", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(
        "return function(a, b, c) return math.max(a, math.min(b, c)) end", "local f = __integration_subject(); print(f(1, 2, 3), f(4, 2, 3), f(-4, -2, -3))"
    );
    INFO("decompile:\n" << out);
    // the inner multret call is the last argument of the outer call, so it inlines directly; the
    // faithful reconstruction keeps both nested and needs no argument spilled to a local. (An earlier
    // over-count in the B==0 arg estimator forced b/c into `local vN = argK` temporaries; the
    // producer-scan estimate no longer invents those.)
    CHECK(ContainsRegex(out, std::regex(R"(return\s+math\.max\(a,\s*math\.min\(b,\s*c\)\))")));
}

TEST_CASE("Roundtrip: table literal", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(return { 1, 2, 3, "hello" })");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(return\s+\{\s*1,\s*2,\s*3,\s*"hello"\s*\})")));
}

TEST_CASE("Roundtrip: function declaration", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function add(a, b)
            return a + b
        end
        return add(1, 2)
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(local\s+function\s+add\([^)]*\)[\s\S]*return\s+[^\n]*\+[^\n]*[\s\S]*end)")));
    CHECK(ContainsRegex(out, std::regex(R"(return\s+add\(1,\s*2\))")));
}

TEST_CASE("Roundtrip: numeric for loop", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local s = 0
        for i = 1, 10 do
            s = s + i
        end
        return s
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:^|\n)\s*for\s+[A-Za-z_][A-Za-z_0-9]*\s*=\s*1,\s*10\s+do)")));
    CHECK(ContainsRegex(out, std::regex(R"((?:^|\n)\s*s\s*\+=\s*i\b)")));
}

TEST_CASE("Roundtrip: variable assignment with binary expression", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail("return function(a, b) return a + b end", "local f = __integration_subject(); print(f(1, 2), f(-3, 4), f(0, 0))");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(return\s+a\s*\+\s*b)")));
}

TEST_CASE("Roundtrip: if statement", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local x = math.random()
        if x > 0.5 then
            return 1
        end
        return 0
    )");

    INFO("decompile:\n" << out);
    // The branch keeps the exact `math.random() > 0.5` comparison, not the algebraically-flipped `<=`. `>` lowers
    // to `LT(0.5, x)`; flipping to `<=` would reverse the operands and, on NaN or a raising compare, change the
    // result/error. Swapping the arms instead of negating recompiles to the same LT and branch.
    // `x` stays a local: the return arm loads above its register
    CHECK(ContainsRegex(out, std::regex(R"((local|const)\s+x\s*=\s*math\.random\(\)\s+if\s+x\s*>\s*0\.5\s+then\s+return\s+1\s+end\s+return\s+0)")));
}

TEST_CASE("Roundtrip: ifs nested line by line ahead of a return stay nested", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function can(state, chest)
            if state.alive then
                if not chest.locked then
                    if not state.inCombat then
                        return true
                    end
                end
            end
            return false
        end
        return can({ alive = true }, { locked = false })
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(alive then\s+if not \w+\.locked then\s+if not \w+\.inCombat then\s+return true\s+end\s+end\s+end\s+return false)")));
    CHECK(out.find("else") == std::string::npos);
}

TEST_CASE("Roundtrip: a call folds into a constant operand on its own line only", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function f(d)
            local version = tonumber(d.version) or 1
            local next = math.floor(version)
            return next + 3, tonumber(d.y) + 1, version
        end
        return f({ version = "2", y = "4" })
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const)\s+\w+\s*=\s*tonumber\(\w+\.version\)\s+or\s+1)")));
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const)\s+(\w+)\s*=\s*math\.floor\(\w+\)\s+return\s+\1\s*\+\s*3,\s*tonumber\(\w+\.y\)\s*\+\s*1,)")));
}

TEST_CASE("Roundtrip: a constructor passed straight to a call names an earlier local", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function add(result, stack)
            local count = math.clamp(math.floor(stack.count), 1, 99)
            table.insert(result.inventory, { id = stack.id, count = count })
            return #result.inventory
        end
        return add({ inventory = {} }, { id = "a", count = 3 })
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(table\.insert\(\w+\.inventory,\s*\{\s*id\s*=\s*\w+\.id,\s*count\s*=\s*\w+\s*\}\))")));
}

TEST_CASE("Roundtrip: a constant choice stays inside the call that takes it", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function encode(data)
            return string.format("%d|%d|%d", data.version, next(data.quests) and 1 or 0, data.seen)
        end
        return encode({ version = 2, quests = { a = 1 }, seen = 5 })
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(return string\.format\("%d\|%d\|%d", \w+\.version, .*next\(\w+\.quests\).*, \w+\.seen\))")));
}

TEST_CASE("Roundtrip: a register freed by a finished loop starts a new local", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function roll(entries, key)
            local total = 0
            for _, entry in entries do
                total += entry.weight
            end
            local pity = tostring(key)
            local limit = #pity > 3
            return total, pity, limit
        end
        return roll({ { weight = 2 }, { weight = 3 } }, "abcd")
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const)\s+\w+\s*=\s*tostring\(\w+\))")));
}

TEST_CASE("Roundtrip: a function whose arms all return keeps its tail outside the chain", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function add(list, len, op, pc)
            if op == 1 then
                return len + 1
            elseif op == 2 then
                return len + 2
            end
            len += 1
            list[len] = pc
            return len
        end
        return add({}, 0, 3, 7)
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(elseif \w+ == 2 then\s+return \w+ \+ 2\s+end\s+\w+ \+= 1)")));
}

TEST_CASE("Roundtrip: a vararg read below its consumer is a local", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local object = ...
        return tostring(object):upper(), (...)
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const)\s+(\w+)\s*=\s*\.\.\.\s+return\s+tostring\(\1\))")));
}

TEST_CASE("Roundtrip: a value read from below its consumer's register stays a local", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function hit(target, power)
            local damage = power - target.resistance
            target.health -= damage
            return target.health
        end
        return hit({ resistance = 2, health = 10 }, 5)
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const)\s+(\w+)\s*=\s*\w+\s*-\s*\w+\.resistance\s+\w+\.health\s*-=\s*\1)")));
}

TEST_CASE("Roundtrip: an elseif chain of returns keeps its shape", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function classify(state)
            if state.dead then
                return "dead"
            elseif state.idle then
                return "idle"
            else
                return "unknown"
            end
        end
        return classify({ idle = true })
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(elseif\s+\w+\.idle\s+then\s+return\s+"idle"\s+end\s+return\s+"unknown"\s+end)")));
}

TEST_CASE("Roundtrip: repeat-until loop", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local i = 0
        repeat
            i = i + 1
        until i >= 10
        return i
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(repeat\s+i\s*\+=\s*1\s+until\s*\(?i\s*>=\s*10\)?\s+return\s+i)")));
    CHECK(CountRegex(out, std::regex(R"((?:^|\n)\s*return\b)")) == 1u);
}

TEST_CASE("Integration: inline closures retain conditional results", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function choose(flag)
    return (function()
        local value
        if flag then value = nil else value = false end
        return value
    end)()
end
print(choose(true), choose(false)))LUA");
}

TEST_CASE("Type inference: function annotations use valid Luau syntax", "[Decompiler][TypeInference]") {
    EnableLuauFFlagsOnce();
    Decompiler decompiler{};
    auto result = decompiler.DecompileTestCode("local f = string.gmatch('abc', '.'); return f, f", DecompilerFlags::InferRobloxTypes);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find("(...any) -> ...any") != std::string::npos);
    CHECK(result.decompilationOutput.find(": function") == std::string::npos);
    const auto bytecode = Luau::compile(result.decompilationOutput);
    REQUIRE(!bytecode.empty());
    CHECK(bytecode.front() != '\0');
    integration_test::CheckSource(
        "local f = string.gmatch('abc', '.'); return f, f", result.decompilationOutput, Luau::CompileOptions{1, 2},
        "local first, second = __integration_subject(); print(first(), second(), first(), second())"
    );
}

TEST_CASE("Deserializer: function bytecode types emit valid annotations", "[Decompiler][Deserializer]") {
    EnableLuauFFlagsOnce();
    const std::string source = "return function(callback: ((...any) -> ...any)?) return callback and callback(7) or 0 end";
    Luau::CompileOptions options{};
    options.typeInfoLevel = 1;
    options.debugLevel = 2;
    const auto bytecode = Luau::compile(source, options);
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::InferTypes);
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(result.decompilationOutput.find("(...any) -> ...any") != std::string::npos);
    integration_test::CheckSource(
        source, result.decompilationOutput, options, "local f = __integration_subject(); print(f(nil), f(function(value) return value * 2 end))"
    );
}

TEST_CASE("Integration: adjacent initializers preserve dependency order", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check({
        R"LUA(local x, y
x = tonumber("1")
y = x + 2
print(x, y))LUA",
        R"LUA(local x = tonumber("1")
local y = tonumber("2")
x = x + y
y = x + y
print(x, y))LUA",
        R"LUA(local value = tonumber("4")
do local value = value + 1; print(value) end
print(value))LUA",
        R"LUA(local value
print(value)
value = false
print(value))LUA",
        R"LUA(local calls = 0
local function nextValue() calls += 1; return calls end
local x, y = nextValue(), nextValue()
print(x, y, calls))LUA"
    });
}

TEST_CASE("Integration: loop arm closures retain per-iteration bindings", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check({
        R"LUA(local readers = {}
for i = 1, 3 do
    if i % 2 == 1 then
        local value = i * 2
        readers[#readers + 1] = function() return value end
    end
end
print(readers[1](), readers[2]()))LUA",
        R"LUA(local readers = {}
for i = 1, 3 do
    local value
    readers[i] = function() return value end
    print(value)
    value = i
end
print(readers[1](), readers[2](), readers[3]()))LUA"
    });
}

TEST_CASE("Integration: branch joins retain suffixed binding values", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function choose(flag)
    local v7_62, v12_62
    if flag then v7_62, v12_62 = 7, 12 else v7_62, v12_62 = 3, 4 end
    return v7_62, v12_62
end
print(choose(true))
print(choose(false)))LUA");
}

TEST_CASE("Integration: conditional initializers read enclosing binding", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function choose(flag)
    local value = tonumber("4")
    do local value = if flag then value + 1 else value + 2; print(value) end
    print(value)
end
choose(true)
choose(false))LUA");
}

TEST_CASE("Integration: indexed assignment closures retain their branches", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local target = {}
local function store(flag)
    target[(function()
        local key
        if flag then key = 1 else key = 2 end
        return key
    end)()] = if flag then 7 else 9
end
store(true)
store(false)
print(target[1], target[2]))LUA");
}

TEST_CASE("Integration: a shared return does not leave arms whose call results it reads", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function cmp(a, op, b) return a .. op .. b end
local function f(r, q, a)
    if r == 1 and q ~= nil then return a .. "!" end
    if r == 2 and q ~= nil then local s = cmp(a, "==", "nil") return q and "not " .. s or s end
    if r == 3 and q ~= nil then local s = cmp(a, "==", "x") return q and "not " .. s or s end
    if r == 4 and q ~= nil then local s = cmp(a, "==", "y") return q and "not " .. s or s end
    return nil
end
print(f(1, true, "a"), f(2, false, "b"), f(3, true, "c"), f(4, false, "d"), f(5, true, "e")))LUA");
}

TEST_CASE("Integration: a loop write read after the loop is not fused into its guard", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function f(p, s)
    local u = 1
    local v
    while u <= #p do
        local w = p[u]
        if #w < 2 then break end
        v = string.find(w, s, 1, true)
        if v then break end
        if w == "stop" then break end
        u += 1
    end
    if not v then return 0 end
    return v, u
end
print(f({"aaa", "bxb", "ccc"}, "x"), f({"aaa", "stop"}, "x"), f({"aaa", "c"}, "x")))LUA");
}

TEST_CASE("Roundtrip: an if closing a loop arm stays an if, not a continue guard", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function step(a, d)
            for _ = 1, 4 do
                if a.mode == 1 then
                    a.charge = (a.charge or 0) + d
                    if a.charge >= a.windup then
                        a.charge = 0
                        a.mode = 3
                    end
                elseif a.mode == 2 then
                    a.mode = 1
                end
            end
            return a
        end
        return step({mode = 1, windup = 2}, 1).mode
    )");

    INFO("decompile:\n" << out);
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(\bcontinue\b)")));
    CHECK(ContainsRegex(out, std::regex(R"(if\s+\w+\.charge\s*>=\s*\w+\.windup\s+then)")));
}

TEST_CASE("Roundtrip: a compound field update keeps its form around a builtin call", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function f(a, d)
            a.x += math.cos(a.w) * d
            return a
        end
        return f({x = 1, w = 0}, 2).x
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(\w+\.x\s*\+=\s*math\.cos)")));
}

TEST_CASE("Roundtrip: call bounds stay in the numeric for header", "[Decompiler][Roundtrip]") {
    const auto out = DecompileOrFail(R"(
        local function f(t, a, b, o)
            for i = a(), b(), 2 do print(i) end
            for i = 1, b(t) do print(i) end
            for i = 1, o:count() do print(i) end
        end
        f({}, function() return 1 end, function() return 3 end, { count = function() return 2 end })
    )");

    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(for\s+\w+\s*=\s*\w+\(\),\s*\w+\(\),\s*2\s+do)")));
    CHECK(ContainsRegex(out, std::regex(R"(for\s+\w+\s*=\s*1,\s*\w+\(\w+\)\s+do)")));
    CHECK(ContainsRegex(out, std::regex(R"(for\s+\w+\s*=\s*1,\s*\w+:count\(\)\s+do)")));
}

TEST_CASE("Integration: call bounds keep their evaluation order", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local log = {}
local function v(x) table.insert(log, x) return x end
local function f(n)
    local s = 0
    for i = v(1), v(n), v(2) do s += i end
    for i = 1, v(n + 1) do s += i end
    return s
end
print(f(5), table.concat(log, ",")))LUA");
}

TEST_CASE("Integration: a local carried through nested numeric loops is not redeclared", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function crc16(data, length)
    local crc = 0xFFFF
    for i = 1, length do
        crc = bit32.bxor(crc, string.byte(data, i))
        for _ = 1, 8 do
            if bit32.band(crc, 1) ~= 0 then
                crc = bit32.bxor(bit32.rshift(crc, 1), 0xA001)
            else
                crc = bit32.rshift(crc, 1)
            end
        end
    end
    return crc
end
print(crc16("hello world", 11), crc16("abc", 3)))LUA");
}

TEST_CASE("Integration: a local updated through a compound field store is not fused into its guard", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local S = { [1] = { quests = { a = { progress = 1 } } } }
local function f(id, k, n)
    local p = S[id]
    local q = p and p.quests and p.quests[k]
    if q then
        q.progress += n
    end
end
f(1, "a", 4)
f(2, "a", 4)
print(S[1].quests.a.progress))LUA");
}

TEST_CASE("Integration: a temp rebound after its declaration is fused still declares the rebind", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function f(cs, dt)
    for _, c in cs do
        local kt = c.a + c.b
        c.massT = kt > 1e-12 and 1.0 / kt or 0.0
        local pen = c.depth - 0.004
        c.bias = pen > 0.0 and (0.22 / dt) * pen or 0.0
        c.out = c.vx - c.w
    end
end
local cs = { { a = 1, b = 2, depth = 0.5, vx = 3, w = 1 }, { a = 0, b = 0, depth = 0, vx = 1, w = 1 } }
f(cs, 0.5)
print(rawget(_G, "v8"), cs[1].massT, cs[1].bias, cs[2].massT, cs[2].bias, cs[1].out))LUA");
}

TEST_CASE("Integration: only the second call result being read keeps both results as locals", "[Decompiler][Lifter][Integration]") {
    integration_test::Check(R"LUA(local out = {}
local ok, v = xpcall(function() error("boom", 0) end, function(e) return "h:" .. e end)
out[#out + 1] = v
print(out[1]))LUA");
}

TEST_CASE("Integration: a local declared from its outer namesake inside a closure loop keeps both values", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local fns = {}
for i = 1, 3 do
    local value = i
    if i == 2 then
        continue
    end
    local scaled = value * 10
    fns[#fns + 1] = function() return scaled + value end
end
print(fns[1](), fns[2]()))LUA");
}

TEST_CASE("Integration: a fused multret call in a final argument stays adjusted to one", "[Decompiler][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local function two() return 1, 2 end
local function count(...) return select("#", ...) end
local a = two()
print(count(a), count(two()), ({ two() })[2]))LUA");
}
