//
// Created by Dottik on 25/9/2026.
//

#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include "SourceGenerator/Generator.hpp"
#include "LiftingSemanticsTestSupport.hpp"
#include "IntegrationTestSupport.hpp"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-parameter"
#include "Luau/BytecodeBuilder.h"
#include "Luau/Common.h"
#include "Luau/Compiler.h"
#pragma clang diagnostic pop
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <cstring>
#include <format>
#include <fstream>
#include <limits>
#include <string>
#include <sstream>
#include <regex>
#include <utility>
#include <vector>

static std::string DecompileWith(const std::string &source, int optimization, int debug, DecompilerFlags flags) {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    Decompiler decompiler{};
    const Luau::CompileOptions options{optimization, debug};
    auto result = decompiler.DecompileTestCode(source, flags, options);
    INFO(source);
    REQUIRE(result.resultCode == DecompileResult::Success);
    return std::move(result.decompilationOutput);
}

static void CheckTraceWith(const std::string &source, int optimization, int debug, DecompilerFlags flags = static_cast<DecompilerFlags>(0)) {
    const auto output = DecompileWith(source, optimization, debug, flags);
    const Luau::CompileOptions options{optimization, debug};
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
    INFO("O" << optimization << " debug " << debug << "\nsource:\n" << source << "\ndecompiled:\n" << output);
    INFO("original:\n" << original.trace << "decompiled:\n" << decompiled.trace);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
}

static constexpr const char *kValueForms = R"LUA(
local F = {}
F[#F + 1] = function(a, b, c, d) return (a or b) and c end
F[#F + 1] = function(a, b, c, d) return (a or b) and (c and d) end
F[#F + 1] = function(a, b, c, d) return a and (b or c) and d end
F[#F + 1] = function(a, b, c, d) return (a or (b and c)) and d end
F[#F + 1] = function(a, b, c, d) return (not a or b) and c end
F[#F + 1] = function(a, b, c, d) return (a or not b) and c end
F[#F + 1] = function(a, b, c, d) return (a == b or c) and d end
F[#F + 1] = function(a, b, c, d) return (a ~= nil or b) and c end
F[#F + 1] = function(a, b, c, d) return (a and b == c) or d end
F[#F + 1] = function(a, b, c, d) return (a or b) and c, (a or c) and d end
F[#F + 1] = function(a, b, c, d) return ((a or b) or c) and d end
F[#F + 1] = function(a, b, c, d) return (a or 1) and b end
F[#F + 1] = function(a, b, c, d) return (a or b) and 5 end
F[#F + 1] = function(a, b, c, d) return a ~= b and c or d end
F[#F + 1] = function(a, b, c, d) return a and (b or c) or d end
F[#F + 1] = function(a, b, c, d) return (not a) and (not b) or c end
F[#F + 1] = function(a, b, c, d) return ((a or b) and c or d) and a end
F[#F + 1] = function(a, b, c, d) return if a then (b or c) and d else b end
F[#F + 1] = function(a, b, c, d) local v = (a or b) and c return v end
F[#F + 1] = function(a, b, c, d) if a then return a ~= b and c or d end return "no" end
local V = { false, true, nil, 0 }
for n = 1, #F do
    local row = {}
    for p = 1, 4 do for q = 1, 4 do for r = 1, 4 do
        local v1, v2 = F[n](V[p], V[q], V[r], V[(p * r + q) % 4 + 1])
        row[#row + 1] = tostring(v1) .. "/" .. tostring(v2)
    end end end
    print(n, table.concat(row, " "))
end
)LUA";

TEST_CASE("Check pending P1: shared short-circuit arms returned directly keep every path", "[Decompiler][CheckPending][Semantics]") {
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(kValueForms, optimization, 1);
}

static constexpr const char *kLoopArms = R"LUA(
local out
local function L(s) out[#out + 1] = tostring(s) end
local F = {}
F[#F + 1] = function(a, b, c) for i = 1, 3 do if a then if b then L("x") break end L("a") elseif b then L("b") continue end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) local i = 0 while i < 3 do i += 1 if a then if b then L("x") break end L("a") elseif b then L("b") continue end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) local i = 0 repeat i += 1 if a then if b then L("x") break end L("a") elseif b then L("b") continue end L("t" .. i) until i >= 3 return "e" end
F[#F + 1] = function(a, b, c) for i = 1, 3 do if a then L("a") if b then L("x") break end elseif b then L("b") continue end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) for _, v in { 1, 2, 3 } do if a then if b then L("x") break end L("a") elseif b then L("b") continue end L("t" .. v) end return "e" end
F[#F + 1] = function(a, b, c) for i = 1, 3 do if a then if c then L("x") break end L("a") elseif b then L("b") else L("c") continue end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) for i = 1, 3 do if a then if c then L("x") break end L("a") elseif b then L("b") continue else L("c") end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) for i = 1, 3 do if a then if c then L("x") break end elseif b then L("b") continue end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) for i = 1, 3 do if a then if c then L("x") break else L("y") end elseif b then L("b") continue elseif c then L("c") break end L("t" .. i) end return "e" end
F[#F + 1] = function(a, b, c) local r = 0 for i = 1, 3 do if a then if c then r = -1 break end r += 1 elseif b then r += 10 continue end r += 100 end return r end
F[#F + 1] = function(a, b, c) local i = 0 while true do i += 1 if i > 3 then break end if a then if c then L("x") break end L("a") elseif b then L("b") continue end L("t" .. i) end return "e" end
local V = { false, true, nil }
for n = 1, #F do
    out = {}
    for p = 1, 3 do for q = 1, 3 do for r = 1, 3 do
        L("=" .. tostring(F[n](V[p], V[q], V[r])))
    end end end
    print(n, table.concat(out, " "))
end
)LUA";

TEST_CASE("Check pending P2: loop tails shared with a nested break arm survive a continue arm", "[Decompiler][CheckPending][Semantics]") {
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(kLoopArms, optimization, 1);
}

TEST_CASE("Check pending P3: move-elided inline arguments do not redeclare loop-carried locals", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = GENERATE(
        std::string(
            "local out = {}\nlocal function L(s) out[#out + 1] = s end\n"
            "local function f(b) local x = 1 if b then x = x + 10 end while x > 5 do x -= 4 L(x) end return x end\n"
            "print(f(true), f(false), table.concat(out, ','))"
        ),
        std::string(
            "local out = {}\nlocal function L(s) out[#out + 1] = s end\n"
            "local function f(c) local x = c + 0 repeat x -= 4 L(x) until x <= 5 return x end\n"
            "print(f(11), f(1), #out)"
        ),
        std::string(
            "local out = {}\nlocal function L(s) out[#out + 1] = s end\n"
            "local function f(c) local x = c + 0 while x > 5 do x -= 4 L(x) L(x) end return x end\n"
            "print(f(11), f(1), #out)"
        )
    );
    CheckTraceWith(source, 2, 2);
}

TEST_CASE("Check pending P4: generated parameter names do not capture globals", "[Decompiler][CheckPending][Semantics]") {
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1, 2);
    CheckTraceWith(
        "arg0, arg1, arg2 = 'GA0', 'GA1', 'GA2'\nlocal function p1(a, b) return a, b, arg0, arg1, arg2 end\nprint(p1(1, 2))\n"
        "local function p2(...) local a = ... return a, arg0 end\nprint(p2('va'))",
        optimization, debug
    );
}

TEST_CASE("Check pending P5: prefixed generated names stay local", "[Decompiler][CheckPending][Semantics]") {
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    const std::string source = GENERATE(
        std::string(
            "v0, v1, v2 = 1, 2, 3\nlocal function g(x) local y = x .. '!' return y end\nprint(g('a'), v0, v1, v2)\n"
            "do local m = { 1 } end\nprint(type(rawget(_G, '_v0')), type(rawget(_G, '_v1')), type(rawget(_G, '_v2')))"
        ),
        std::string(
            "v0, v1, v2, v3, v4, v5, v6 = 'g0', 'g1', 'g2', 'g3', 'g4', 'g5', 'g6'\n"
            "local function f(x) local a = x .. '!' local b = a .. '?' print(v0, v1, v2, v3, v4, v5, v6) return b end\nprint(f('p'))\n"
            "do local math = { floor = function() return 'shadow' end } end\n"
            "print(math.floor(1.5), type(rawget(_G, '_v1')), type(rawget(_G, '_v2')), type(rawget(_G, '_v3')))"
        )
    );
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Check pending P6: IR constant propagation keeps closure-written locals", "[Decompiler][CheckPending][Semantics]") {
    const int optimization = GENERATE(0, 1, 2);
    const std::string source = GENERATE(
        std::string("local a = 0\nlocal function set() a = 5 end\nset()\nprint(a)"),
        std::string(
            "local function upv() local a = 1 local function set(v) a = v end local function get() return a end set(5) return get(), a end\nprint(upv())"
        ),
        std::string("local cnt = 0\nlocal fs = {}\nfor i = 1, 3 do fs[i] = function() cnt += i return cnt end end\nprint(fs[1](), fs[2](), fs[3](), cnt)")
    );
    CheckTraceWith(source, optimization, 1, DecompilerFlags::OptimizeIR);
}

TEST_CASE("Check pending P7: class self and forward references survive decompilation", "[Decompiler][CheckPending][Class][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::vector<std::pair<Luau::FValue<bool> *, bool>> saved;
    for (auto *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (std::strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 || std::strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0) {
            saved.emplace_back(flag, flag->value);
            flag->value = true;
        }
    REQUIRE(saved.size() == 2);
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    const std::string source = GENERATE(
        std::string("class C function make(self) return C end function tag(self) return 'c' end end return (C {}):make():tag()"),
        std::string("class C function make(self) return C end end return (C {}):make() == C"),
        std::string("class A function f(self) return B end end class B function g(self) return 'b' end end local b = (A {}):f() return (b {}):g()")
    );
    CheckTraceWith(source, optimization, debug);
    for (auto [flag, value] : saved)
        flag->value = value;
}

TEST_CASE("Check pending P8: automatic names do not shadow globals read in scope", "[Decompiler][CheckPending][Semantics]") {
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    const std::string source = GENERATE(
        std::string(
            "local folder = { FindFirstChild = function(self, c) return { Name = c } end, WaitForChild = function(self, c) return { Name = c } end }\n"
            "script = { Name = 'real-script' }\nworkspace = { Name = 'real-ws' }\n"
            "local function f() local a = folder:FindFirstChild('script') local b = folder:WaitForChild('print') local c = folder:FindFirstChild('workspace') "
            "print(a.Name, b.Name, c.Name, script.Name, workspace.Name) end\nf()\n"
            "local function h() local s = folder:FindFirstChild('tostring') return s.Name, tostring(1) end\nprint(h())"
        ),
        std::string(
            "local services = {}\ngame = { GetService = function(self, n) services[n] = services[n] or { Name = n } return services[n] end }\n"
            "Players = 'GLOBAL-Players'\nlocal function f() local p = game:GetService('Players') return p.Name, Players end\nprint(f())"
        )
    );
    CheckTraceWith(source, optimization, debug, DecompilerFlags::AutoNameVariables | DecompilerFlags::InferRobloxTypes | DecompilerFlags::InferTypes);
}

TEST_CASE("Automatic names keep every read bound to its own local", "[Decompiler][CheckPending][Semantics]") {
    const int debug = GENERATE(0, 1);
    const std::string source = GENERATE(
        std::string(
            "local function set(n, v)\n    if n.size == 1 then\n        local old = n.voxel\n        if old == v then return 0 end\n        n.voxel = v\n"
            "        local was = if old ~= 0 then 1 else 0\n        local now = if v ~= 0 then 1 else 0\n        n.count = now\n        return now - was\n"
            "    end\n    return -1\nend\nlocal t = { size = 1, voxel = 3 }\nprint(set(t, 0), t.count, set(t, 5), t.count, set(t, 5))"
        ),
        std::string(
            "local q = { 4, 2, 7 }\nlocal function find(target)\n    local i = 0\n    repeat\n        i += 1\n        local v = q[i]\n"
            "        local hit = v == target\n    until hit or v == nil\n    return i\nend\nprint(find(2), find(7), find(9))"
        )
    );
    CheckTraceWith(source, 1, debug, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("Check pending N1-N5, N8: compiler lowerings read back in their source form", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(x) return x end
print(f(1))
local t = {}
t[#t + 1] = f(2)
for i = 1, 3 do print(i) end
local n = f(4)
if n > 3 then print("gt") end
while n >= 2 do n -= 1 end
print(`v={n} 100%`, `{f(5)}{"lit"}\{`, t[1]))LUA";
    const auto output = DecompileWith(source, 1, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "print(f(1))"));
    CHECK(lifting_semantics_test::Contains(output, "[#v1 + 1] = f(2)"));
    CHECK(lifting_semantics_test::Contains(output, "= 1, 3 do"));
    CHECK(lifting_semantics_test::Contains(output, " > 3 then"));
    CHECK(lifting_semantics_test::Contains(output, " >= 2 do"));
    CHECK(lifting_semantics_test::Contains(output, " 100%`"));
    CHECK(lifting_semantics_test::Contains(output, "lit\\{`"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, ":format("));
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Check pending N4 O0: nested arguments keep the callee inline", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(print(type(rawget(_G, "x")), type(rawget(_G, "y"))))LUA";
    const auto output = DecompileWith(source, 0, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "= print"));
    CHECK(lifting_semantics_test::Contains(output, "print(type(rawget(_G, \"x\")), type(rawget(_G, \"y\")))"));
    CheckTraceWith(source, 0, 1);
    const std::string mutatingArgument = R"LUA(
local original = print
print = function(a, b) original("before", a, b) end
local function change()
    print = function(a, b) original("after", a, b) end
    return "x"
end
print(change(), type(rawget(_G, "missing")))
)LUA";
    for (int optimization : {0, 1, 2})
        CheckTraceWith(mutatingArgument, optimization, 1);
}

TEST_CASE("Fuzz: a method receiver stays inline ahead of its loaded arguments", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(o = {get = function(self, x) return x > 3 end}
k = 5
print(o:get(k)))LUA";
    for (int optimization : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        CHECK(lifting_semantics_test::Contains(output, "print(o:get(k))"));
        CheckTraceWith(source, optimization, 1);
    }
}

TEST_CASE("Fuzz: a break threaded past the jump over an else leaves its for loop", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function run(a, b, items, limit)
    local out = {}
    if a then
        if b then
            out[#out + 1] = "b"
        else
            for _, v in ipairs(items) do
                if v > limit then break end
                out[#out + 1] = v
            end
        end
    else
        out[#out + 1] = "else"
    end
    out[#out + 1] = if limit > 2 then "hi" else tostring(limit)
    return table.concat(out, ",")
end
print(run(true, false, {1, 2, 3, 4}, 2), run(true, false, {1, 2}, 5), run(false, false, {}, 1), run(true, true, {}, 3)))LUA";
    for (int optimization : {1, 2})
        for (int debug : {1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, static_cast<DecompilerFlags>(0));
            INFO(output);
            CHECK(lifting_semantics_test::Contains(output, "break"));
            CHECK_FALSE(lifting_semantics_test::Contains(output, "__fission_early_for"));
            CheckTraceWith(source, optimization, debug);
        }
}

TEST_CASE("Fuzz: loop conditions keep method receivers and argument calls in order", "[Decompiler][CheckPending][Semantics]") {
    const std::string receiver = R"LUA(local log = {}
local box = {n = 0}
function box:tick(v) self.n += 1; log[#log + 1] = "tick" .. v; return self.n end
local source = setmetatable({}, {__index = function(_, k) log[#log + 1] = "get" .. k; return box end})
repeat until source.a.n + source.b:tick(1) > 6
print(box.n, table.concat(log, ",")))LUA";
    const std::string argument = R"LUA(local log = {}
local function f(x) log[#log + 1] = "f" .. x; return x end
local obj = {get = function(self, x) log[#log + 1] = "get" .. x; return x > 1 end}
for k, v in ipairs({obj, obj}) do
    local i = 0
    repeat
        repeat i += 1 until i % 2 == 0
        if i > 6 then break end
    until v:get(f(i))
end
print(table.concat(log, ",")))LUA";
    for (int optimization : {1, 2})
        for (int debug : {1, 2}) {
            CheckTraceWith(receiver, optimization, debug);
            CheckTraceWith(argument, optimization, debug);
        }
}

TEST_CASE("Fuzz: a constructor read twice by one expression is built once", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local calls = 0
local function f() calls += 1; return calls end
local function mk()
    local t = {f(), key = "k"}
    return t[t]
end
print(mk(), calls))LUA";
    for (int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Fuzz: a merged local function reusing a register stays local", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(label = tostring(1)
local function step(n) if n > 0 then return step(n - 1) end return "done" end
if label == "x" then step = print end
print(step(2), rawget(_G, "step"), label))LUA";
    for (int optimization : {0, 1, 2})
        for (int debug : {1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, static_cast<DecompilerFlags>(0));
            INFO(output);
            CHECK(lifting_semantics_test::Contains(output, "label = tostring(1)"));
            CheckTraceWith(source, optimization, debug);
        }
}

TEST_CASE("Fuzz: code after an if at the function end is not copied into its arms", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a)
    local x = 1
    if a then print("a") x = 2 end
    print("tail", x)
end
f(true)
f(false))LUA";
    for (int optimization : {0, 1}) {
        const auto output = DecompileWith(source, optimization, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        const auto first = output.find("\"tail\"");
        REQUIRE(first != std::string::npos);
        CHECK(output.find("\"tail\"", first + 1) == std::string::npos);
    }
    for (int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Fuzz: an if/else ending a loop body joins at the latch", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local calls = 0
local function f() calls += 1 return calls % 2 == 0 end
for i = 1, 3 do
    if f() then print("a", i) else print("b", i) end
end
for i = 1, 4 do
    local a, b = f(), f()
    if a and b then print("both") elseif not a and b then print("second") elseif a then print("first") end
end
local n = 0
repeat
    X = if f() then 1 else 2
    print(X)
    n += 1
until n > 3)LUA";
    for (int optimization : {0, 1}) {
        const auto output = DecompileWith(source, optimization, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        CHECK(output.find("continue") == std::string::npos);
        CHECK(output.find("else") != std::string::npos);
        CHECK(output.find("elseif") != std::string::npos);
        CHECK(output.find("if f() then 1 else 2") != std::string::npos);
    }
    for (int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Fuzz: debug locals shaped like register names keep their own binding", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local v2 = {n = 1}
local s = {}
s[if v2.n then "a" else "b"] = 5
print(s.a, s.b, v2.n))LUA";
    for (int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 2);
}

TEST_CASE("Fuzz: a reassigned local captured by a closure stays local to each call", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function make(n)
    local x = tostring(n)
    print(x)
    x = x .. "!"
    return function() return x end
end
local a, b = make(1), make(2)
print(a(), b()))LUA";
    for (int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Fuzz: a computed call key folds into its constructor", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(n = 0
function g() n += 1 return "k" .. n end
h = 7
print({ [g()] = h })
print({ [g()] = h, 1, 2 })
local t = {}
t[g()] = h + n
print(t.k3, n))LUA";
    for (int optimization : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        if (optimization > 0)
            CHECK(output.find("{ [g()] = h }") != std::string::npos);
        CheckTraceWith(source, optimization, 1);
    }
}

TEST_CASE("Fuzz: an unoptimized string key beside array items keeps record syntax", "[Decompiler][CheckPending][Naturalness]") {
    const std::string source = R"LUA(local state = { value = 8, ["two words"] = 1, 8 }
print(state.value, state["two words"], state[1]))LUA";
    const auto output = DecompileWith(source, 0, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(output.find("{ value = 8, [\"two words\"] = 1, 8 }") != std::string::npos);
    CheckTraceWith(source, 0, 1);

    const std::string record = R"LUA(local state = { value = 8, other = "x" }
local bracketed = { ["value"] = 8 }
local proxy = setmetatable({}, { __index = function(_, key) return key end })
print(state.value, state.other, bracketed.value, proxy.missing))LUA";
    const auto recordOutput = DecompileWith(record, 0, 1, static_cast<DecompilerFlags>(0));
    INFO(recordOutput);
    CHECK(recordOutput.find("{ value = 8, other = \"x\" }") != std::string::npos);
    CHECK(recordOutput.find("{ [\"value\"] = 8 }") != std::string::npos);
    CHECK(recordOutput.find("__index = function(") != std::string::npos);
    CheckTraceWith(record, 0, 1);
}

TEST_CASE("Naming: debug names spelled like generated names survive", "[Decompiler][CheckPending][Naming]") {
    const std::string source = R"LUA(local v1 = 1
local v3 = true
local function f() return v1, v3 end
local v2 = f()
print(v1, v3))LUA";
    const auto output = DecompileWith(source, 0, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("const v1 = 1") != std::string::npos);
    CHECK(output.find("const v3 = true") != std::string::npos);
    CHECK(output.find("const v2 = f()") != std::string::npos);
    CHECK(output.find("_v") == std::string::npos);
    CheckTraceWith(source, 0, 2);
}

TEST_CASE("Naming: a populated constructor declares its local after its register held a temporary", "[Decompiler][CheckPending][Naming]") {
    const std::string source = R"LUA(local a = function()
    return (true)[163]
end
a[{ ["\n"] = print, if 135 then nil else nil }] = a(nil)[string("key")] > (function()
    return true
end).y
local b = {
    { ["x\n]"] = 56.857142857142854 },
    (nil)[false],
    ("key").x,
    { 25, ["x\n]"] = 233, "x" },
}
return b, b)LUA";
    for (int optimization = 0; optimization <= 2; optimization++) {
        const auto output = DecompileWith(source, optimization, 2, DecompilerFlags::OmitFissionComments);
        INFO("O" << optimization << "\n" << output);
        CHECK(output.find("const b = {") != std::string::npos);
    }
}

TEST_CASE("Fuzz: a closure assigned to a parameter without debug info stays an assignment", "[Decompiler][CheckPending][Naming]") {
    const std::string source = R"LUA(local f = function(p0)
    p0 = function(p1)
        print(p1)
    end
    p0(1)
end
print(pcall(f, nil)))LUA";
    for (int optimization = 0; optimization <= 2; optimization++)
        CheckTraceWith(source, optimization, 0);
}

TEST_CASE("Fuzz: a value-term arm copying a local reads it instead of re-evaluating its initializer", "[Decompiler][CheckPending][EvaluationOrder]") {
    const std::string source = R"LUA(local m = setmetatable({}, { __unm = function() print("unm") return 1 end })
local v0 = -m
local v2 = tostring(v0)
local t = {}
local v3 = if t[v2] or (if select then v0 else "") then nil else 1
print(v3))LUA";
    for (int optimization = 0; optimization <= 2; optimization++)
        CheckTraceWith(source, optimization, 0);
}

TEST_CASE("Fuzz: chained compound assignments in a repeat body evaluate each operator once", "[Decompiler][CheckPending][EvaluationOrder]") {
    const std::string source = R"LUA(local mt = { __add = function(a) print("add") return a end, __sub = function(a) print("sub") return a end }
local a = setmetatable({}, mt)
local v0 = a
local n = 0
repeat
    v0 += tostring
    v0 -= ipairs
    n += 1
until n >= 2
print(v0 == a))LUA";
    for (int optimization = 0; optimization <= 2; optimization++)
        for (int debug = 0; debug <= 2; debug++)
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Fuzz: an inlined constructor value is not delayed past a nil-key store", "[Decompiler][CheckPending][EvaluationOrder]") {
    CheckTraceWith(
        R"LUA(local mt = setmetatable({}, { __add = function() print("add") return 1 end })
print(pcall(function()
    local inner = { field = mt + 1 }
    local outer = { [nil] = "value", inner }
    return outer
end)))LUA",
        2, 1
    );
}

TEST_CASE("Naturalness: a record constructor mixing constant and computed fields stays one constructor", "[Decompiler][CheckPending][Naturalness]") {
    const std::string source = R"LUA(local function make(x, part)
    local first = { a = x + 1, b = 2 }
    local second = { Size = part.Size * 2, Name = "n", Parent = part }
    local third = { b = 2, a = tostring(x), c = nil }
    print(first.a, first.b, second.Size, second.Name, third.a, third.b)
    return first, second, third
end
make(3, { Size = 4 }))LUA";
    for (int optimization : {1, 2}) {
        const auto output = DecompileWith(source, optimization, 2, static_cast<DecompilerFlags>(0));
        INFO(output);
        CHECK(output.find("const first = { a = x + 1, b = 2 }") != std::string::npos);
        CHECK(output.find("const second = { Size = part.Size * 2, Name = \"n\", Parent = part }") != std::string::npos);
        CHECK(output.find("const third = { b = 2, a = tostring(x)") != std::string::npos);
        CheckTraceWith(source, optimization, 2);
        CheckTraceWith(source, optimization, 1);
    }
}

TEST_CASE("Fuzz: a closure stored into itself keeps its local", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(print(pcall(function()
    local key = {}
    local g = function() return 2 end
    g[key] = g
    print("unreachable")
end)))LUA";
    for (int optimization : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        CHECK(output.find(")[") == std::string::npos);
        CheckTraceWith(source, optimization, 1);
    }
}

TEST_CASE("Fuzz: a closure assigned inside nested loops binds the outer local", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local v = tostring(1)
local n = 0
repeat
    repeat
        v = function(x) return x end
    until n >= 0
    n += 1
until n > 2
local function g() return v end
print(type(v), type(g())))LUA";
    for (int optimization : {0, 1})
        for (int debug : {1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Fuzz: a populated constructor is not sunk into the lazy side of or", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(probe = setmetatable({}, { __index = function(_, k) print("read", k) return 1 end })
local t = { n = probe.y }
local f = function() end or t
print(type(f)))LUA";
    for (int optimization : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        CHECK(output.find("or {") == std::string::npos);
        CheckTraceWith(source, optimization, 1);
    }
}

TEST_CASE("Fuzz: a reassigned parameter captured by a closure is not redeclared", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    print(b)
    if a then b = b .. "!" end
    return function() return b end
end
print(f(true, "x")(), f(false, "y")()))LUA";
    for (int optimization : {0, 1})
        for (int debug : {1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Check pending N9: debug level 2 names locals and parameters from debug info", "[Decompiler][CheckPending][Naming][Semantics]") {
    const std::string source = R"LUA(local function pick(first, second, third)
    local value
    repeat
        value = first and 1
        if not value then break end
        value = second or 2
    until true
    return value, third
end
local function walk(items)
    local total, count = 0, #items
    for index = 1, count do total += items[index] end
    for key, item in pairs(items) do total += key * item end
    local shadow = total
    do local shadow = shadow + 1 total = shadow end
    return total, shadow
end
print(pick(true, false), pick(false, true), pick(true, 5))
print(walk({ 3, 4, 5 })))LUA";
    const auto output = DecompileWith(source, 1, 2, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "local function pick(first, second, third)"));
    CHECK(lifting_semantics_test::Contains(output, "local value\n"));
    CHECK(lifting_semantics_test::Contains(output, "value = first and 1"));
    CHECK(lifting_semantics_test::Contains(output, "return value, third"));
    CHECK(lifting_semantics_test::Contains(output, "local total, count = 0, #items"));
    CHECK(lifting_semantics_test::Contains(output, "for index = 1, count do"));
    CHECK(lifting_semantics_test::Contains(output, "for key, item in pairs(items) do"));
    CHECK(lifting_semantics_test::Contains(output, "const shadow = total"));
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 2);
}

TEST_CASE("Check pending P9: vanilla decompilation keeps vector.create", "[Decompiler][CheckPending]") {
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith("local v = vector.create(1, 2, 3)\nprint(v, v.x)", optimization, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "Vector3"));
    CHECK(lifting_semantics_test::Contains(output, "vector.create"));
}

TEST_CASE("Check pending N6: export table reconstructs value and function declarations", "[Decompiler][CheckPending][Export]") {
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    const std::string source = "export local x = 5\nexport local y = 10\nexport function add(a, b) return a + b + x end\ny = add(y, 1)";
    const auto output = DecompileWith(source, optimization, debug, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "export local x"));
    CHECK(lifting_semantics_test::Contains(output, "export local y"));
    CHECK(lifting_semantics_test::Contains(output, "export local y = 10"));
    CHECK(lifting_semantics_test::Contains(output, "export function add("));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "table.freeze"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "__EXP"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "\nlocal x = 5\n"));
    const auto compiled = Luau::compile(output, Luau::CompileOptions{optimization, debug});
    REQUIRE_FALSE(compiled.empty());
    CHECK(compiled.front() != '\0');
}

TEST_CASE("Check pending N6: deferred export stores and ordinary frozen tables", "[Decompiler][CheckPending][Export]") {
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    const auto exported = DecompileWith(
        "local function make() return 7 end\nexport local value = make()\n"
        "export function get() return value end\nvalue = get() + 1",
        optimization, debug, static_cast<DecompilerFlags>(0)
    );
    INFO(exported);
    CHECK(lifting_semantics_test::Contains(exported, "export local value"));
    CHECK(lifting_semantics_test::Contains(exported, "export function get("));
    CHECK_FALSE(lifting_semantics_test::Contains(exported, "table.freeze"));
    const auto compiled = Luau::compile(exported, Luau::CompileOptions{optimization, debug});
    REQUIRE_FALSE(compiled.empty());
    CHECK(compiled.front() != '\0');

    const auto ordinary = DecompileWith("local t = {answer = 42}\nreturn table.freeze(t)", optimization, debug, static_cast<DecompilerFlags>(0));
    INFO(ordinary);
    CHECK(lifting_semantics_test::Contains(ordinary, "table.freeze"));
    CHECK_FALSE(lifting_semantics_test::Contains(ordinary, "export local"));
}

TEST_CASE("Check pending N6: generated parameter shadow keeps export table form", "[Decompiler][CheckPending][Export]") {
    const auto output = DecompileWith("export local arg0 = 5\nexport function f(value) return arg0 + value end", 0, 0, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "table.freeze"));
    const auto compiled = Luau::compile(output, Luau::CompileOptions{0, 0});
    REQUIRE_FALSE(compiled.empty());
    CHECK(compiled.front() != '\0');
}

TEST_CASE("Check pending N6: sole export function precedes its table", "[Decompiler][CheckPending][Export]") {
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    const auto output = DecompileWith("export function only() return 5 end", optimization, debug, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "export function only("));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "table.freeze"));
    const auto compiled = Luau::compile(output, Luau::CompileOptions{optimization, debug});
    REQUIRE_FALSE(compiled.empty());
    CHECK(compiled.front() != '\0');
}

TEST_CASE("Arithmetic: metatable-bearing division chains keep every operation", "[Decompiler][EvaluationOrder][Metatable]") {
    // `(__idiv(obj, 2)) // 4` must stay two calls with the same operand order; merging the divisors
    // would skip a user metamethod and change the trace.
    const std::string source = R"LUA(local calls = {}
local mt = {}
mt.__idiv = function(a, b)
    calls[#calls + 1] = "idiv:" .. typeof(a) .. ":" .. tostring(b)
    return setmetatable({ tag = #calls }, mt)
end
mt.__div = function(a, b)
    calls[#calls + 1] = "div:" .. typeof(a) .. ":" .. tostring(b)
    return setmetatable({ tag = #calls }, mt)
end
local obj = setmetatable({}, mt)
local half = obj // 2
local quarter = half // 4
local backward = 4 // half
local third = half / 3
print(#calls)
for index = 1, #calls do print(calls[index]) end
print(typeof(quarter), quarter.tag, typeof(backward), backward.tag, typeof(third), third.tag))LUA";
    for (int optimization = 0; optimization <= 2; optimization++)
        for (int debug = 0; debug <= 1; debug++)
            CheckTraceWith(source, optimization, debug);

    const auto output = DecompileWith(source, 1, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "// 2"));
    CHECK(lifting_semantics_test::Contains(output, "// 4"));
    CHECK(lifting_semantics_test::Contains(output, "4 //"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "// 8"));
}

// every proto's instructions with SSA versions and annotations dropped; line numbers and debug names are not compared
static std::string InstructionStream(const std::string &source) {
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(Luau::compile(source, Luau::CompileOptions{1, 0}), DecompilerFlags::PrintIR);
    REQUIRE(result.resultCode == DecompileResult::Success);
    static const std::regex instruction(R"(^\s+_\d+: (.*)$)"), noise(R"(/\*.*?\*/|#\d+|\s+$)");
    std::string stream;
    std::istringstream lines(result.irOutput);
    for (std::string line; std::getline(lines, line);)
        if (std::smatch match; std::regex_match(line, match, instruction))
            stream += std::regex_replace(match[1].str(), noise, "") + "\n";
    return stream;
}

static void CheckRecompilesIdentically(const std::string &source, int debug) {
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 1, debug, flags);
    INFO("debug " << debug << "\nsource:\n" << source << "\ndecompiled:\n" << output);
    const auto original = InstructionStream(source);
    REQUIRE_FALSE(original.empty());
    CHECK(InstructionStream(output) == original);
}

TEST_CASE("Server output recompiles to the original bytecode", "[Decompiler][CheckPending][Roundtrip]") {
    const int debug = 1;
    const std::string source = GENERATE(
        std::string(
            "local function noise(v)\n    local a = (v * 7919 + 104729) % 65536\n    local b = bit32.bxor(a, 23130) + 4660\n    local c = b - b % 256\n"
            "    return math.floor(c / 256)\nend\nlocal acc = 0\nfor i = 1, 50 do\n    acc = (acc + noise(i)) % 1000003\nend\nprint(acc)"
        ),
        std::string(
            "local function read(buf, offset)\n    local result = 0\n    local shift = 0\n    while true do\n        local b = buffer.readu8(buf, offset)\n"
            "        offset += 1\n        result = bit32.bor(result, bit32.lshift(bit32.band(b, 0x7F), shift))\n        if bit32.band(b, 0x80) == 0 then\n"
            "            return result, offset\n        end\n        shift += 7\n    end\nend\nlocal buf = buffer.create(3)\nbuffer.writeu8(buf, 0, 0x96)\n"
            "buffer.writeu8(buf, 1, 0x01)\nprint(read(buf, 0))"
        ),
        std::string(
            "local Store = { players = {} }\nlocal function chat(id, msg)\n    local player = Store.players[id]\n    if not player then\n        return\n    end\n"
            "    Store.last = { from = player.name, message = msg }\n    print(\"chat\")\nend\nStore.players[1] = { name = \"a\" }\nchat(1, \"hi\")\nchat(2, \"no\")\n"
            "print(Store.last.from, Store.last.message)"
        ),
        std::string(
            "local function wrap(t) return t end\nlocal R = { S = {} }\nfunction R.Define(...)\n    local n = select(\"#\", ...)\n    if n == 0 then\n"
            "        return wrap({ Type = \"Val\", Val = R.S })\n    end\n    local val = ...\n    return wrap({ Type = \"Val\", Val = val })\nend\n"
            "print(R.Define().Val == R.S, R.Define(7).Val)"
        ),
        std::string(
            "local V = {}\nV.__index = V\nV.__eq = function(a, b) return a.x == b.x and a.y == b.y end\n"
            "V.__lt = function(a, b) return a.x < b.x or (a.x == b.x and a.y < b.y) end\n"
            "local function new(x, y) return setmetatable({ x = x, y = y }, V) end\n"
            "print(new(1, 2) == new(1, 2), new(1, 2) == new(1, 3), new(1, 2) < new(1, 3), new(2, 0) < new(1, 9), new(1, 5) < new(1, 5))"
        ),
        std::string(
            "local function hash(h, x)\n    local q = math.floor(x * 8192 + 0.5) % 2147483647\n"
            "    h = (h * 1103515245 + q + 12345) % 2147483647\n    return h\nend\nprint(hash(7, 1.5), hash(3, 2.25))"
        )
    );
    CheckRecompilesIdentically(source, debug);
    CheckTraceWith(source, 1, debug, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}
TEST_CASE("Automatic service names stop at a redeclaration of the same local", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local RF = game:GetService(\"ReplicatedFirst\")\nlocal U = require(RF.Utilities)\nlocal M = {}\n"
                               "local key = U.RandomString(256)\nfunction M.new(x) return key .. x end\nreturn M";
    const auto output =
        DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    std::smatch module;
    REQUIRE(std::regex_search(output, module, std::regex(R"((?:local|const) (\w+) = \{\})")));
    CHECK(std::regex_search(output, std::regex("return " + module[1].str() + R"(\s*$)")));
    CHECK(lifting_semantics_test::Contains(output, "= game:GetService(\"ReplicatedFirst\")"));
}
TEST_CASE("Automatic names keep services PascalCase and camelCase looked-up instances", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local a = game:GetService(\"SoundService\")\nlocal b = workspace:WaitForChild(\"Humanoid\")\n"
                               "local c = workspace:FindFirstChild(\"UI\")\nlocal d = workspace:WaitForChild(\"HUDFrame\")\n"
                               "print(a, b, c, d)\nreturn a, b, c, d";
    const auto output =
        DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "const SoundService = game:GetService(\"SoundService\")"));
    CHECK(lifting_semantics_test::Contains(output, "const humanoid = workspace:WaitForChild(\"Humanoid\")"));
    CHECK(lifting_semantics_test::Contains(output, "const ui = workspace:FindFirstChild(\"UI\")"));
    CHECK(lifting_semantics_test::Contains(output, "const hudFrame = workspace:WaitForChild(\"HUDFrame\")"));
}
TEST_CASE("A value nothing tells a name for keeps its register's on every host", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local function f(x, y)\n    local a = x > 1\n    local b = y < 2\n    local c = x * 2\n    local d = y * 3\n"
                               "    print(a, b, c, d)\n    return a, b, c, d\nend\nreturn f";
    const auto host = GENERATE(DecompilerFlags::VanillaEnvironment, DecompilerFlags::AutoNameVariables);
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | host | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "f(arg0, arg1)"));
    CHECK(std::regex_search(output, std::regex(R"(print\(v\d+, v\d+, v\d+, v\d+\))")));
}
TEST_CASE("Automatic names see through and/or to the operand they yield", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local function f(c, x)\n    local a = c and c:FindFirstChildOfClass(\"Folder\")\n"
                               "    local b = c:FindFirstChild(\"Frame\") or c:WaitForChild(\"Frame\")\n    local d = x and x * 2\n    local e = x or {}\n"
                               "    print(a, b, d, e)\n    return a, b, d, e\nend\nreturn f(workspace, 1)";
    const auto output =
        DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(print\(folder, frame, v\d+, v\d+\))")));
}
TEST_CASE("Event handlers take the parameter names the engine API gives the event", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local Players = game:GetService(\"Players\")\nlocal RunService = game:GetService(\"RunService\")\n"
                               "local function added(p)\n    print(p.Name)\n    p.CharacterAdded:Connect(function(c) print(c.Name) end)\nend\n"
                               "Players.PlayerAdded:Connect(added)\nPlayers.PlayerRemoving:Connect(function(p) print(p, player) end)\n"
                               "local c = RunService.Heartbeat:Connect(function(dt) print(dt * 2) end)\n"
                               "local p2 = workspace.ChildAdded:Wait()\nprint(p2, c)\n";
    const auto output =
        DecompileWith(source, 1, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "local function onPlayerAdded(player)"));
    CHECK(lifting_semantics_test::Contains(output, "Players.PlayerAdded:Connect(onPlayerAdded)"));
    CHECK(lifting_semantics_test::Contains(output, "CharacterAdded:Connect(function(character)"));
    CHECK(std::regex_search(output, std::regex(R"(Heartbeat:Connect\(function\(deltaTime\b)")));
    CHECK(lifting_semantics_test::Contains(output, "print(child, connection)"));
    // the body reads a global of that name
    CHECK_FALSE(lifting_semantics_test::Contains(output, "PlayerRemoving:Connect(function(player)"));
}
TEST_CASE("Locals that reuse a dead local's register are named apart and stay locals", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local config = { get = function(self, key) return key end }\nlocal a = config:get(\"width\")\nprint(a)\n"
                               "local b = config:get(\"height\")\nprint(b, config)\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "print(width)"));
    CHECK(lifting_semantics_test::Contains(output, "print(height, "));
    CheckTraceWith(source, 1, 0, flags);
}
TEST_CASE("A lookup name given to a local leaves the constructor key it is stored under alone", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local function g(x)\n    local a = x:FindFirstChildOfClass(\"Folder\")\n    print(a)\nend\n"
                               "local function f(part)\n    local h = part.Parent:FindFirstChildOfClass(\"Folder\")\n    return { target = h }\nend\n"
                               "return f(workspace), g\n";
    for (const int debug : {0, 2}) {
        const auto output = DecompileWith(source, 1, debug,
                                          DecompilerFlags::AutoNameVariables | DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes |
                                              DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(std::regex_search(output, std::regex(R"(\{ target = \w+ \})")));
    }
}
TEST_CASE("Loop variables take a getter's element name and an unread key is a discard", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local M = {}\nfunction M.getItems() return { {1}, {2} } end\nfunction M:GetChildren() return {} end\n"
                               "for _, x in pairs(M.getItems()) do\n    for _, y in ipairs(x) do\n        print(y)\n    end\nend\n"
                               "for _, c in M:GetChildren() do print(c) end\nfor k, v in pairs(M) do print(k, v) end\nreturn M\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for _, item in pairs\()")));
    CHECK(std::regex_search(output, std::regex(R"(\n\s+for _, \w+ in ipairs\(item\))")));
    CHECK(std::regex_search(output, std::regex(R"(for _, child in \w+:GetChildren\(\))")));
    CHECK(std::regex_search(output, std::regex(R"(for k, v in pairs\()")));
    CheckTraceWith(source, 1, 0, flags);
}
TEST_CASE("Sibling functions share an inferred name that a nested closure reading it does not reuse", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local function a(x)\n    local p = x:get(\"width\")\n    print(p)\nend\n"
                               "local function b(y)\n    local q = y:get(\"width\")\n    print(q)\nend\n"
                               "local function c(z)\n    local r = z:get(\"width\")\n    return function()\n        local s = z:get(\"width\")\n"
                               "        print(r, s)\n    end\nend\nreturn a, b, c\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    const std::regex declared(R"((local|const) width = )");
    CHECK(std::distance(std::sregex_iterator(output.begin(), output.end(), declared), std::sregex_iterator()) == 3);
    CHECK(std::regex_search(output, std::regex(R"(print\(width, \w+\))")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "print(width, width)"));
    CheckTraceWith(source, 1, 0, flags);
}
TEST_CASE("A local function's parameter takes the name every call passes it", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local config = { get = function(self, key) return #key end }\n"
                               "local function show(a, b)\n    print(a, b)\nend\nlocal function mix(c)\n    print(c)\nend\n"
                               "local width = config:get(\"width\")\nlocal height = config:get(\"height\")\n"
                               "show(width, config.Scale)\nshow(width, config.Scale)\nmix(width)\nmix(height)\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(function \w+\(width, scale\))")));
    CHECK_FALSE(std::regex_search(output, std::regex(R"(function \w+\((width|height)\)\n)")));
    CheckTraceWith(source, 1, 0, flags);
}
TEST_CASE("A local or parameter only ever passed to a named parameter takes its name", "[Decompiler][CheckPending][Naming]") {
    const std::string source = "local function show()\n    print(target)\nend\n"
                               "local function track(target, speed)\n    return { target = target, speed = speed }\nend\n"
                               "local function relay(a, b)\n    return track(a, b)\nend\n"
                               "local Box = {}\nBox.__index = Box\nfunction Box.new()\n    return setmetatable({}, Box)\nend\n"
                               "function Box:tag(entry)\n    return { item = entry }\nend\n"
                               "local box = Box.new()\nlocal list = {}\n"
                               "for i = 1, 3 do\n    local t = tostring(i)\n    local s = i * 2\n    list[i] = relay(t, s)\nend\n"
                               "local function later()\n    local u = tostring(9)\n    return function()\n        return track(u, 1)\n    end\nend\n"
                               "local w = tostring(2)\ntrack(w, 1)\nlocal k = tostring(1)\n"
                               "print(box:tag(k).item, later()().target, list[2].speed, w)\nshow()\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(function \w+\(target, speed\)\n\s+return \w+\(target, speed\))")));
    CHECK(std::regex_search(output, std::regex(R"((local|const) target(: \w+)? = tostring\(i\))")));
    CHECK(std::regex_search(output, std::regex(R"((local|const) speed(: \w+)? = i \* 2)")));
    CHECK(std::regex_search(output, std::regex(R"((local|const) target(: \w+)? = tostring\(9\))")));
    CHECK(std::regex_search(output, std::regex(R"((local|const) item(: \w+)? = tostring\(1\))")));
    CHECK_FALSE(std::regex_search(output, std::regex(R"((local|const) target(: \w+)? = tostring\(2\))")));
    CheckTraceWith(source, 1, 0, flags);
}
TEST_CASE("Types cross method calls both ways", "[Decompiler][CheckPending][Types]") {
    const std::string source = "local Meter = {}\nMeter.__index = Meter\nfunction Meter.new()\n    return setmetatable({ total = 0 }, Meter)\nend\n"
                               "function Meter:add(amount, label)\n    self.total = self.total + amount\n    return label .. \"!\"\nend\n"
                               "function Meter:feed(value, tag)\n    return self:add(value, tag)\nend\n"
                               "function Meter:store(item)\n    self.item = item\nend\n"
                               "local m = Meter.new()\nm:store(5)\nprint(m.item, m:feed(2, \"x\"))\nreturn Meter\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::InferTypes | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(function \w+[.:]feed\((\w+, )?\w+: number, \w+: string\))")));
    CHECK(std::regex_search(output, std::regex(R"(function \w+[.:]store\((\w+, )?\w+: number\))")));
    CheckTraceWith(source, 1, 0, flags);
}
TEST_CASE("One arm split over repeats of its test joins back into one if", "[Decompiler][CheckPending][ControlFlow]") {
    const std::string source = R"LUA(local function measure(n, xs, s)
	local a, b, w
	local r0 = #xs + n
	local r1 = r0
	local c = r1
	if 3 < c then
		local r = string.len(s)
		local q = r
		local p = q
		w = p
	end
	if c > 3 then
		local r = w
		local q = r
		local p = q
		b = p
	end
	if 3 < c then
		local r = b
		local q = r
		local p = q
		a = p
	end
	if not (3 < c) then
		return c
	end
	local r = a * 2
	local q = r
	local p = q
	return c, p
end
local function keep(n)
	local a, b
	local r0 = n
	local r1 = r0
	local c = r1
	if c > 3 then
		local r = c - 5
		local q = r
		local p = q
		c = p
	end
	if c > 3 then
		local r = c * 2
		local q = r
		local p = q
		a = p
	end
	if c > 3 then
		local r = a
		local q = r
		local p = q
		b = p
	end
	return c, a, b
end
local calls = 0
local Rank = { __lt = function(l, r) calls = calls + 1 return l.v < r.v end }
local function order(x, y)
	local a, b
	local r0 = x
	local l = r0
	local r1 = y
	local h = r1
	if l < h then
		local r = l.v
		local q = r
		local p = q
		a = p
	end
	if l < h then
		local r = a
		local q = r
		local p = q
		b = p
	end
	return b
end
print(order(setmetatable({ v = 1 }, Rank), setmetatable({ v = 2 }, Rank)), calls)
print(measure(1, { 1, 2, 3 }, "abcd"))
print(measure(1, {}, "abcd"))
print(keep(9))
print(keep(5))
print(keep(1))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 0, 0, flags);
    INFO(output);
    const auto body = [&](size_t index) {
        size_t at = 0;
        for (size_t seen = 0; seen <= index; ++seen)
            at = output.find("local function", at) + 1;
        return output.substr(at, output.find("\nend\n", at) - at);
    };
    static const std::regex ifLine(R"(\n\s+(else)?if )");
    const auto tests = [](const std::string &text) { return std::distance(std::sregex_iterator(text.begin(), text.end(), ifLine), std::sregex_iterator()); };
    CHECK(tests(body(0)) == 1);
    // the first arm writes the tested local, the other two join
    CHECK(tests(body(1)) == 2);
    // two unknown operands may compare through a metamethod, once per test
    CHECK(tests(body(2)) == 2);
    CheckTraceWith(source, 0, 0, flags);
}
TEST_CASE("An inferred type does not keep the temporary of a swap", "[Decompiler][CheckPending][Locals]") {
    const std::string source = "local function gcd(n, m)\n    local a, b = n * 3 + 7, m * 5 + 2\n    local x0, x1 = 1, 0\n    while b ~= 0 do\n"
                               "        local q = a // b\n        a, b = b, a - q * b\n        x0, x1 = x1, x0 - q * x1\n    end\n    return a, x0\nend\n"
                               "local function turn(n)\n    local a, b, c = n + 1, n + 2, n + 3\n    for i = 1, n do\n        a, b, c = c, a, b\n    end\n"
                               "    return a, b, c\nend\nprint(gcd(4, 6))\nprint(turn(2))\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::InferTypes | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((\w+), (\w+) = \2, \1 - \w+ \* \2\n\s+(\w+), (\w+) = \4, \3 - \w+ \* \4\n)")));
    CHECK(std::regex_search(output, std::regex(R"((\w+), (\w+), (\w+) = \3, \1, \2\n)")));
    CheckTraceWith(source, 1, 0, flags);
}
static constexpr auto kNamingFlags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::OmitFissionComments;

TEST_CASE("A name two locals share is numbered in declaration order", "[Decompiler][Naming]") {
    const std::string source = R"LUA(
local a, b = ...
local first = a.speed
local second = b.speed
a.go()
b.go()
print(first, second, first + second)
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK(output.find("speed = ") < output.find("speed2 = "));
    CHECK(output.find("speed + speed2") != std::string::npos);
}

TEST_CASE("A class's functions on an instance become methods on self", "[Decompiler][Naming][ClassMethods]") {
    const std::string source = R"LUA(
local Counter = {}
Counter.__index = Counter
function Counter.new(start)
    local object = setmetatable({}, Counter)
    object.total = start
    return object
end
function Counter.add(object, amount)
    object.total = object.total + amount
    return object
end
function Counter.describe(label)
    return "counter " .. label
end
local c = Counter.new(2)
print(c:add(3).total, Counter.describe("x"))
return Counter
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK(output.find(":add(") != std::string::npos);
    CHECK(output.find("self.total") != std::string::npos);
    CHECK(output.find("return self") != std::string::npos);
    // nothing ties the parameter to an instance
    CHECK(output.find(":describe(") == std::string::npos);
    CheckTraceWith(source, 1, 0, kNamingFlags);
}

TEST_CASE("A named local keeps the list the register shows it held", "[Decompiler][Inlining][Naming]") {
    const std::string source = R"LUA(
local M = {}
function M.join(r)
    local out = { tostring(r.id), tostring(r.name) }
    return table.concat(out, ",")
end
function M.direct(r)
    return table.concat({ tostring(r.id), tostring(r.name) }, ";")
end
return M
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK(output.find("table.concat(parts, \",\")") != std::string::npos);
    CHECK(output.find("table.concat({ tostring(") != std::string::npos);
}

TEST_CASE("Independent stores of one value stay separate statements", "[Decompiler][MultipleAssignment]") {
    const std::string source = R"LUA(
local folder, part = ...
local held = folder.Name
part.Parent = folder
part.Label = held
print(part)
)LUA";
    const auto output = DecompileWith(source, 1, 1, kNamingFlags);
    INFO(output);
    CHECK(output.find(".Parent = ") != std::string::npos);
    CHECK(output.find(".Label = ") != std::string::npos);
    CHECK(output.find(".Parent, ") == std::string::npos);
}

TEST_CASE("Locals and parameters take the role the program gives them", "[Decompiler][Naming]") {
    const std::string source = R"LUA(
local signal, list, wanted = ...
local held = signal:Connect(print)
local at = table.find(list, wanted)
if at then
    table.remove(list, at)
end
local begun = os.clock()
local function each(run)
    for _ = 1, 3 do
        run()
    end
end
each(function() print(list) end)
each(function() print(wanted) end)
print(os.clock() - begun)
local function pressed(event)
    print(event.UserInputType, event.Position)
    return event.UserInputType == wanted
end
signal:Connect(pressed)
held:Disconnect()
if game:GetService("RunService"):IsServer() then
    print(held)
end
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK(output.find("connection:Disconnect()") != std::string::npos);
    CHECK(std::regex_search(output, std::regex(R"(table\.remove\(\w+, index\))")));
    CHECK(output.find("os.clock() - startTime") != std::string::npos);
    CHECK(output.find("callback()") != std::string::npos);
    CHECK(output.find("input.UserInputType") != std::string::npos);
}

TEST_CASE("A role two uses disagree on names nothing", "[Decompiler][Naming]") {
    const std::string source = R"LUA(
local function odd(value)
    print(value.KeyCode)
    value:Disconnect()
end
odd(...)
odd(nil)
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK(output.find("connection") == std::string::npos);
    CHECK(output.find("input") == std::string::npos);
}

TEST_CASE("Arithmetic on vectors and frames is not typed as a number", "[Decompiler][Types]") {
    const std::string source = R"LUA(
local part, scale = ...
local turned = part.CFrame * CFrame.Angles(0, scale, 0)
local offset = Vector3.new(1, 2, 3) * scale
local plain = scale + 2
local double = scale * 2
print(turned, offset, plain, double)
print(turned, offset, plain, double)
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(: number = [^\n]*(CFrame|Vector3))")));
    CHECK(std::regex_search(output, std::regex(R"(: number = \w+ \+ 2)")));
    CHECK_FALSE(std::regex_search(output, std::regex(R"(: number = \w+ \* 2)")));
}

TEST_CASE("What callers pass settles a parameter its body leaves open", "[Decompiler][Types]") {
    const auto output = DecompileWith(
        R"LUA(
local function between(a, b)
    return (a - b) * 0.5
end
local function half(n)
    return n / 2
end
local function label(who, tag)
    if who then
        print(who.Name, "[" .. tag .. "]")
    end
end
local function toggle(on)
    if on then
        print("on")
    end
end
local function named(first)
    if first then
        print("first")
    end
end
local function handed(n)
    return n / 2
end
local spare = ...
print(between(Vector3.new(1, 2, 3), Vector3.new(4, 5, 6)), half(3), half(#spare))
label({ Name = "x" }, 3) label(nil, 4)
toggle(true) toggle(spare == 1)
named(spare.Name) named(spare.Title)
print(handed(3), handed)
local function paint(tone, stuff, at)
    print(tone, stuff, at)
end
local red = Color3.fromRGB(255, 0, 0)
for i = 1, 3 do
    paint(red, Enum.Material.Wood, i)
end
print(red)
)LUA",
        1, 1, kNamingFlags
    );
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(function between\(\w+: Vector3, \w+: Vector3\))")));
    CHECK(std::regex_search(output, std::regex(R"(function half\(\w+: number\))")));
    CHECK(std::regex_search(output, std::regex(R"(function label\(\w+, \w+: number\))")));
    CHECK(std::regex_search(output, std::regex(R"(function toggle\(\w+: boolean\))")));
    CHECK(std::regex_search(output, std::regex(R"(function paint\(\w+: Color3, \w+: Enum\.Material, \w+: number\))")));
    // anything can call a function that is handed on
    CHECK(std::regex_search(output, std::regex(R"(function handed\(\w+\))")));
    // tested only, and given what nothing types
    CHECK(std::regex_search(output, std::regex(R"(function named\(\w+\))")));
}

TEST_CASE("A checked or raw read keeps the type of the value it returns", "[Decompiler][Types]") {
    const std::string source = R"LUA(
local input = ...
local checked = assert(input)
local raw = rawget(checked, "k")
local step = coroutine.wrap(print)
print(checked, raw, step, checked, raw, step)
)LUA";
    const auto output = DecompileWith(source, 1, 0, kNamingFlags);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(: boolean = (assert|rawget))")));
    CHECK(output.find(": thread = coroutine.wrap") == std::string::npos);
}

TEST_CASE("Blank lines set off runs of calls and compound statements", "[Decompiler][CheckPending][SourceGen]") {
    const std::string source = "local function f(a)\n    a.x = 1\n    a.y = 2\n    print(a.x)\n    print(a.y)\n    if a.x > 0 then\n        print(\"pos\")\n"
                               "    end\n    a.z = 3\n    return a\nend\nreturn f";
    const auto output = DecompileWith(source, 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(
        output, "    a.x = 1\n    a.y = 2\n\n    print(a.x)\n    print(a.y)\n\n    if a.x > 0 then\n        print(\"pos\")\n    end\n\n    a.z = 3\n    return a\nend\n\nreturn f"
    ));
}
TEST_CASE("A closure field of a table nested in a local constructor keeps its function", "[Decompiler][CheckPending][Semantics]") {
    const int debug = GENERATE(0, 1);
    const std::string source = "local TESTS = {\n    { name = \"a\", run = function() return \"abc\" end, expect = \"abc\" },\n"
                               "    { name = \"b\", run = function() return \"def\" end, expect = \"def\" },\n}\n"
                               "for _, test in ipairs(TESTS) do\n    print(test.name, test.run(), test.expect)\nend";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CHECK_FALSE(lifting_semantics_test::Contains(DecompileWith(source, 1, debug, flags), "= nil"));
    CheckTraceWith(source, 1, debug, flags);
}
TEST_CASE("An if-expression with a call arm reads back as one declaration", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local function name(buf, cursor)\n    local n = buffer.readu8(buf, cursor)\n    cursor += 1\n"
                               "    local text = if n > 0 then buffer.readstring(buf, cursor, n) else \"\"\n    cursor += n\n    return text, cursor\nend\n"
                               "local b = buffer.create(4)\nbuffer.writeu8(b, 0, 2)\nbuffer.writestring(b, 1, \"hi\")\nprint(name(b, 0))\nprint(name(buffer.create(1), 0))";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(= if \w+ > 0 then buffer\.readstring\()")));
    CheckRecompilesIdentically(source, 1);
    CheckTraceWith(source, 1, 1, flags);
}
TEST_CASE("A merged value copied into a call frame stays a local", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local function verts(o, t) t[1] = o.shape return t end\nlocal function pp(a, b, x, y) return x, y end\n"
                               "local function solve(a, b)\n    local va = a.shape == \"poly\" and a.verts or verts(a, {})\n"
                               "    local vb = b.shape == \"poly\" and b.verts or verts(b, {})\n    return pp(a, b, va, vb)\nend\n"
                               "print(solve({ shape = \"poly\", verts = 1 }, { shape = \"c\" }))\nprint(solve({ shape = \"poly\" }, { shape = \"poly\", verts = 2 }))";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return \w+\(\w+, \w+, \w+, \w+\))")));
    CheckTraceWith(source, 1, 1, flags);
}
TEST_CASE("A local's literal initializer stays when a later assignment reads it back", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local reserve, digest = 3, tonumber(\"5\")\nlocal n = 0\nrepeat\n    n += 1\n    local bag = 1.5\n"
                               "    reserve = (reserve * 7 + ((1.5 - #tostring(bag)) % 3)) % 9973\n"
                               "    bag = (bag * 7 + (#tostring(-digest) % 9973)) % 9973\n    print(reserve, bag)\nuntil n >= 2 or bag % 3 == 0";
    const int optimization = GENERATE(1, 2);
    const int debug = GENERATE(0, 1);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, optimization, debug, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local (\w+) = 1\.5\n[\s\S]*\1 = \(\1 \* 7 \+)")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "1.5 * 7"));
    CheckTraceWith(source, optimization, debug, flags);
}
TEST_CASE("A recovered call ending a loop body keeps the body's captured locals per iteration", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = "local made = {}\nlocal function keep(tag, f)\n    made[#made + 1] = { tag, f }\nend\n"
                               "for i = 1, 2 do\n    local shared = i * 10\n    keep(`n{i}`, function(d) shared += d return shared end)\nend\n"
                               "for k, v in { \"a\", \"b\", \"c\" } do\n    local seen = 0\n    local tagged\n    while true do\n        seen += 1\n"
                               "        local step = seen\n        if step == 1 then\n            tagged = function() seen += 1 return v .. seen .. step end\n        end\n"
                               "        if seen >= k then break end\n    end\n    keep(`g{k}`, tagged)\n    keep(`g{k}b`, function() return seen, tagged() end)\nend\n"
                               "for _, e in made do print(e[1], e[2](1)) end";
    const int debug = GENERATE(0, 1, 2);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    INFO(DecompileWith(source, 2, debug, flags));
    CheckTraceWith(source, 2, debug, flags);
}
TEST_CASE("A recovered call adjusted to one result keeps its parentheses as the last argument", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = "local function f()\n    return 1, 2, 3\nend\nlocal function count(...)\n    return select(\"#\", ...)\nend\n"
                               "print(count((f())), count(f()))";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "count((f()))"));
    CheckTraceWith(source, 2, 1, flags);
}
TEST_CASE("An inlined body whose folded test chose one arm is not recovered from the other arm's call", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = "local isEven, isOdd\nfunction isEven(n)\n    if n == 0 then\n        return true\n    end\n    return isOdd(n - 1)\nend\n"
                               "function isOdd(n)\n    if n == 0 then\n        return false\n    end\n    return isEven(n - 1)\nend\n"
                               "local memo = {}\nlocal function fib(n)\n    if n < 2 then\n        return n\n    end\n    local c = memo[n]\n    if c then\n        return c\n    end\n"
                               "    local v = fib(n - 1) + fib(n - 2)\n    memo[n] = v\n    return v\nend\n"
                               "local function ack(m, n)\n    if m == 0 then\n        return n + 1\n    elseif n == 0 then\n        return ack(m - 1, 1)\n    end\n"
                               "    return ack(m - 1, ack(m, n - 1))\nend\n"
                               "print(tostring(isEven(10)) .. tostring(isOdd(7)) .. fib(60) .. \",\" .. ack(2, 3))";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    INFO(DecompileWith(source, 2, 1, flags));
    CheckTraceWith(source, 2, 1, flags);
}
TEST_CASE("An inlined body whose lines all belong to nested inlined calls is recovered", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = "local function get_or(t, key, default)\n    local v = t[key]\n    if v == nil then\n        return default\n    end\n"
                               "    return v\nend\nlocal function read(cfg)\n    return get_or(cfg, \"width\", 80) + get_or(cfg, \"height\", 24)\nend\n"
                               "print(read({ width = 120 }), read({}))";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(read\(\{ width = 120 \}\))")));
    CHECK(std::regex_search(output, std::regex(R"(read\(\{\}\))")));
    CheckTraceWith(source, 2, 1, flags);
}
TEST_CASE("Inlined helpers in sibling functions do not recover the sibling body", "[Decompiler][CheckPending][Semantics]") {
    const std::string source =
        "local Expr = {}\nlocal function wrap(v)\n    if type(v) == \"table\" then return v end\n    return setmetatable({ value = v }, Expr)\nend\n"
        "local function node(kind, a, b)\n    return setmetatable({ kind = kind, a = a, b = b }, Expr)\nend\n"
        "function Expr.__add(x, y) return node(\"add\", wrap(x), wrap(y)) end\n"
        "function Expr.__sub(x, y) return node(\"sub\", wrap(x), wrap(y)) end\n"
        "local r = Expr.__sub(2, 3)\nprint(r.kind, r.a.value, r.b.value)\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    INFO(DecompileWith(source, 2, 1, flags));
    CheckTraceWith(source, 2, 1, flags);
}
TEST_CASE("A bracketed string index keeps its own object register", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string bracketed = "local state, api = { on = true }, { fill = function(a, b, c) print(a, b, c) end }\n"
                                  "local function step()\n    if state[\"on\"] then\n        api[\"fill\"](state[\"on\"], 0, 0)\n    end\nend\nlocal function reset() state = { on = false } end\nstep()\nreset()\nstep()";
    const std::string dotted = "local state, api = { on = true }, { fill = function(a, b, c) print(a, b, c) end }\n"
                               "local function step()\n    if state.on then\n        api.fill(state.on, 0, 0)\n    end\nend\nlocal function reset() state = { on = false } end\nstep()\nreset()\nstep()";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto bracketOutput = DecompileWith(bracketed, 1, 1, flags), dotOutput = DecompileWith(dotted, 1, 1, flags);
    INFO(bracketOutput << "\n---\n" << dotOutput);
    CHECK(lifting_semantics_test::Contains(bracketOutput, "[\"fill\"]("));
    CHECK_FALSE(lifting_semantics_test::Contains(dotOutput, "[\""));
    CheckRecompilesIdentically(bracketed, 1);
    CheckRecompilesIdentically(dotted, 1);
}
TEST_CASE("A builtin read through a bracketed library alias does not become a fastcall", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = [](const char *index) {
        return std::string("local lib = bit32\nlocal mix = lib") + index + "\nlocal keep = lib" + index + "\nlocal function hash(h, x)\n    return keep(mix(h, math.floor(x)), 65535)\nend\n"
               "print(hash(7, 3.5), hash(9, 12.25))";
    };
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto bracketOutput = DecompileWith(source("[\"bxor\"]"), 1, 1, flags), dotOutput = DecompileWith(source(".bxor"), 1, 1, flags);
    INFO(bracketOutput << "\n---\n" << dotOutput);
    CHECK(lifting_semantics_test::Contains(bracketOutput, "[\"bxor\"]"));
    CHECK_FALSE(lifting_semantics_test::Contains(dotOutput, "[\"bxor\"]"));
    CheckRecompilesIdentically(source("[\"bxor\"]"), 1);
}
TEST_CASE("Bare locals filled later and locals copied into a call frame keep their registers", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = GENERATE(
        std::string("local function run(code, input)\n    local pc = 1\n    local inst, op\n    while true do\n        inst = code[pc]\n        op = inst[1]\n"
                    "        if op == 0 then\n            return input\n        end\n        input += op\n        pc += 1\n    end\nend\n"
                    "print(run({ { 2 }, { 3 }, { 0 } }, 1))"),
        std::string("local function step(t, g, k)\n    local a = t[1]\n    local b = a + 1\n    while true do\n        local op = t[b]\n"
                    "        if op == 1 then\n            local c = t[b + 1]\n            return g(t, c, b)\n        end\n        b += k\n    end\nend\n"
                    "print(step({ 1, 1, 7 }, function(_, c, b) return c, b end, 1))")
    );
    CheckRecompilesIdentically(source, 1);
    CheckTraceWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}
TEST_CASE("A returned if-expression tests above the returned register", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = [](bool expression) {
        const std::string body = expression ? "    return if s.Type == \"A\" then \"A\" elseif s.Type == \"B\" then s.Name else `x{s.Index}`\n"
                                            : "    if s.Type == \"A\" then\n        return \"A\"\n    end\n    return `x{s.Index}`\n";
        return "local function pick(s)\n" + body + "end\nprint(pick({ Type = \"A\" }), pick({ Type = \"B\", Name = \"n\" }), pick({ Index = 3 }))";
    };
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto expressionOutput = DecompileWith(source(true), 1, 1, flags), statementOutput = DecompileWith(source(false), 1, 1, flags);
    INFO(expressionOutput << "\n---\n" << statementOutput);
    CHECK(lifting_semantics_test::Contains(expressionOutput, "return if "));
    CHECK_FALSE(lifting_semantics_test::Contains(statementOutput, "return if "));
    CheckRecompilesIdentically(source(true), 1);
    CheckRecompilesIdentically(source(false), 1);
    const std::string returnsLocal = "local function find(t, k)\n    local entry = t[k]\n    if entry.deleted then\n        return entry\n    end\n    return entry\nend\n"
                                     "print(find({ { deleted = true } }, 1))";
    CHECK_FALSE(lifting_semantics_test::Contains(DecompileWith(returnsLocal, 1, 1, flags), "return if "));
    CheckRecompilesIdentically(returnsLocal, 1);
}
TEST_CASE("A compound test whose body falls into the returned local stays one if", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local function g(o, f)\n    if o and f == \"x\" then\n        print(o)\n    end\n    return o\nend\n"
                               "local function k(o, f)\n    if o and f then\n        for _, v in o do\n            print(v)\n        end\n    end\n    return o\nend\n"
                               "print(g({}, \"x\"), k({ 1 }, true))";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "if not ("));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A closing if whose body returns keeps its arm ahead of the fallback return", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local ids = { a = 1 }\nlocal function resolve(name, fallback)\n    if ids then\n        local id = ids[name]\n        return id or fallback\n    end\n"
                               "    return fallback\nend\nlocal function reset() ids = nil end\nprint(resolve(\"a\", 0))\nreset()\nprint(resolve(\"a\", 0))";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "if not "));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("Both arms of a test fill the same bare local before its copied return", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local function pick(a, b)\n    local out\n    if not (a < b) then\n        out = \"x\"\n    else\n        out = \"y\"\n    end\n    return out\nend\n"
                               "print(pick(1, 2), pick(2, 1), pick(0 / 0, 1))";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "return \"y\""));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A dead local keeps its register until the next local reuses it", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = GENERATE(
        std::string("local function sum(t, depth)\n    local kind = type(t)\n    if kind == \"number\" then\n        return t\n    elseif kind ~= \"table\" then\n        return 0\n    end\n"
                    "    if depth > 3 then\n        return 1\n    end\n    local keys = {}\n    for k in pairs(t) do\n        keys[#keys + 1] = k\n    end\n    return #keys\nend\n"
                    "print(sum(5, 0), sum({ 1, 2 }, 0), sum({}, 9))"),
        std::string("local function walk(t)\n    local limit = #t\n    for index = 1, limit do\n        print(t[index])\n    end\nend\n"
                    "local function frames(t, size)\n    local out = {}\n    local count = math.floor(#t / size)\n    for i = 1, count do\n        out[i] = t[i]\n    end\n    return out\nend\n"
                    "walk({ 1, 2 })\nprint(#frames({ 1, 2, 3, 4 }, 2))")
    );
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "do\n        local"));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A long chain of updates to one local keeps every update one expression", "[Decompiler][CheckPending][Roundtrip]") {
    std::string source = "local function damp(seed, enable)\n    local value = seed % 10007\n    local steps = 0\n    if enable then\n";
    for (int i = 0; i < 200; ++i)
        source += i % 3 == 2 ? std::format("        value = (value + {} * 3) % 1000003\n", i * 37)
                             : std::format("        value = (value * {} + {}) % 1000003\n", i % 3 ? 17 : 31, i * 37);
    source += "        steps += 1\n    end\n    return value, steps\nend\nprint(damp(12, true))";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, " * 31\n"));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A return list whose earlier value reads only before the later one runs stays one return", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = R"(local function squares(limit)
    local index = 0
    return function()
        index += 1
        if index <= limit then
            return index, index * index
        end
    end
end
for i, sq in squares(4) do
    print(i, sq)
end)";
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A numeric loop that writes its own variable keeps the write on the loop variable", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = R"(local total = 0
for index = 1, 4 do
    index = index * 2
    total = (total * 7 + index) % 100003
end
print(total))";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(Luau::compile(output, Luau::CompileOptions{2, 0}) == Luau::compile(source, Luau::CompileOptions{2, 0}));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A returned local that its own expression updates stays an assignment", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = GENERATE(std::string("local p = 1\np = p * 2 + 9\nreturn p"), std::string("local p = tonumber(\"1\")\np = p * 2 + 9\nreturn p"));
    CheckRecompilesIdentically(source, 1);
}
TEST_CASE("A table accumulator rebuilt twice in a loop body stays one variable", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = "local function vec(x, y, z) return { x = x, y = y, z = z } end\n"
                               "local function add(a, b) return vec(a.x + b.x, a.y + b.y, a.z + b.z) end\n"
                               "local function scale(a, s) return vec(a.x * s, a.y * s, a.z * s) end\n"
                               "local function shade(lights, hit)\n    local result = scale(hit.color, 0.1)\n    for _, light in ipairs(lights) do\n"
                               "        local blocker = light.block\n        if blocker == nil then\n            local diffuse = math.max(0, light.power)\n"
                               "            result = add(result, scale(hit.color, diffuse * light.power))\n"
                               "            result = add(result, scale(vec(1, 1, 1), light.power * 0.5))\n        end\n    end\n    return result\nend\n"
                               "local r = shade({ { power = 2 }, { block = true }, { power = 3 } }, { color = vec(1, 2, 3) })\nprint(r.x, r.y, r.z)";
    const int optimization = GENERATE(1, 2);
    CheckTraceWith(source, optimization, 1);
}
TEST_CASE("A body ending in two nested inlined calls is recovered whole or not at all", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function vec(x, y, z)
    return { x = x, y = y, z = z }
end
local function sub(a, b)
    return vec(a.x - b.x, a.y - b.y, a.z - b.z)
end
local function scale(a, s)
    return vec(a.x * s, a.y * s, a.z * s)
end
local function dot(a, b)
    return a.x * b.x + a.y * b.y + a.z * b.z
end
local function reflect(d, n)
    return sub(d, scale(n, 2 * dot(d, n)))
end
local function bounce(d, hit, view)
    local spec = reflect(scale(d, -1), hit.n)
    return dot(spec, scale(view, -1))
end
print(bounce(vec(1, 2, 3), { n = vec(0, 1, 0) }, vec(0.5, 0.5, 1))))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A local read in a short-circuit right operand keeps its unconditional evaluation", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function watch(t)
    return setmetatable({}, { __index = function(_, k) print("get", k) return t[k] end })
end
local function contains(outer, inner)
    local inside = inner.x >= outer.x and inner.y >= outer.y
    local fits = not (inner.x + inner.w > outer.x + outer.w) and not (inner.y + inner.h > outer.y + outer.h)
    return inside and fits or false
end
print(contains(watch({ x = 5, y = 0, w = 1, h = 1 }), watch({ x = 0, y = 0, w = 1, h = 1 }))))LUA";
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A captured local stays one binding past an early return its code still reaches", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local d = a
    local p = {}
    while a > 100 do
        local g = function() return d end
        a -= 50
    end
    d = d * 31 + 10
    if d > 1000 then
        return d
    end
    d += 3
    local c = 0
    while c < 2 do
        c += 1
        p[#p + 1] = function(x) return x + c end
    end
    for i = 1, #p do
        d = d * 31 + p[i](i)
    end
    return d
end
print(f(1, 2), f(3, 4), f(200, 1)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("A captured local stays one binding past a return in a branch the capture never enters", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local t = 1 - b
    local hooks = {}
    if a > 10 then
        hooks[1] = function() return t end
    else
        if t > a then
            return 255, t
        end
        t = t * 31 + t
    end
    t += b
    for i = 1, #hooks do
        t = t * 3 + hooks[i]()
    end
    return t
end
print(f(3, 4), f(20, 4), f(3, -9)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, optimization, debug, flags);
}

TEST_CASE("A split declaration stays whole when a later condition reads the merged value", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function pick(...) end
local function triple(x) end
local function f(a, b, ...)
    local total = (if 0 <= -1 then math.max(a, b) else 2) - 64
    local function merge(amount, ...) end
    if (not (total % 2 == 0)) == ((b > 2 or total >= 1) and (a <= a or (total > a and a >= b))) then
        return -1 - bit32.bor(-a % 256, 170), pick(triple(merge(a) or (total > a and b or b)))
    end
end
print(pcall(f, -0.0, 0 / 0))
print(pcall(f, 3, 1)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 0, flags);
}

TEST_CASE("An inlined call stays ahead of an operand the inlined body reads after it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function triple(x)
    return x, x + 1, x + 2
end
local function mix(a, b)
    return b + ((a - a) + a)
end
local function f(a, b, ...)
    local sum = (... or 0)
    local pending = {}
    local function voice(amount, ...)
        a = (a * 31 + amount) % 9973
        return mix(math.max(sum + -1, (if 0.5 == a then b else a)), bit32.bor((amount or sum) % 256, 85))
    end
    local function bump(input)
        a = (a * 31 + input) % 9973
        return -3 % 7
    end
    local buf = { -3 }
    for pass = 1, #buf do
        for step = 0, 7, 3 do
            b = (b * 7 + bump(math.max(-pass, math.min(b + b, sum - sum))) + bump(voice(-3))) % 9973
            if (if pass < a and step == a then b else select(2, triple(10))) <= step then
            end
            return a - sum
        end
        pending[#pending + 1] = nil
    end
end
print(pcall(f, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
}

TEST_CASE("A captured local keeps one name across writes that reach its cell through temporaries", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function scan(a, b)
    local t = a - a
    t += #tostring(b)
    if math.abs(b) <= 200 then
        if a < t and t == a and b <= 255 then
            t -= b
            t = (t * 7 + b) % 9973
        end
    end
    local g = function() return -(b + t) end
    return t, g()
end
print(scan(3, 4))
print(scan(1, 4)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, optimization, debug, flags);
}

TEST_CASE("A captured merge read by a loop condition is declared ahead of its branches", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function scoreLease2(a, b, ...)
    local tally1 = (if 5 >= -(b) then ((a > b and a == b) and #`{13}:{a}` or (a - b)) else b)
    local shard4 = 0
    while shard4 < 4 do
        shard4 += 1
        local function trackRetry5(arg6)
            return (if ((arg6 ~= -3 and a == a)) == (1.5 <= tally1) then tally1 else #tostring(0.5))
        end
        b = (b * 31 + math.min(-(shard4), ((tally1 < a and b or 7) + (-3 - a)))) % 9973
    end
    local packet9 = 0
    repeat
        local packet10 = 7
        local retry11 = ((tally1 // 16) // 4)
        if (((packet9 >= a or packet9 > b) and (3 <= b) == (b > 64))) == (10 < -(0.5)) then
            tally1 = (tally1 * 7 + a) % 9973
        end
    until packet9 >= 3 or ((packet10 + 2) + a) > ((b <= -1 and packet10 or retry11) + (retry11 + tally1))
    return tally1
end
print(pcall(scoreLease2, -3, 2)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A per-iteration captured local written through temporaries stays declared inside its loop", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a)
    local fs = {}
    local g = 0
    repeat
        g += 1
        local m = 1.5
        for i = 0, 7, 3 do
            m = (m * 31 + i // 4) % 9973
            fs[#fs + 1] = function(x)
                m = (m * 7 + x) % 9973
                return m
            end
        end
    until g >= 3
    local s = 0
    for i = 1, #fs do
        s = (s * 3 + fs[i](i)) % 9973
    end
    return s
end
print(f(3), f(1)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 1, flags);
}

TEST_CASE("A test against a short-circuit value keeps every false edge on the elseif it skips to", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function alignVendor1(a, b)
    local tally1 = 64
    local tasks2 = {}
    if ((b * b) <= 10 and ((b % 4 == 0) == ((b ~= 255 and (a == 7 or 1 ~= tally1))) or not ((b == a or tally1 > b)))) then
    elseif a % 3 == 0 then
        if 100 > 13 then
            return 10, a, ((math.ceil(64) + math.max(a, tally1)) + (#tostring(-3) % 9973))
        end
        a, tally1 = ((bit32.bxor(tally1 % 256, 3) + #tostring(a)) - 7), a
        tally1 = (tally1 * 3 + #tostring((b * tally1))) % 9973
    end
    for step16 = 1, #tasks2 do
    end
end
print(pcall(function() return alignVendor1(0, 1.5), alignVendor1(1, 1.5) end)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 0, flags);
}

TEST_CASE("A test whose folded `or false` jumps over its own arm keeps the shared tail on every path", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(bannerRow22 = {}
local calls = 0
local function h(x, y) calls += 1 return x + y end
local function f(a, b)
    local d = #tostring(b)
    local s = b * 7 % 13
    local g = 0
    repeat
        g += 1
        local q = #`{a}:{b}`
        if (0.5 > a) == (#`{s}:{g}` > h(b, s)) then
            if -(a - s) <= b + b then
                b = (b * 3 + ((255 > a and (bannerRow22[g] ~= nil or (100 < 1.5 and q > s))) and ((s + s) - d) or b)) % 9973
            end
            local row = { math.max(q, math.floor(1.5)) * g, a, d - math.floor(a), h(q + d, a) }
        end
    until g >= 3 or q % 3 == 0
    return b
end
print(f(3, 4), calls))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 0, flags);
}

TEST_CASE("A local reusing a closed captured local's register is a new binding, not a write to the cell", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function scan(a, b)
    local digest = a + b
    local tasks = {}
    do
        local b = b + 13
        for step = 0, 2, 2 do
            if step >= 0 then
                b -= digest
            end
            tasks[#tasks + 1] = function()
                return 0.5 * (a + b)
            end
        end
    end
    local later
    later = function() end
    for pass = 1, #tasks do
        digest = (digest * 3 + tasks[pass](pass)) % 9973
    end
    return digest
end
print(pcall(scan, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A compound update of a captured local renames every write of its cell", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local M = (function()
local function resolveBanner1(a, b)
    local tally1 = (-((b - b)) + ((a - 10) - a))
    return tally1, ((#tostring(31) + tally1) + b), ((a - (b - -3)) + b)
end
local function auditBanner6(a, b)
    local total81 = (a * 7 - b)
    local handlers82 = {}
    total81 = (total81 * 3 + 255) % 9973
    local banner83 = (b + ((b - a) - (total81 or b)))
    local volleyBuf86 = { ((-1 * 0.5) + a), (resolveBanner1((7 // 16), total81) + ((-1 - total81) - (b + 0))), (if (banner83 + banner83) > math.abs(a) then (math.min(64, total81) or banner83) else 1), total81, (((a - banner83) - (a + a)) + total81) }
    if ((total81 + 0) % 97) >= (if (a ~= total81) == (total81 < total81) then (total81 + b) else (total81 + 1.5)) then
        total81 = (total81 * 31 + (1 + a)) % 9973
    end
    banner83, b = ((math.max(banner83, a) + (banner83 - banner83)) // 2), (((13 + b) - (total81 + a)) or (#volleyBuf86 - scanGuard2(-3, banner83)))
    total81 += (math.max(7, (volleyBuf86[31] or 5)) + banner83)
    trackSquad92 = function(amount93)
        total81 = (total81 * 31 + math.abs(#volleyBuf86)) % 9973
    end
    for i97 = 1, #handlers82 do
        total81 = (total81 * 7 + handlers82[i97](i97)) % 9973
    end
    return total81
end
return { selftest = selftest, resolveBanner1 = resolveBanner1, scanGuard2 = scanGuard2, settleSquad3 = settleSquad3, commitSquad4 = commitSquad4, commitRecoil5 = commitRecoil5, auditBanner6 = auditBanner6, tallySquad7 = tallySquad7, mergeRecoil8 = mergeRecoil8, expandMorale9 = expandMorale9, scoreRecoil10 = scoreRecoil10, trackRecoil11 = trackRecoil11, routeBanner12 = routeBanner12 }
end)()
print(pcall(M.auditBanner6, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A compound condition right after a value merge keeps its elseif on every false edge", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function pair(x) return x end
local function f(a, b)
    local t = b or (a + (b - a))
    if (t // 4) % 2 == 1 and (b > math.max(a, 13) or not (b <= 0 and (a > b or t == b))) then
        for p = 1, 3, 0.5 do end
        local function r(x) end
    elseif (#`{7}:{5}` + (b + b)) % 4 == 1 then
        while true do
            if a + a - t <= 5 then return 1 end
        end
    end
    local buf = { (b - (if 0.5 >= b then (b + a) else (t - a))), b, t, ((if a >= t then t else a) - b), (pair(#tostring(t))) }
end
print(pcall(f, 3, 4)) print(pcall(f, 3, 5)) print(pcall(f, 3, 1)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 0, flags);
}

TEST_CASE("A value arm that reaches the merge's continuation directly does not make the other arm the merge", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local tr = function(x)
        return -1
    end
    local r = 0
    while true do
        r += 1
        if r > 5 then
            break
        end
        a = (a * 3 + ((r >= a and a ~= b) and (math.max(a, 3) or b) or #tostring(0))) % 9973
        local ack = r + a
        for i = 1, 3 do
            local c = (ack >= 64 and 10 or tr(b - r))
            if r ~= 64 or c == 13 then
                return i, a
            end
        end
    end
end
print(pcall(f, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A return arm computing its values over several blocks inside a loop is not the loop exit", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function g(a, b)
    return a
end
local function f(a, b)
    if b ~= a then
        repeat
            local t = #`{10}:{7}`
            if (g(t, -1) >= 1.5 or (t ~= -1) == ((2 ~= 67) == (67 >= 67))) then
                return t + (31 - b), (b - ((if b == a then a else 31) or (-1 + t)))
            end
            local function h()
                t = (t * 3 + 1) % 9973
            end
        until payout >= 5 or t > a
    end
    return 0
end
print(pcall(f, 1, 3)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 2, flags);
}

TEST_CASE("A for loop ending an arm stops at the arm's jump-bridge merge", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function c1(a, b) end
local function f(a, b)
    local d = (((1.5 + -1) + b) - 255)
    local rl = function(x) return d + x end
    if c1(d - b, b) == (13 or (b % 9973)) then
        local p = 0
        repeat
            p += 1
            local function h(x)
                local t = { tostring(if x >= p then d else x) }
            end
        until p >= 2 or ch % 3 == 0
        if not (((d <= b or b == b) and (d == 1.5 or (1 <= d) == (-1 < p)))) then
            for i = 1, 4 do
                local h = function() end
            end
        elseif ((a + p) - d) % 4 == 0 then
        end
    elseif b > rl(a) then
    end
    return d, 7, (math.ceil(bit32.band(b % 256, 15)) or ((a * b) + (d + b)))
end
print(pcall(f, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A temporary feeding a captured loop local only through another local does not open its cell", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function g(a) return a * 2 end
local function f(a, b)
    local t = #`{(a ~= 100 and a or 1.5) + (a % 7)}:{g(a) + g(b)}`
    local hs = {}
    local c = 0
    while c < 7 and ((7 + a) % 3) >= -(t) do
        c += 1
        local function p() end
        local fr = a - b - t
        local s = function(x)
            return math.abs(a + fr - c)
        end
        hs[#hs + 1] = s
        fr = (fr * 3 + s(3)) % 9973
    end
    for i = 1, #hs do
        t = (t * 7 + hs[i](i)) % 9973
    end
    return t
end
print(pcall(f, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 0, flags);
}

TEST_CASE("A call reading a captured local is not moved past a write to it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local s = #`{b}:{a}` - a
    local get = function(x)
        return a
    end
    s, a = -(-(get(b))), s
    return s, a
end
print(pcall(f, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 2, flags);
}

TEST_CASE("An outer-iteration local captured in an inner loop through temporaries is declared in the outer body", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local d = (b + b)
    local hs = {}
    local acc = setmetatable({}, {})
    local r = 0
    repeat
        local m = d
        local g = 0
        repeat
            g += 1
            local bn = b
            m = (m * 7 + d) % 9973
            a = (a * 31 + bn) % 9973
            local function mv(x)
                return m
            end
            hs[#hs + 1] = mv
            m = m + 1
            local ms = function(x)
                local row = { a }
                return 1.5
            end
            d = (d * 3 + ms(g)) % 9973
        until g >= 3
    until m > (a - b)
    for i = 1, #hs do
        d = (d * 7 + hs[i](i)) % 9973
    end
    return d
end
print(pcall(f, -2.5, 3)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 0, flags);
}

TEST_CASE("A captured value-arm local read by its until stays declared per iteration", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local t = b
    local hs = {}
    local q = 0
    repeat
        q += 1
        local v = ((q <= b) and t or 1)
        t = t + v
        local function h(x)
            return v + x
        end
        hs[#hs + 1] = h
        local z = bit32.band(math.abs(-(0.5)) % 256, 85)
    until q >= 2 or not (v ~= t)
    for i = 1, #hs do
        t = (t * 7 + hs[i](i)) % 9973
    end
    return t
end
print(pcall(f, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 0, flags);
}

TEST_CASE("An empty for loop whose skip is threaded past a sibling loop keeps its own exit", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local t = (2 % 11)
    if (3 ~= b and (t + a) or (a + t)) ~= 0 then
        if (0 - a) < t then
            return t
        end
    elseif a > t then
        for i = 1, b % 5 + 2 do
        end
    else
        for j = 0, 4, 2 do
            b = (b * 7 + 4) % 9973
            t = (t * 7 + (a or b)) % 9973
        end
    end
    return t, a, b
end
print(pcall(f, 3, 4))
print(pcall(f, -5, 4))
print(pcall(f, -2, 3))
print(pcall(f, -2, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A comparison against a merged value keeps its operand order for __eq", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local log = {}
local meta = {}
meta.__eq = function(l, r) table.insert(log, l.n .. r.n) return false end
local function P(n) return setmetatable({ n = n }, meta) end
local function f(a, b)
    local t = P("t")
    local m = P("m")
    pcall(function()
        local n = P("n")
        if a == nil then
            t = n
        elseif (b ~= (if t == a then m else n)) == ((m == t) == (n == t)) then
            return 1
        end
    end)
    return 2
end
print(pcall(f, P("a"), P("b")))
print(table.concat(log, ",")))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("The caller's constant op on an inlined result is not another inlined call", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function f(a, b)
    local d = b
    local v = (a > 3) and (d // 16) or bit32.bor((pair(d)) % 256, 170)
    return v
end
print(pcall(f, 1, 1000))
print(pcall(f, 5, 1000)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A call that writes a captured local is not moved past a later read of it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function scanGain3(a, b, ...)
    local sum38 = math.max((3 + (b - a)), (31 - a))
    local function settleBus40(delta41)
        sum38 = (sum38 * 31 + delta41) % 9973
        return (sum38 - (a + math.ceil(a)))
    end
    local function mergeGain42(input43, ...)
        a = (a * 3 + b) % 9973
        return (if (a + a) >= sum38 then input43 else ((input43 % 11) or (b or a)))
    end
    local gain45 = 0
    while gain45 < 6 and not ((not (a < 1)) == ((b < 2 and (3 <= gain45 or sum38 < sum38)))) do
        b = (b * 3 + mergeGain42(31) + settleBus40(a)) % 9973
        local foldFade47
        foldFade47 = function(amount48)
        end
        local ok50, fault51 = pcall(function()
            if (if gain45 == 100 then (31 - a) else a) == gain45 then
            end
        end)
        sum38 = (sum38 * 31 + (if ok50 then 1 else 2) + (if type(fault51) == "number" then fault51 else 5)) % 9973
    end
    return sum38, b, (if sum38 % 2 == 1 then a else gain45)
end
local function mergeFade7(a, b)
    if math.ceil((if b <= b then b else a)) ~= math.max(bit32.band(sum91 % 256, 15), sum91) then
    end
end
print(pcall(scanGain3, 3, 4)))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A guard's else arm declaring locals read after it is flattened into the loop body", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local s = 0
    local l = 5
    repeat
        s += 1
        local r = math.floor(s * 2)
        b = (b * 3 + a) % 9973
        if (3 - (s - 64)) < l then
            break
        end
        local g = function(x)
            l -= 1
            return x + r
        end
        b = (b * 31 + g(l - b)) % 9973
        local function h(y, ...)
            return g(y + 1)
        end
    until s >= 3 or ((a - 3) > r) == (h(b) > g(l))
    return b, s
end
print(pcall(f, 3, 4))
print(pcall(f, 300, 4)))LUA";
    for (const int opt : {0, 1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A concat chain reading a local through its middle register is not moved past a write to it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local log = {}
local V = {}
local function mk(n)
    return setmetatable({ n = n }, V)
end
local function nv(x)
    return type(x) == "table" and x.n or x
end
V.__sub = function(a, b) log[#log + 1] = "sub" .. nv(a) .. "," .. nv(b) return mk((nv(a) - nv(b)) % 9973) end
V.__div = function(a, b) log[#log + 1] = "div" .. nv(a) .. "," .. nv(b) return mk((nv(a) * 7 + nv(b)) % 9973) end
V.__unm = function(a) log[#log + 1] = "unm" .. nv(a) return mk((9973 - nv(a)) % 9973) end
V.__concat = function(a, b) log[#log + 1] = "cat" .. nv(a) .. "," .. nv(b) return mk((nv(a) * 11 + nv(b)) % 9973) end
V.__call = function(a, x) log[#log + 1] = "call" .. nv(a) .. "," .. nv(x) return mk((nv(a) + nv(x) * 2) % 9973) end
local function expandPrice8(a, b)
    local x, y, z = mk(a), mk(b), mk(2)
    y, x = (x / y(z)), ((z .. z) .. (z .. ((y .. z) .. 1) .. x))
    x = (z .. (-x - z(2)) .. y)
    return table.concat(log, " ") .. "/" .. nv(x) .. nv(y) .. nv(z)
end
print(pcall(expandPrice8, 11, 5)))LUA";
    for (const int opt : {0, 1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A captured loop local reusing a dead earlier local's register stays per iteration", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function mergeBanner1(a, b)
    local sum1 = 2
    local morale8 = 0
    return sum1, (((a - 1) - morale8) // 4)
end
local function flattenGuard2(a, b)
    local digest18 = (math.abs((2 + b)) or math.max(a, (b + b)))
    local handlers19 = {}
    if ((a + digest18) == digest18) == (not ((a < b and (a <= a or digest18 > digest18)))) then
        a = (a * 31 + a) % 9973
    elseif b == a then
        if not ((-3 + b) == digest18) then
            local b = b + 7
            local text22 = ""
            for index23 = 1, 3 do
                text22 ..= index23 .. ";" .. (b + math.ceil(b))
            end
            local threat24 = ((digest18 - digest18) - -(mergeBanner1(digest18, a)))
        end
    end
    local guard25 = 0
    repeat
        guard25 += 1
        local threat26 = math.max(math.floor(a), math.floor(guard25))
        local trimRecoil27 = function(amount28)
            threat26 = (threat26 * 7 + amount28) % 9973
        end
        local function sweepThreat29(amount30)
            return math.min(threat26, (b + a))
        end
        handlers19[#handlers19 + 1] = sweepThreat29
    until guard25 >= 5 or threat26 > math.max((b - mergeBanner1(a, 10)), #`{#tostring(a)}:{bit32.bxor(digest18 % 256, 170)}`)
    for i31 = 1, #handlers19 do
        digest18 = (digest18 * 7 + handlers19[i31](i31)) % 9973
    end
    return digest18
end
print(pcall(flattenGuard2, 0, 2)))LUA";
    for (const int opt : {1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A nested repeat keeps the captured update after its inner loop", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function run(limit)
    local makers = {}
    local round = 0
    repeat
        round += 1
        local budget = round * 2
        local function make(scale)
            return function()
                budget = budget + scale
                return budget
            end
        end
        makers[#makers + 1] = make(round)
        local inner = 0
        while true do
            inner += 1
            if inner > round then
                break
            end
        end
        budget = budget + inner
    until budget > limit
    return round, makers
end
local rounds, makers = run(30)
for _, maker in ipairs(makers) do
    print(maker())
end
print(rounds))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    for (const int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 1, flags);
}
TEST_CASE("A while loop without a closeupvals keeps one shared captured cell", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local fns, s = {}, 0
local i = 0
local v
while i < 3 do
    i += 1
    v = i * 10
    if i > 1 then
        s += fns[i - 1]()
    end
    fns[i] = function()
        return v
    end
    v += 1
end
return s)LUA";
    for (const int opt : {0, 1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}
TEST_CASE("A captured outer local written in an inner for loop stays one binding", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function pick(...)
    local n = select("#", ...)
    return n + (a or 0) * 2 + (b or 0)
end
local function pair(x)
end
local function triple(x)
end
local function trackFrame1(a, b)
    local digest1 = #tostring(((b - a) + 64))
    for step5 = 1, #`{(if (64 <= a and digest1 > b) then b else (a - digest1))}:{select(2, triple(a))}` % 5 + 2 do
    end
    local symbol12 = (digest1 + (1 - (b + a)))
    local symbol19 = 0
    return digest1, symbol19, (symbol19 - #`{#`{0.5}:{b}`}:{math.min(digest1, symbol12)}`)
end
local function foldPayload2(a, b, ...)
    local total28 = -3
    if total28 <= trackFrame1((total28 - a), total28) then
        return 5
    end
end
local function scanFence8(a, b)
    local tally119 = a
    local handlers120 = {}
    if (1 * (a or b)) % 3 == 0 then
        local prefix121 = 0
        while prefix121 < 4 do
            prefix121 += 1
            local payload122 = (foldPayload2((tally119 + tally119), (10 - tally119)) - (foldPayload2(prefix121, 1.5) or b))
            for i123 = 1, 6 do
                local symbol125 = (prefix121 > a and (i123 + tally119) or tally119)
                trackPrefix126 = function(arg127)
                    payload122 = (payload122 * 3 + arg127) % 9973
                    return (if (payload122 % 2 == 1) == (a <= arg127) then (pick((triple(slice124))) // 4) else ((prefix121 - payload122) - bit32.bxor(b % 256, 85)))
                end
                handlers120[#handlers120 + 1] = trackPrefix126
                payload122 = (payload122 * 31 + trackPrefix126((((3 - symbol125) - prefix121) + (math.min(symbol125, b) // 2)))) % 9973
            end
        end
    end
    for index136 = 1, #handlers120 do
        tally119 = (tally119 * 3 + handlers120[index136](index136)) % 9973
    end
    return tally119, (a - (if (b ~= a) == (a > a) then (b + a) else (a or tally119))), (pair(((tally119 - 64) or tally119)))
end
print(pcall(scanFence8, 3, 4)))LUA";
    for (const int opt : {0, 1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("Arms sharing a body that holds a loop do not join inside that loop", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local t = 5
    if (b % 2 == 1 and (b % 3 == 1 or -3 < 31)) or (t <= 1.5 and a < b) then
        local c = 0
        repeat
            c += 1
            t = t * 7 % 9973
            if not (t % 4 == 0) then
            end
        until c >= 2
    end
    return t
end
print(f(1, -1), f(1, 1), f(1, 2)))LUA";
    for (const int opt : {1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A shared loop tail entered back through a continue bridge is copied into each arm", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function trackEnvelope2(a, b, ...)
    local tally8 = ((-1 - 7) == (b - 5) and a or 5)
    if (not ((tally8 == tally8 and (a < b or 0.5 >= tally8))) and ((b % 2 == 1 and (b % 3 == 1 or -3 < 31)) or (tally8 <= 1.5 and ((a < b or tally8 == tally8) or a ~= tally8)))) then
        local cue10 = 0
        repeat
            routeMix16 = function(delta17)
                tally8 = (tally8 * 7 + (if #`{voice11}:{b}` >= (tally8 + 1.5) then b else delta17)) % 9973
                return (((voice11 or b) + (a + -3)) * (bit32.bxor(a % 256, 15) - math.ceil(255)))
            end
            b = (b * 31 + routeMix16(cue10)) % 9973
            if not (math.max(b, tally8) % 4 == 0) then
            end
        until cue10 >= 2 or ((b >= 255) == (a ~= b)) == (#{ ... } ~= #tostring(b))
    end
    return tally8, (tally8 <= (a + 3) and a or (tally8 or (b or a)))
end
print(pcall(trackEnvelope2, 1, -1)))LUA";
    for (const int opt : {1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A captured local first assigned inside a nested repeat is declared per outer iteration", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function pick(...)
    local n = select("#", ...)
    return n + (a or 0) * 2 + (b or 0)
end
local function scoreCue1(a, b)
    local sum1 = 1.5
    return sum1
end
local function foldSample3(a, b)
    repeat
        local ok54, fault55 = pcall(function()
            if (5 >= (if tally41 ~= cue44 then b else 31)) == ((a % 4 == 0 or (cue44 >= cue44 and cue44 > 0))) then
            end
        end)
    until cue44 >= 4 or gain45 >= (if (tally41 > b and (b ~= gain45 or 7 ~= gain45)) then (a // 2) else #tostring(cue44))
end
local function trackEnvelope4(a, b)
    local digest64 = (b // 2)
    do
        if (scoreCue1(digest64, b) - (if b >= digest64 then digest64 else a)) < a then
            return (#tostring((b == digest64 and a or a)) + -((a + digest64))), (b // 4)
        end
    end
    local ok125, fault126 = pcall(function()
        if (a % 3 == 0 and (if total112 < 1.5 then cue114 else 255) > math.floor(a)) then
        end
    end)
end
local function trimGain8(a, b)
    local tally155 = a
    local tasks156 = {}
    local fade159, gain160 = (if ((b <= a and (a >= 31 or b >= tally155))) == (0.5 % 3 == 1) then b else -3)
    local cue161 = 0
    repeat
        cue161 += 1
        local gain162 = -1
        if (gain162 < (fade159 - b)) == (a == (-3 - fade159)) then
            gain162 = (gain162 * 31 + ((voice163 == a and ((cue161 == 1.5 or fade159 <= fade159) or (-1 < fade159) == (fade159 > 255))) and b or (0.5 - fade159))) % 9973
        end
        local fade164 = 0
        repeat
            fade164 += 1
            local bus165 = (if (a > fade164) == (tally155 % 2 == 0) then math.abs((fade159 or 7)) else pick(cue161))
            a, gain162 = (tally155 % 4 == 0 and (fade159 - (fade159 + 0)) or b), bus165
            local function mergeEnvelope166(delta167)
                return bit32.band(((delta167 * bus165) * (if a ~= delta167 then 7 else b)) % 256, 85)
            end
            gain162 = (gain162 * 31 + mergeEnvelope166((gain162 * (fade159 <= -3 and tally155 or gain162)))) % 9973
        until fade164 >= 2 or bus165 % 3 == 0
        local alignVoice168 = function(delta169)
            return gain162
        end
        tasks156[#tasks156 + 1] = alignVoice168
    until cue161 >= 4 or gain162 % 3 == 0
    for i170 = 1, #tasks156 do
        tally155 = (tally155 * 31 + tasks156[i170](i170)) % 9973
    end
    return tally155, bit32.bxor(b % 256, 15), (cue161 + trackEnvelope4((a + cue161), 1.5))
end
print(pcall(trimGain8, 8, 6)))LUA";
    for (const int opt : {0, 1, 2})
        CheckTraceWith(source, opt, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A comparison guarding a call result folds back into an and expression", "[Decompiler][CheckPending][Roundtrip]") {
    CheckRecompilesIdentically("local function f(a, b)\n    print(a == \"Instance\" and b:GetFullName(), \"x\")\nend\n"
                               "local function g(a, ...)\n    print(typeof(select(1, ...)) == \"Instance\" and select(1, ...), a)\nend\nf(1, 2)\ng(1, 2)",
                               1);
}

TEST_CASE("Back-to-back inlined calls of one callee recover as two calls", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nlocal function settle(wallet, deposit)\n    wallet.balance = deposit(25) + wallet.balance\n    return wallet\nend\n"
                               "function M.t(w, d)\n    settle(w, d)\n    settle(w, d)\n    return w.balance\nend\n"
                               "print(M.t({ balance = 1 }, function(x) return x end))\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(settle\(\w+, \w+\)\s+settle\(\w+, \w+\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("An inlined call whose callee inlined another recovers beside an unrelated body", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nlocal function vec(x, y, z)\n    return { x = x, y = y, z = z }\nend\n"
                               "local function add(a, b)\n    return vec(a.x + b.x, a.y + b.y, a.z + b.z)\nend\n"
                               "function M.f(p, q)\n    local v = vec(1, 2, 3)\n    local w = add(p, q)\n    return v, w\nend\n"
                               "local v, w = M.f({ x = 1, y = 2, z = 3 }, { x = 4, y = 5, z = 6 })\nprint(v.x, w.x, w.y, w.z)\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return vec\(\w+\.x \+ \w+\.x, \w+\.y \+ \w+\.y, \w+\.z \+ \w+\.z\))")));
    CHECK(std::regex_search(output, std::regex(R"([=,] add\(\w+, \w+\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A recovered call's result passed to another recovered call stays an argument", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nlocal function vec(x, y, z)\n    return { x = x, y = y, z = z }\nend\n"
                               "local function add(a, b)\n    return vec(a.x + b.x, a.y + b.y, a.z + b.z)\nend\n"
                               "local function scale(a, s)\n    return vec(a.x * s, a.y * s, a.z * s)\nend\n"
                               "function M.f(o, d, t)\n    local p = add(o, scale(d, t))\n    return p\nend\n"
                               "local p = M.f({ x = 1, y = 2, z = 3 }, { x = 4, y = 5, z = 6 }, 2)\nprint(p.x, p.y, p.z)\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(add\(\w+, scale\(\w+, \w+\)\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A recovered call nested in another keeps its register witness", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nlocal function vec(x, y, z)\n    return { x = x, y = y, z = z }\nend\n"
                               "local function sub(a, b)\n    return vec(a.x - b.x, a.y - b.y, a.z - b.z)\nend\n"
                               "local function scale(a, s)\n    return vec(a.x * s, a.y * s, a.z * s)\nend\n"
                               "local function dot(a, b)\n    return a.x * b.x + a.y * b.y + a.z * b.z\nend\n"
                               "function M.unit(a, l)\n    return scale(a, 1 / l)\nend\n"
                               "function M.reflect(d, n)\n    return sub(d, scale(n, 2 * dot(d, n)))\nend\n"
                               "function M.held(d, n)\n    local t = scale(n, 2 * dot(d, n))\n    return sub(d, t)\nend\n"
                               "local a, b = { x = 1, y = 2, z = 3 }, { x = 0, y = 1, z = 0 }\n"
                               "print(M.unit(a, 2).x, M.reflect(a, b).y, M.held(a, b).y)\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return scale\(\w+, 1 / \w+\))")));
    CHECK(std::regex_search(output, std::regex(R"(return sub\(\w+, scale\(\w+, 2 \* dot\(\w+, \w+\)\)\))")));
    CHECK(std::regex_search(output, std::regex(R"((?:local|const) \w+ = scale\(\w+, 2 \* dot\(\w+, \w+\)\)\s+return sub\(\w+, \w+\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("An inlined call whose constant argument folded into a table template recovers", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nlocal function makeWallet(balance)\n    local w = { balance = balance, deposits = 0 }\n"
                               "    local function deposit(amount)\n        w.deposits += 1\n        w.balance += amount\n        return amount\n    end\n"
                               "    return w, deposit\nend\nfunction M.t()\n    local wallet, deposit = makeWallet(100)\n    deposit(5)\n"
                               "    return wallet.balance, wallet.deposits\nend\nprint(M.t())\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((?:local|const) \w+, \w+ = makeWallet\(100\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("An inlined call with an early return recovers when its last instruction carries padding", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nlocal function vec(x, y, z)\n    return { x = x, y = y, z = z }\nend\n"
                               "local function scale(a, s)\n    return vec(a.x * s, a.y * s, a.z * s)\nend\n"
                               "local function normalize(a, l)\n    if l == 0 then\n        return vec(0, 0, 0)\n    end\n    return scale(a, 1 / l)\nend\n"
                               "function M.n(p, l)\n    local q = normalize(p, l)\n    print(q.x)\n    return q\nend\n"
                               "M.n({ x = 1, y = 2, z = 3 }, 2)\nM.n({ x = 1, y = 2, z = 3 }, 0)\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((?:local|const) \w+ = normalize\(\w+, \w+\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("An inlined call that never reads its parameter recovers with its evaluated argument", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nfunction M.f(a, b, s)\n    local pending = {}\n    for i = 1, 3 do\n"
                               "        local function tally(input)\n            return a\n        end\n        pending[#pending + 1] = tally\n"
                               "        a = (a * 3 + tally((31 - b) - s + math.min(s + a, 0))) % 9973\n    end\n    return a, #pending\nend\n"
                               "print(M.f(1, 2, 3))\nreturn M";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\w+ = \(\w+ \* 3 \+ tally\(31 - \w+ - \w+ \+ math\.min\(\w+ \+ \w+, 0\)\)\) % 9973)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A table sized by its later stores keeps its stores", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local M = {}\nM.x = 1\nM.y = 2\nfunction M.f()\n    return M.x\nend\nfunction M.g()\n    return M.y\nend\n"
                               "print(M.f(), M.g())\nreturn M";
    CheckRecompilesIdentically(source, 1);
}

TEST_CASE("A constructor of named fields compiled as a NEWTABLE keeps a bracketed key", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local I = {}\nfunction I.New(c, p)\n    return p\nend\nlocal function mk(parent)\n"
                               "    return I.New(\"Frame\", { A = 1, B = 2, Parent = parent, [\"L\"] = { x = 1, y = 2 } })\nend\n"
                               "print(mk(3).Parent)\nreturn mk";
    CheckRecompilesIdentically(source, 1);
}

TEST_CASE("An unread local whose arithmetic may run a metamethod stays, with a note saying why", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local mt = { __add = function(x, y)\n    print(\"add\")\n    return 0\nend }\n"
                               "local function f(a, b)\n    local unused = a + b\n    return 1\nend\n"
                               "print(f(setmetatable({}, mt), 2))\nreturn f";
    const auto noted = DecompileWith(source, 1, 1, DecompilerFlags::VanillaEnvironment);
    INFO(noted);
    CHECK(std::regex_search(noted, std::regex(R"((?:local|const) \w+ = \w+ \+ \w+)")));
    CHECK(noted.find("may invoke a metamethod") != std::string::npos);
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto quiet = DecompileWith(source, 1, 1, flags);
    INFO(quiet);
    CHECK(std::regex_search(quiet, std::regex(R"((?:local|const) \w+ = \w+ \+ \w+)")));
    CHECK(quiet.find("metamethod") == std::string::npos);
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("Arms decided by literals and never-written locals are dropped when asked, ones decided by globals stay", "[Decompiler][CheckPending][Roundtrip]") {
    const std::string source = "local OFF = false\nlocal n = select(\"#\", ...)\n"
                               "if 2 * 3 ~= 6 then\n    print(\"dead-a\")\nend\n"
                               "if #\"abc\" == 4 then\n    print(\"dead-b\")\nend\n"
                               "local first = OFF and print(\"dead-c\") or n\n"
                               "if math.pi > 3 then\n    print(\"kept-a\")\nend\n"
                               "if type(n) == \"number\" then\n    print(\"kept-b\")\nend\n"
                               "local function f()\n    if true then\n        return 1\n    end\n    return 2\nend\n"
                               "local box = setmetatable({}, { __lt = function()\n    print(\"lt\")\n    return true\nend })\n"
                               "if box < box and false then\n    print(\"dead-d\")\nend\n"
                               "for i = 1, 0 do\n    print(\"dead-e\", i)\nend\n"
                               "local j = 0\nwhile j > 0 do\n    print(\"dead-f\")\n    j = j - 1\nend\n"
                               "local acc = n\nif box < box then\n    acc += 1\nelse\n    acc += 1\nend\n"
                               "local again = true\nwhile again do\n    acc *= 2\n    again = false\nend\n"
                               "for i = 1, 1 do\n    acc += i\nend\n"
                               "local k = n\nrepeat\n    k += 1\n    acc += k\n    if k >= 3 then\n        break\n    end\nuntil acc > 1000\n"
                               "print(first, f(), acc)";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    CHECK(DecompileWith(source, 0, 1, flags).find("dead-b") != std::string::npos);
    for (const int opt : {0, 1}) {
        const auto output = DecompileWith(source, opt, 1, flags | DecompilerFlags::OptimizeIR);
        INFO("O" << opt << "\n" << output);
        CHECK(output.find("dead-") == std::string::npos);
        CHECK(output.find("kept-a") != std::string::npos);
        CHECK(output.find("kept-b") != std::string::npos);
        CHECK(output.find("return 2") == std::string::npos);
        CHECK(output.find("while") == std::string::npos);
        CHECK(output.find("for ") == std::string::npos);
        CHECK(output.find("break") == std::string::npos);
        CheckTraceWith(source, opt, 1, flags);
    }
}

TEST_CASE("Flattened state machines lose their dispatcher", "[Decompiler][CheckPending][Roundtrip]") {
    // numeric states with an arm that keeps the state, string states, arithmetic transitions, a counter-driven join
    const std::vector<std::string> sources = {
        "local n = select(\"#\", ...)\nlocal state = 3\nlocal acc = n\nrepeat\n    if state == 3 then\n        acc += 9\n        state = 1\n"
        "    elseif state == 1 then\n        if acc > 20 then\n            state = 0\n        else\n            acc += 6\n        end\n    end\n"
        "until state == 0\nprint(\"live\", acc)\nreturn acc",
        "local n = select(\"#\", ...)\nlocal state = \"init\"\nlocal acc = n\nwhile state ~= \"done\" do\n    if state == \"init\" then\n"
        "        acc += 5\n        state = \"loop\"\n    elseif state == \"loop\" then\n        if acc < 40 then\n            acc *= 2\n"
        "        else\n            state = \"tail\"\n        end\n    elseif state == \"tail\" then\n        acc -= 1\n        state = \"done\"\n"
        "    end\nend\nprint(\"live\", acc)\nreturn acc",
        "local n = select(\"#\", ...)\nlocal state = 7\nlocal acc = n\nwhile state ~= 0 do\n    if state == 7 then\n        acc += 2\n"
        "        state = state - 7 + 10\n    elseif state == 10 then\n        acc *= 3\n        state = state - 10 + 4\n"
        "    elseif state == 4 then\n        acc = acc + 7\n        state = 0\n    end\nend\nprint(\"live\", acc)\nreturn acc",
        "local n = select(\"#\", ...)\nlocal state = 1\nlocal acc = n + 5\nlocal step = 0\nwhile state ~= 0 do\n    if state == 1 then\n"
        "        step += 1\n        if step <= 2 then\n            if step == 1 then\n                state = 4\n            else\n"
        "                state = 6\n            end\n        else\n            state = 0\n        end\n    elseif state == 4 then\n"
        "        acc += 10\n        state = 7\n    elseif state == 6 then\n        acc *= 3\n        state = 7\n    elseif state == 7 then\n"
        "        acc -= 1\n        state = 1\n    end\nend\nprint(\"live\", acc)\nreturn acc",
    };
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    for (const auto &source : sources) {
        const auto output = DecompileWith(source, 1, 1, flags);
        INFO(source << "\n--\n" << output);
        // `step == 1` is the program's own
        const std::regex test(R"((==|~=) (\d+|"\w+")( then| do|$))");
        CHECK(std::distance(std::sregex_iterator(output.begin(), output.end(), test), {}) == (source.find("step == 1") != std::string::npos));
        CheckTraceWith(source, 1, 1, flags);
    }
}

TEST_CASE("Junk table tests inside a flattened dispatcher do not pass for its state", "[Decompiler][CheckPending][Obfuscation]") {
    const auto source = R"LUA(local function f(n)
    local h = 0
    local s = 2
    while s ~= 0 do
        if s == 1 then
            h += n
            local j = {} j.k = 10 if j.k ~= 10 then print("dead1") end
            if h > 20 then s = 0 else s = 3 end
        elseif s == 2 then
            h += 2
            local j = {} j.k = 20 if j.k ~= 20 then print("dead2") end
            s = 1
        elseif s == 3 then
            h *= 2
            local j = {} j.k = 30 if j.k ~= 30 then print("dead3") end
            s = 1
        end
    end
    return h
end
print(f(7), f(3)))LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(== [123] then)")));
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("Bounds no number meets fold away when the local only ever holds numbers", "[Decompiler][CheckPending][Optimization]") {
    const auto source = R"LUA(local n = #{...}
local acc = n
if acc > 5 then
    if acc <= 5 then
        acc = acc * 100
    end
end
acc += 3
local k = #{...}
local function retype() k = tostring(k) end
if k > 1 and k < 1 then print("retyped") end
print(acc, k))LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("* 100") == std::string::npos);
    CHECK(output.find("\"retyped\"") != std::string::npos);
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("Fresh table tests inside a dispatcher fold unless the table escapes", "[Decompiler][CheckPending][Obfuscation]") {
    const auto source = R"LUA(local function grow(t) t[#t + 1] = 0 end
local function f(n)
    local h, s = 0, 1
    while s ~= 0 do
        local t = {35, 37, 43}
        if #t ~= 3 then print("dead1") end
        if s == 1 then
            local u = {} u.k = 4 u.k = 9
            if u.k ~= 9 then print("dead2") end
            h += n
            s = 2
        elseif s == 2 then
            local w = {} w[1] = 58 w[2] = 11
            if #w ~= 2 or w[1] ~= 58 then print("dead3") end
            h *= 3
            s = 3
        elseif s == 3 then
            local q = {1, 2, 3}
            grow(q)
            if #q ~= 3 then h += 100 end
            s = 0
        end
    end
    return h
end
print(f(7), f(2)))LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("dead") == std::string::npos);
    CHECK(output.find("100") != std::string::npos);
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("With OptimizeIR, tests over string order, numeric strings and printed numbers fold as the VM decides them", "[Decompiler][CheckPending][Optimization]") {
    const auto source = R"LUA(local n = select("#", ...)
local small, big = "9", "10"
if small < big then print("dead-order") else print("live", n) end
if "Z" < "a" then print("live-upper") else print("dead-upper") end
local text = "10"
if text == 10 then print("dead-eq") end
if text + 0 == 10 then print("live-coerce") else print("dead-coerce") end
if 1e15 .. "" ~= "1000000000000000" then print("dead-fixed") end
if 2 ^ 53 .. "" ~= "9007199254740992" then print("dead-pow") end
if 1e22 .. "" ~= "1e+22" then print("dead-sci") end
if 0.1 + 0.2 .. "" == "0.3" then print("dead-sum") end
if 1e-5 .. "" ~= "0.00001" then print("dead-small") end
if 1e-7 .. "" ~= "1e-07" then print("dead-tiny") end
local none = nil
if (none or false) ~= false then print("dead-or") end
if (none and 1) ~= nil then print("dead-and") end
local rec = {x = 26, y = 72, 4}
if rec.x + rec.y ~= 98 or rec[1] ~= 4 or rec.z ~= nil then print("dead-rec") end
local grown = {x = 1}
grown.x = 2
if grown.x ~= 1 then print("live-grown") end
local w = 0
for i = 1, 2 do
    w = 0.1
    if w + 0.2 == 0.3 then print("dead-float") end
end
local c = 1
local function bump() c = 2 end
c = 1
bump()
if c == 2 then print("live-captured") end
print(...))LUA";
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
    INFO(output);
    CHECK(output.find("dead-") == std::string::npos);
    CHECK(output.find("live-upper") != std::string::npos);
    CHECK(output.find("live-coerce") != std::string::npos);
    CHECK(output.find("live-grown") != std::string::npos);
    CHECK(output.find("live-captured") != std::string::npos);
    CheckTraceWith(source, 0, 1);
}

TEST_CASE("With OptimizeIR, overwritten fresh fields, code after endless loops and repeated guards are pruned", "[Decompiler][CheckPending][Optimization]") {
    const auto source = R"LUA(local n = select("#", ...)
local config = {}
config.mode = "dead-store"
config.mode = "fast"
print(config.mode)
local seen = {}
seen.mode = "kept-store"
print(seen)
seen.mode = "after"
local function spin(limit)
    local i = 0
    repeat
        i += 2
        if i > limit then return i end
    until false
    print("dead-after")
    return -1
end
local ok = n >= 1
if ok then print("a") end
if ok then print("b") end
while ok do print("c") break end
print(spin(n + 5), ...))LUA";
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
    INFO(output);
    CHECK(output.find("dead-") == std::string::npos);
    CHECK(output.find("kept-store") != std::string::npos);
    size_t tests = 0;
    for (size_t at = output.find("if "); at != std::string::npos; at = output.find("if ", at + 1))
        ++tests;
    CHECK(tests == 2);
    CheckTraceWith(source, 0, 1);
}

TEST_CASE("An inferred function type annotation parses", "[Decompiler][CheckPending][TypeInference]") {
    const auto source = R"LUA(local function every(interval, name, job)
    return function()
        print(interval, name)
        job()
    end
end
local function retry(times, action)
    for attempt = 1, times do
        if action(attempt) then return true end
    end
    return false
end
every(1, "tick", function() end)()
print(retry(3, function(attempt) return attempt > 1 end)))LUA";
    CheckTraceWith(source, 1, 1, DecompilerFlags::InferTypes);
    CheckTraceWith(source, 2, 1, DecompilerFlags::InferTypes);
}

TEST_CASE("Locals the bytecode type info annotates keep their declaration and type", "[Decompiler][CheckPending][TypeInference]") {
    const auto source = R"LUA(local store = {}
local function load(key)
    local id: number = store[key]
    local title: string = store[key .. ":title"]
    local position: vector = rawget(store, "position")
    return id, title, position
end
local function pair(source)
    local first: string, second: number = source[1], source[2]
    return first, second
end
local function receiver(value)
    return (false):set(value)
end
local function hosted(record: { x: number }, signal: Signal, nothing: nil)
    store.record = record
    local out = {}
    local count: number = record.count
    out[1] = count
    return signal, out
end
print(load, pair, receiver, hosted))LUA";
    lifting_semantics_test::EnableLuauFFlagsOnce();
    for (const int optimization : {0, 1, 2}) {
        Luau::CompileOptions options{optimization, 0};
        options.typeInfoLevel = 1;
        Decompiler decompiler{};
        const auto result = decompiler.DecompileVanillaBytecode(Luau::compile(source, options), static_cast<DecompilerFlags>(0));
        REQUIRE(result.resultCode == DecompileResult::Success);
        const auto &output = result.decompilationOutput;
        INFO("O" << optimization << "\n" << output);
        for (const auto *typed : {": number = ", ": string = ", ": vector = rawget(", ": { [any]: any }, ", ": userdata, ", ": nil)"})
            CHECK(output.find(typed) != std::string::npos);
        CHECK(std::regex_search(output, std::regex(R"((local|const) \w+: string = \w+\[1\]\s+(local|const) \w+: number = \w+\[2\])")));
        CHECK(std::regex_search(output, std::regex(R"(return \(false\):set\()")));
        CHECK(std::regex_search(output, std::regex(R"(: number = \w+\.count\s+\w+\[1\] = )")));
        CHECK(!Luau::compile(output, options).empty());
    }
}

TEST_CASE("coroutine.finally types its thread and names the callback status", "[Decompiler][CheckPending][TypeInference]") {
    const auto source = R"LUA(local function watch(co)
    coroutine.finally(co, function(status, ...)
        print(status, ...)
    end)
end
watch(coroutine.create(print)))LUA";
    for (const int optimization : {1, 2}) {
        const auto output = DecompileWith(source, optimization, 0, DecompilerFlags::InferTypes);
        INFO(output);
        CHECK(output.find("co: thread") != std::string::npos);
        CHECK(output.find("function(status: string") != std::string::npos);
        CheckTraceWith(source, optimization, 0, DecompilerFlags::InferTypes);
    }
}

TEST_CASE("Parameters take the types library calls and typed callees require, locals the types library calls return", "[Decompiler][CheckPending][TypeInference]") {
    const auto source = R"LUA(local function writePair(target, offset, left)
    buffer.writeu16(target, offset, left)
end
local function writeAt(target, offset, value)
    writePair(target, offset, value)
end
local function push(list, item)
    table.insert(list, item)
end
local function label(text)
    local size = string.len(text)
    return string.upper(text), size
end
local blob = buffer.create(4)
writeAt(blob, 0, 7)
local items = {}
push(items, 1)
print(buffer.readu16(blob, 0), #items, label("ab")))LUA";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source, 1, debug, DecompilerFlags::InferTypes);
        INFO(output);
        CHECK(std::regex_search(output, std::regex(R"(function writePair\(\w+: buffer, \w+: number, \w+: number\))")));
        CHECK(std::regex_search(output, std::regex(R"(function writeAt\(\w+: buffer, \w+: number, \w+: number\))")));
        CHECK(std::regex_search(output, std::regex(R"(function push\(\w+: \{ any \},)")));
        CHECK(std::regex_search(output, std::regex(R"(function label\(\w+: string\))")));
        CHECK(std::regex_search(output, std::regex(R"(\w+: number = string\.len\()")));
        CheckTraceWith(source, 1, debug, DecompilerFlags::InferTypes);
    }
}

TEST_CASE("Uses inside closures and loop bounds type a parameter, uses that disagree leave it open", "[Decompiler][CheckPending][TypeInference]") {
    const auto source = R"LUA(local function schedule(delay, label)
    print("schedule", delay, label)
end
local function every(interval, name)
    return function()
        schedule(interval, name)
    end
end
local function count(limit)
    local total = 0
    for i = 1, limit do total += i end
    return total
end
local function inspect(store, mixed)
    print(rawget(store, "k"), tostring(mixed))
    return string.len(mixed), math.abs(mixed)
end
every(1, "tick")()
print(count(3), pcall(inspect, {}, 2)))LUA";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::InferTypes);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(function schedule\(\w+: number, \w+: string\))")));
    CHECK(std::regex_search(output, std::regex(R"(function count\(\w+: number\))")));
    CHECK(std::regex_search(output, std::regex(R"(function inspect\(\w+, \w+\))")));
    CheckTraceWith(source, 1, 1, DecompilerFlags::InferTypes);
}

TEST_CASE("A call result moved into a dead local's register declares a new local", "[Decompiler][CheckPending][RegisterReuse]") {
    const auto source = R"LUA(local function build(seed)
    local text = string.rep("ab", seed)
    local size = string.len(text)
    local loud = string.upper("hey")
    return size, loud
end
print(build(2)))LUA";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::InferTypes);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((local|const) \w+: string = string\.upper\("hey"\))")));
    CheckTraceWith(source, 1, 1, DecompilerFlags::InferTypes);
}

TEST_CASE("A class method's branch value is declared inside the method", "[Decompiler][CheckPending][Class]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::vector<std::pair<Luau::FValue<bool> *, bool>> saved;
    for (auto *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (std::strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 || std::strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0) {
            saved.emplace_back(flag, flag->value);
            flag->value = true;
        }
    REQUIRE(saved.size() == 2);
    const auto source = R"LUA(local class Node
    public key
    public left
    public right
    function contains(self, key)
        if key == self.key then
            return true
        end
        local child = if key < self.key then self.left else self.right
        return child ~= nil and child:contains(key)
    end
end
print(Node { key = 1 }:contains(1), Node { key = 2 }:contains(1))
)LUA";
    const auto output = DecompileWith(source, 1, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((local|const) (\w+) = if \w+ < self\.key then self\.left else self\.right)")));
    CheckTraceWith(source, 1, 1);
    for (auto [flag, value] : saved)
        flag->value = value;
}

TEST_CASE("A literal test that holds a fraction keeps its literals at O0", "[Decompiler][CheckPending][Numbers]") {
    const auto source = R"LUA(local function f(b, p, t)
    b = (b * 31 + (if 1.5 >= -(2) then 100 else #tostring((p + t)))) % 9973
    local c = (1.25 < 2) and b or -b
    return b, c
end
print(f(3, 1, 2))
)LUA";
    const auto output = DecompileWith(source, 0, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(output.find("1.5") != std::string::npos);
    CHECK(output.find("1.25") != std::string::npos);
    CheckTraceWith(source, 0, 1);
}

TEST_CASE("A nil local tested before a class reuses its register keeps its own name", "[Decompiler][CheckPending][Class]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::vector<std::pair<Luau::FValue<bool> *, bool>> saved;
    for (auto *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (std::strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 || std::strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0) {
            saved.emplace_back(flag, flag->value);
            flag->value = true;
        }
    REQUIRE(saved.size() == 2);
    const auto source = R"LUA(local function make()
    local probe = nil probe = probe
    if probe then
        print("dead-1")
    elseif probe ~= nil then
        print("dead-2")
    end
    local class Counter
        public n
    end
    return Counter
end
print(make() ~= nil)
)LUA";
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OptimizeIR);
    INFO(output);
    CHECK(output.find("dead-") == std::string::npos);
    CHECK(output.find("~= Counter") == std::string::npos);
    CheckTraceWith(source, 0, 1);
    for (auto [flag, value] : saved)
        flag->value = value;
}

TEST_CASE("A module function stays a dot function unless a call site uses it as a method", "[Decompiler][CheckPending][Methods]") {
    const auto source = R"LUA(local M = {}
M.v = 4
function M.run(graph, source)
    return graph[source]
end
function M.get(self)
    return self.v
end
print(M.run({ a = 1 }, "a"), M:get())
return M)LUA";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(function \w+\.run\(\w+, \w+\))")));
    CHECK(std::regex_search(output, std::regex(R"(function \w+:get\(\))")));
    CheckTraceWith(source, 1, 1, DecompilerFlags::OmitFissionComments);
}

TEST_CASE("A binary string renders as ASCII escapes while UTF-8 text stays readable", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local blob = "\128\200\255\226\130\170\195\169\194\133\226\128\168\239\187\191tail"
local text = "h\195\169llo \226\130\172"
local out = {}
for i = 1, #blob do out[i] = string.byte(blob, i) end
print(table.concat(out, ","), text, #text))LUA";
    for (const auto &[optimization, debug] : {std::pair{0, 2}, std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find(R"(\226\130\170\195\169)") != std::string::npos);
        CHECK(output.find("h\xC3\xA9llo \xE2\x82\xAC") != std::string::npos);
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("A comment quoting bytecode-controlled text cannot end early or carry raw bytes", "[Decompiler][CheckPending][Roundtrip]") {
    SourceGenerator generator;
    CommentNode block("name]]print(1)--[[\n\x80\x01", false);
    block.Accept(&generator);
    CommentNode line(std::string("tail\r\xFF"), false);
    line.Accept(&generator);
    const auto output = generator.buffer.str();
    INFO(output);
    CHECK(output.find("--[=[ name]]print(1)--[[") != std::string::npos);
    CHECK(output.find(R"(\128\001)") != std::string::npos);
    CHECK(output.find("]=]") != std::string::npos);
    CHECK(output.find(R"(-- tail\013\255)") != std::string::npos);
    CHECK(std::ranges::none_of(output, [](const char c) { return static_cast<unsigned char>(c) >= 0x80; }));
}

TEST_CASE("AST JSON keeps binary strings lossless and the document valid UTF-8", "[Decompiler][CheckPending][Roundtrip]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    Decompiler decompiler{};
    const auto result = decompiler.DecompileTestCode(
        R"LUA(print("\128\200\226\130\170", "h\195\169llo"))LUA", DecompilerFlags::CaptureAST, Luau::CompileOptions{1, 1}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.astJson);
    CHECK(result.astJson.find("\"value\":\"\\u0080\\u00c8\\u00e2\\u0082\\u00aa\",\"encoding\":\"latin1\"") != std::string::npos);
    CHECK(result.astJson.find("\"value\":\"h\xC3\xA9llo\",\"encoding\":\"utf8\"") != std::string::npos);
    CHECK(Fission::IsUtf8Text(result.astJson));
}

TEST_CASE("A Random.new result is named rng, not the random global", "[Decompiler][CheckPending][Naming]") {
    const auto output = DecompileWith(R"LUA(local r = Random.new(7)
print(r:NextNumber(), r:NextInteger(1, 6)))LUA", 1, 0, DecompilerFlags::AutoNameVariables);
    INFO(output);
    CHECK(output.find("rng = Random.new(7)") != std::string::npos);
    CHECK(output.find("random") == std::string::npos);
}

TEST_CASE("A branch storing opposite booleans becomes one store of the test", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local meta = { __eq = function(a, b) print("eq", a.id, b.id) return a.id == b.id end }
local handle = { setmetatable({ id = 1 }, meta), setmetatable({ id = 2 }, meta) }
local idle = true
local busy = false
local function tick(v, other)
    if idle then
        if handle[v] ~= other then
            idle = false
        else
            idle = true
        end
    end
    if handle[v] < 3 then
        busy = true
    else
        busy = false
    end
    return idle, busy
end
print(pcall(tick, 1, setmetatable({ id = 1 }, meta)))
print(pcall(tick, 2, setmetatable({ id = 1 }, meta))))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("] == ") != std::string::npos);
        CHECK(output.find("] < 3") != std::string::npos);
        CHECK(output.find("else") == std::string::npos);
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("With OptimizeIR, junk sweeping keeps unread tables and table reads in values", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local UNIT = { name = "kilobyte", factor = 1024 }
local codes = { 10, 20 }
local function label(count)
    local junk = 7
    for i = 1, 3 do
        junk = junk * 3 + i
    end
    return string.format("%d %s", count, UNIT.name), (codes[3] or 3) + #codes
end
print(label(4)))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("factor = 1024") != std::string::npos);
        CHECK(output.find("[3] or 3") != std::string::npos);
        CHECK(output.find("* 3") == std::string::npos);
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("A constant table's own field values decide a test on them", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local function probe(s)
    if s == 1 then print("a") elseif s == 2 then print("b") elseif s == 3 then print("c") end
    local t = { x = 7, y = 53 }
    if t.x == nil then
        print("unset")
    end
    return t.x + t.y
end
print(probe(0), probe(2)))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("Junk tests over fresh tables, loops and stores run out to their constant outcome", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local zero = 0
local hash = 0
local poke = function(t) t.k = 1 end
local run
local state = tonumber("1")
while state ~= 0 do
    if state == 1 then
        run = function(value)
            local t = { 4, 58, zero + 89 }
            local s = 0
            for i = 1, #t do
                if i < 1 then print("dead-range") end
                s += t[i]
            end
            if s ~= 151 then print("dead-sum") end
            local f = {}
            f.k = 92
            f.k = 69
            if f.k ~= 69 then print("dead-field") end
            local b = { [1] = 10 }
            b[2] = 18
            if #b ~= 2 or b[1 - zero] ~= 10 then print("dead-border") end
            local n = 1
            while n < 133 do n *= zero + 2 end
            if n ~= 256 then print("dead-while") end
            local m = 22
            m = m * 3 + (zero + 47)
            if m ~= 113 then print("dead-write") end
            local e = { k = 5 }
            poke(e)
            if e.k ~= 5 then print("live-escape") end
            local c = 3
            local bump = function() c = 4 end
            bump()
            if c ~= 3 then print("live-capture") end
            hash = (hash * 31 + value + s + n + m) % 4294967296
        end
        state = 2
    elseif state == 2 then
        run(5)
        state = 0
    end
end
print(hash))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("dead-") == std::string::npos);
        CHECK(lifting_semantics_test::Contains(output, "live-escape"));
        CHECK(lifting_semantics_test::Contains(output, "live-capture"));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("A loop's entry test reads each local as it stood, not as a later one of its name", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local function spiral(matrix)
    local rows, cols = #matrix, #matrix[1]
    local top, bottom, left, right = 1, rows, 1, cols
    local out = {}
    local turns = 0
    while top <= bottom and left <= right do
        for c = left, right do
            out[#out + 1] = matrix[top][c]
        end
        top += 1
        right -= 1
        turns += 1
    end
    return out, turns
end
local out, turns = spiral({ { 1, 2 }, { 3, 4 } })
print(#out, turns))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(lifting_semantics_test::Contains(output, "while "));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("A UTF-8 string with a control character keeps its visible characters raw", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local samples = { "\u{7f}\u{80}\u{801}\u{10000}", "caf\u{e9}" }
for _, text in samples do
    print(#text, string.byte(text, 1, -1))
end)LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(lifting_semantics_test::Contains(output, "\\127\\u{80}\xE0\xA0\x81\xF0\x90\x80\x80"));
        CHECK(lifting_semantics_test::Contains(output, "caf\xC3\xA9"));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("With OptimizeIR, a diamond storing true or false stores the test itself", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local function both(a, b)
    local r
    if a > 0 then
        if b > 0 then r = true else r = false end
    else
        r = false
    end
    return r
end
local function truthy(v)
    local ok
    if v then ok = true else ok = false end
    return ok
end
local function notBelow(a, b)
    local r
    if a < b then r = false else r = true end
    return r
end
print(both(1, 1), both(1, -1), both(-1, 1), truthy(nil), truthy(0), notBelow(0 / 0, 1), notBelow(2, 1)))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 1}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("if ") == std::string::npos);
        CHECK(lifting_semantics_test::Contains(output, "not not "));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("With OptimizeIR, a diamond whose arms store the same value still runs its test", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local calls = 0
local function check(x)
    calls += 1
    return x > 0
end
local function settle(x)
    local r
    if check(x) then r = 1 else r = 1 end
    return r
end
print(settle(5), settle(-5), calls))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 1}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("if ") == std::string::npos);
        CHECK(lifting_semantics_test::Contains(output, "check("));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("In a flattened program a junk store overwritten before any read goes with OptimizeIR", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local zero = 0
local acc = 0
local state = 1
local junk = 0
while true do
    if state == 1 then
        junk = zero + 4471
        for i = 1, 9 do junk += i end
        junk = 0
        acc += 3
        state = 2
    elseif state == 2 then
        acc *= 7
        state = 3
    elseif state == 3 then
        print(acc, junk)
        break
    end
end)LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto kept = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
        INFO(kept << "\n--\n" << output);
        CHECK(kept.find("4471") != std::string::npos);
        CHECK(output.find("4471") == std::string::npos);
        CheckTraceWith(source, optimization, debug);
        CheckTraceWith(source, optimization, debug, DecompilerFlags::OptimizeIR);
    }
}

TEST_CASE("A zero or axis vector constant renders as its constructor","[Decompiler][CheckPending][Roundtrip]") {
    SourceGenerator generator;
    generator.vectorConstructor = "Vector3.new";
    for (const auto &components : {VectorNode::Float{0, 0, 0, 0}, VectorNode::Float{0, 1, 0, 0}}) {
        VectorNode vector;
        vector.components = components;
        vector.Accept(&generator);
        generator.buffer << ";";
    }
    CHECK(generator.buffer.str() == "Vector3.new(0, 0, 0);Vector3.new(0, 1, 0);");
}

TEST_CASE("A captured local stays one binding across a loop whose branch returns", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local sum = a + 0.5
    for pass = 1, 3 do
        local step = function(x)
            sum = (sum * 3 + x) % 9973
            return x
        end
        sum = (sum * 31 + step(pass - a) + step(a * 2)) % 9973
        if pass + sum == 2 * a then
            if a == sum then
                return 3
            end
            sum = (sum * 3 + step(a)) % 9973
        elseif sum <= b then
            a = (a * 31 + b) % 9973
            b += 100
        end
    end
    return sum
end
print(f(1, 2), f(3, 5), f(8, 7), f(0, 0)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, GENERATE(0, 2));
}

TEST_CASE("A captured local keeps its cell when a nested loop's closure also captures it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b)
    local t = a
    t = (t * 3 + t) % 9973
    local p = #tostring(b)
    local seq = 0
    repeat
        seq += 1
        local frame = t + a
        local function r(x)
            p = (p * 7 + x) % 9973
            return p
        end
        p = (p * 3 + r(seq)) % 9973
        if t == a and seq ~= b then
            return frame
        end
        p = (p * 7 + t) % 9973
        local s = 0
        repeat
            s += 1
            t = (t * 3 + r(10)) % 9973
            frame = bit32.band(b % 256, 170)
            local function g(z)
                p = (p * 7 + z) % 9973
                t = (t * 7 + math.ceil(frame)) % 9973
                return z
            end
        until s >= 5 or t > frame
    until seq >= 2 or frame % 3 == 0
    return t + p
end
print(f(1, 2), f(3, 5), f(8, 7), f(0, 0)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("An and-or value an until test merges stays declared ahead of a continue", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b, q)
    local v = 0
    repeat
        v += 1
        b = (b * 7 + a) % 97
    until v >= 5 or (b <= v and q(1) or bit32.bor(b % 256, 170)) <= -(bit32.bxor(a % 256, 15))
    return v, b
end
local function q(x)
    return x % 3 == 0 and x or -500
end
print(f(1, 2, q), f(3, 5, q), f(8, 7, q)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("An until test merge stays declared when its register held a captured loop index", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"LUA(local function f(a, b, ...)
    local digest = a - b
    local hooks = {}
    local d = 0
    repeat
        d += 1
        local p = 7
        for k = 1, 3 do
            hooks[#hooks + 1] = function() return k end
            b -= digest
        end
        local function route(x)
            return digest * (x - a) + p
        end
        local bump = function(x)
            p += x
            return x
        end
        p = (p * 3 + bump(a)) % 97
    until d >= 4 or ((digest > p and d >= d) and route(p) or select("#", ...)) > #{ ... }
    return d, #hooks
end
print(f(1, 2, 3), f(9, 2), f(-20, 4)))LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("A guard chain longer than the parser's elseif limit stays sequential guards", "[Decompiler][CheckPending][Semantics]") {
    std::string source = "local function f(x)\n";
    for (int k = 0; k < 1200; ++k)
        source += std::format("    if x == {} then return {} end\n", k * 7 + 3, k);
    source += "    return -1\nend\nprint(f(3), f(7 * 600 + 3), f(7 * 1199 + 3), f(5))\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A dispatcher whose continues need jump trampolines keeps its compiler layout", "[Decompiler][CheckPending][Semantics]") {
    constexpr int kStates = 1750;
    std::string source = "local function run(seed)\n    local m = table.create(60, 0)\n    for i = 1, 60 do m[i] = (seed + i * 7) % 65521 end\n"
                         "    local s, steps = 1, 0\n    while s ~= 0 do\n        steps += 1\n";
    for (int k = 1; k <= kStates; ++k) {
        source += std::format("        if s == {} then\n            m[{}] = (m[{}] * {} + m[{}]) % 65521\n", k, k % 60 + 1, k * 7 % 60 + 1, k % 29 + 3, k * 13 % 60 + 1);
        source += k % 3 == 0 ? std::format("            if m[{}] % 2 == 0 then s = {} else s = {} end\n", k * 5 % 60 + 1, k + 1, k + 2)
                             : std::format("            s = {}\n", k + 1);
        source += "            continue\n        end\n";
    }
    source += "        s = 0\n    end\n    local acc = steps\n    for i = 1, 60 do acc = (acc * 31 + m[i]) % 65521 end\n    return acc\nend\nprint(run(1), run(77))\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A dispatcher whose threaded states skip past each other keeps its loop", "[Decompiler][CheckPending][Semantics]") {
    std::string source = "local function run(seed)\n    local s, acc = 1, seed\n    while s ~= 0 do\n";
    for (int k = 1; k <= 10; ++k)
        source += std::format("        if s == {} then\n            acc = (acc * 31 + {}) % 65521\n            if acc % 2 == 0 then s = {} else s = {} end\n"
                              "            continue\n        end\n",
                              k, k, k + 1, k + 2);
    source += "        s = 0\n    end\n    return acc\nend\nprint(run(1), run(77), run(4))\n";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A numeric loop entered past a state machine that always goes one way still counts", "[Decompiler][CheckPending][Obfuscation]") {
    const std::string source = R"(local function f(n)
    local seen = n % 3
    for i = 1, 4 do
        local s, steps = 881, 0
        while s ~= 716 do
            if s ~= 881 then
                if s == 798 then s = s - 82 else s = s + 504 end
            elseif steps > 7 then
                s = s - 83
            else
                s = s - 83
            end
        end
    end
    return seen
end
print(f(5))
)";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
    CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("Values keep their definitions where a threaded dispatcher shares blocks", "[Decompiler][CheckPending][Obfuscation]") {
    const std::string source = R"(local function f(n)
    local acc, mark = n % 7, n % 5
    for i = 1, 4 do
        local s = 784
        local steps = 0
        while s ~= 47 do
            if s == 821 then
                if acc % 2 == 0 then
                    s = s + -774
                else
                    s = s + -774
                end
            else
                if 343 == s then
                    if mark < 8 then
                        s = 425
                    else
                        s = s + 82
                    end
                else
                    if 784 == s then
                        if acc % 3 == 0 then
                            s = 480
                        else
                            s = s + -304
                        end
                    else
                        if s == 425 then
                            if n * i % 3 == 1 then
                                s = 821
                            else
                                s = 153
                            end
                        else
                            if s ~= 480 then
                                if s ~= 153 then
                                    if s == 800 then
                                        steps += 1
                                        if steps < 4 then
                                        else
                                            s = 343
                                        end
                                    else
                                        if steps < 4 then
                                        else
                                            s = s + -307
                                        end
                                    end
                                else
                                    s = 354
                                end
                            else
                                s = s + 320
                            end
                        end
                    end
                end
            end
        end
    end
    return acc, mark
end
for k = 0, 7 do
    print(f(k))
end
)";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
    CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("Sibling blocks of captured locals stay scoped past the register limit", "[Decompiler][CheckPending][Semantics]") {
    std::string source = "local fns = {}\nlocal shared = 0\n";
    for (int k = 0; k < 260; ++k)
        source += std::format("do\n    local counter = {}\n    for i = 1, 2 do\n        fns[#fns + 1] = function()\n"
                              "            counter = (counter + i) % 65521\n            shared = (shared + counter) % 65521\n            return counter\n"
                              "        end\n    end\nend\n",
                              k);
    source += "local total = 0\nfor _, f in fns do total = (total + f()) % 65521 end\nprint(#fns, total, shared)\n";
    const int optimization = GENERATE(1, 2);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, optimization, 1, flags);
}
TEST_CASE("Native attributes and the native module comment survive decompilation", "[Decompiler][CheckPending]") {
    const std::string functions = "@native\nlocal function add(a, b)\n    local s = 0\n    for i = a, b do s += i end\n    return s\nend\n"
                                  "local t = {}\n@native function t.mul(x, y) return x * y end\nfunction t.plain(x) return x + 1 end\n"
                                  "print(add(1, 10), t.mul(3, 4), t.plain(1))\n";
    const std::string module = "--!native\nlocal function g(n)\n    local r = 0\n    for i = 1, n do r += i end\n    return r\nend\nprint(g(10))\n";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;

    const auto lifted = DecompileWith(functions, optimization, 1, flags);
    INFO(lifted);
    CHECK(lifted.find("@native local function add(") != std::string::npos);
    CHECK(std::regex_search(lifted, std::regex(R"(@native function \w+\.mul\()")));
    CHECK(!std::regex_search(lifted, std::regex(R"(@native function \w+\.plain\()")));
    CHECK(DecompileWith(lifted, optimization, 1, flags) == lifted);
    CheckTraceWith(functions, optimization, 1, flags);

    const auto liftedModule = DecompileWith(module, optimization, 1, flags);
    INFO(liftedModule);
    CHECK(liftedModule.starts_with("--!native\n"));
    CHECK(liftedModule.find("@native") == std::string::npos);
    CHECK(DecompileWith(liftedModule, optimization, 1, flags) == liftedModule);
}

TEST_CASE("A guard return stays a guard when the final return reads a value built after it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"(local function wrap(v)
    return { v = v }
end

local function norm(v)
    if v == 0 then
        return wrap(0)
    end
    return wrap(1 / v)
end

local function hit(a, b)
    local d = a * a - b
    local t = a - d
    if d < 0 then
        return nil
    end
    return { t = t, n = norm(t), kind = "s" }
end

print(hit(1, 2), hit(3, 1).n.v, hit(3, 9).t)
)";
    const auto output = DecompileWith(source, 2, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if \w+ < 0 then\s+return nil\s+end)")));
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("A recovered inline call folds into the constructor that stores it", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"(local function vec(x, y, z)
    return { x = x, y = y, z = z }
end

local function sub(a, b)
    return vec(a.x - b.x, a.y - b.y, a.z - b.z)
end

local function len(a)
    return math.sqrt(a.x * a.x + a.y * a.y + a.z * a.z)
end

local function normalize(a)
    local l = len(a)
    if l == 0 then
        return vec(0, 0, 0)
    end
    return vec(a.x / l, a.y / l, a.z / l)
end

local function mk(center)
    local function hit(p, c)
        local q = sub(p, c)
        return { p = q, n = normalize(sub(q, center)), color = c }
    end
    return hit
end

local r = mk(vec(1, 2, 3))(vec(4, 5, 6), vec(0, 0, 1))
print(r.p.x, r.n.x, r.n.y, r.n.z, r.color.z)
)";
    const auto flags = DecompilerFlags::RecoverInline | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return \{ p = \w+, n = normalize\(sub\(\w+, \w+\)\), color = \w+ \})")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Arguments of nested recovered calls stay inline in the constructor", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"(local function vec(x, y, z)
    return { x = x, y = y, z = z }
end
local function add(a, b)
    return vec(a.x + b.x, a.y + b.y, a.z + b.z)
end
local function sub(a, b)
    return vec(a.x - b.x, a.y - b.y, a.z - b.z)
end
local function scale(a, s)
    return vec(a.x * s, a.y * s, a.z * s)
end
local function dot(a, b)
    return a.x * b.x + a.y * b.y + a.z * b.z
end
local function normalize(a)
    local l = math.sqrt(dot(a, a))
    if l == 0 then
        return vec(0, 0, 0)
    end
    return scale(a, 1 / l)
end
local function makeSphere(center, radius, color)
    local r2 = radius * radius
    local function hit(origin, dir, tMin, tMax)
        local oc = sub(origin, center)
        local b = dot(oc, dir)
        local c = dot(oc, oc) - r2
        local disc = b * b - c
        if disc < 0 then
            return nil
        end
        local root = math.sqrt(disc)
        local t = -b - root
        if t < tMin or t > tMax then
            t = -b + root
            if t < tMin or t > tMax then
                return nil
            end
        end
        local p = add(origin, scale(dir, t))
        return { t = t, p = p, n = normalize(sub(p, center)), color = color, kind = "sphere" }
    end
    return hit
end
local hit = makeSphere(vec(0, 0, 5), 1, "red")
local h = hit(vec(0, 0, 0), vec(0, 0, 1), 0, 100)
print(h.t, h.p.z, h.n.z, h.color, h.kind, hit(vec(0, 5, 0), vec(0, 0, 1), 0, 100))
)";
    const auto flags = DecompilerFlags::RecoverInline | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(n = normalize\(sub\(\w+, \w+\)\),)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Inlined guard returns, adjacent bodies and folded copied arguments recover as calls", "[Decompiler][CheckPending][Semantics][Inlining]") {
    const std::string source = R"(local function advance(limiter, now)
    local elapsed = now - limiter.last
    if elapsed <= 0 then
        return limiter
    end
    limiter.last = now
    limiter.tokens += elapsed * limiter.refill
    if limiter.tokens > limiter.cap then
        limiter.tokens = limiter.cap
    end
    return limiter
end

local function take(limiter, now, amount)
    advance(limiter, now)
    if limiter.tokens >= amount then
        limiter.tokens -= amount
        return true
    end
    return false
end

local lim = { cap = 20, tokens = 20, refill = 0.5, last = 0 }
local ok1 = take(lim, 10, 8)
local ok2 = take(lim, 10, 8)
local ok3 = take(lim, 20, 5)
print(ok1, ok2, ok3, lim.tokens, lim.last)
)";
    const auto flags = DecompilerFlags::RecoverInline | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local function take\(\w+, \w+, \w+\)\s+advance\(\w+, \w+\)\n)")));
    CHECK(std::regex_search(output, std::regex(R"(= take\(\w+, 10, 8\)\s+\w+ \w+ = take\(\w+, 10, 8\)\s+\w+ \w+ = take\(\w+, 20, 5\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Unnamed closures stay unnamed and a self-reading one keeps its local in scope", "[Decompiler][CheckPending][Semantics]") {
    const std::string source = R"(local M = {}
local anon = function(x)
    return x + 1
end
M.k = function()
    return 2
end
local fact
fact = function(n)
    if n <= 1 then
        return 1
    end
    return n * fact(n - 1)
end
local function named()
    return 3
end
print(debug.info(anon, "n"), debug.info(M.k, "n"), debug.info(fact, "n"), debug.info(named, "n"))
print(anon(1), M.k(), fact(5), named())
)";
    for (const int opt : {1, 2}) {
        const auto output = DecompileWith(source, opt, 1, static_cast<DecompilerFlags>(0));
        INFO(output);
        CHECK(std::regex_search(output, std::regex(R"(local \w+\s+(\w+) = function\(\w+\)[\s\S]*\1\(\w+ - 1\))")));
        CHECK(std::regex_search(output, std::regex(R"(local function named\()")));
        CHECK_FALSE(std::regex_search(output, std::regex(R"(function \w+\.k\()")));
        CheckTraceWith(source, opt, 1);
    }
}

TEST_CASE("A function written in dead code the compiler removed is dropped with it", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local DEBUG = false
local n = select("#", ...)
if DEBUG then
    local trace = function(d)
        return (7 + 0.5) - d
    end
    print(trace(n))
end
print(n * 2))LUA";
    for (const auto &[optimization, debug] : {std::pair{1, 1}, std::pair{2, 0}}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK_FALSE(lifting_semantics_test::Contains(output, "if false then"));
        CHECK_FALSE(lifting_semantics_test::Contains(output, "7.5"));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("An arm a literal and-term decides is dropped while its test still runs", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local box = setmetatable({}, { __lt = function() print("lt") return true end })
if box < box and false then print("never") end
if box < box and true then print("always") end
print(...))LUA";
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "never"));
    CHECK(std::regex_search(output, std::regex(R"(if \w+ < \w+ and true then)")));
    CheckTraceWith(source, 0, 1);
}

TEST_CASE("A local declared bare and assigned a function later keeps both statements", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local a = select("#", ...) + 3
local b = a * 2
local g
g = function(x)
    return (a - 10) + (10 - x)
end
print(g(b), g(0.5))
)LUA";
    const int debug = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local (\w+)\n+\1 = function\(\w+\))")));
    CheckTraceWith(source, 2, debug);
}

TEST_CASE("An until condition joined by or stays one condition without IR optimization", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local a, b = select("#", ...), 7
local n = 0
repeat
    n += 1
    a += n
until n >= 2 or a > b
print(a, b)
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(until \w+ >= 2 or )")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "break"));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("An and-or condition opening a repeat body keeps its else arm once", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local a, b, c = select("#", ...), 1, 2
repeat
    if a and (b < 3 or not (c >= a)) then
        b += 1
    else
        print("else", a)
        b += 2
    end
    print(b)
until b > 5
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if \w+ and \(\w+ < 3 or )")));
    CHECK(std::regex_search(output, std::regex(R"(\n\s*else\n\s*print\("else", \w+\)\n\s*\w+ \+= 2\n\s*end\n)")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "continue"));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Empty elseif arms with compound conditions stay one flat chain", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local t = { tonumber("2"), tonumber("5") }
local a, b, c = select("#", ...), t[1], t[2]
if a > 1 then
    print(1)
elseif b < 3 and (c > a or a == 0) then
elseif c > b or (a < c and b ~= c) then
    print(2)
elseif a == c then
end
if b < 3 and (c > a or a == 0) then
end
print(a)
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\nelseif \w+ < 3 and \(\w+ > \w+ or \w+ == 0\) then\nelseif )")));
    CHECK(std::regex_search(output, std::regex(R"(elseif \w+ > \w+ or \w+ > \w+ and \w+ ~= \w+ then\n\s*print\(2\)\nelseif \w+ == \w+ then\nend)")));
    CHECK(std::regex_search(output, std::regex(R"(\nif \w+ < 3 and \(\w+ > \w+ or \w+ == 0\) then\nend)")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "if not"));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A test already set aside as an empty elseif ends the guard region walk", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local t = { 3, 4, {} }
local bus, sum, buf = t[1], t[2], t[3]
local function sweep(a, b)
    if (bus - math.min(bus, a)) <= (b - sum) then
        if (math.min(sum, bus) // 16) < sum then
            local function expand(amount)
            end
        end
    elseif ((b + a) or (a - 1.5)) > (7 - (buf[#buf] or 7)) then
    end
end
sweep(1, 2)
sweep(9, 1)
print(bus)
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Empty elseif arms and an empty else keep the source tests", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local t = { tonumber("2"), tonumber("5") }
local a, b = t[1], t[2]
if a > 1 then
    print(a)
elseif b == 1 then
elseif #tostring(b) ~= a then
else
end
if b > 1 then
    print(b)
elseif a ~= 3 then
else
end
print(b)
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\nelseif \w+ == 1 then\nelseif #tostring\(\w+\) ~= \w+ then\nelse\nend)")));
    CHECK(std::regex_search(output, std::regex(R"(\nelseif \w+ ~= 3 then\nelse\nend)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A loop condition followed by an if stays whole when no empty arm was left", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local board = {}
for i = 1, 8 do
    board[i] = {}
    for j = 1, 8 do
        board[i][j] = (i + j) % 3 == 0 and "X" or (i * j) % 4 == 0 and "O" or "."
    end
end
local function flips(r, c, d, me, them)
    local line = {}
    local rr, cc = r + d[1], c + d[2]
    local closed = false
    while rr >= 1 and rr <= 8 and cc >= 1 and cc <= 8 do
        local cell = board[rr][cc]
        if cell == "." then
            break
        elseif cell == them then
            line[#line + 1] = rr * 10 + cc
        elseif cell == me then
            closed = true
            break
        end
        rr, cc = rr + d[1], cc + d[2]
    end
    if closed and #line > 0 then
        return line
    end
    return nil
end
print(flips(1, 1, { 1, 1 }, "X", "O"), flips(4, 4, { 0, 1 }, "O", "X")))LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(while \w+ >= 1 and \w+ <= 8 and \w+ >= 1 and \w+ <= 8 do)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("An inlined call folded down to its result is recovered from its constant", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function f(a)
    local t = { math.floor((pair((100 + 0.5)))), a }
    return t
end
print(f(1)[1], f(2)[2], pair(7))
)LUA";
    const int debug = GENERATE(1, 2);
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, debug, flags);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "math.floor((pair(100.5)))"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "math.floor(100.5)"));
    CheckTraceWith(source, 2, debug, flags);
}

TEST_CASE("Calls inlined into the arms of one test recover, and a recovered call folds like a written one", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function shrink(base, by)
    if base > 20 then
        return base - by
    end
    return base * 2 - by
end
local function hit(kind, base)
    local got
    if kind == "a" then
        got = shrink(base, 4)
    else
        got = shrink(base, 1)
    end
    return got + 1
end
local function fee(a, b)
    if b > 5 then
        return a * 2 + b
    end
    return a + b
end
local function quote(t)
    local got = t.x and t.k + 2 or fee(t.p, t.k)
    if got > t.cap then
        return t.cap
    end
    return got
end
print(hit("a", 30), hit("b", 30), hit("a", 3), hit("b", 3))
print(quote({ x = true, k = 3, p = 1, cap = 100 }), quote({ x = false, k = 9, p = 1, cap = 100 }), quote({ x = false, k = 3, p = 1, cap = 2 }))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((\w+) = shrink\(\w+, 4\)\s+else\s+\1 = shrink\(\w+, 1\))")));
    CHECK(std::regex_search(output, std::regex(R"(= (\w+)\.x and \1\.k \+ 2 or fee\(\1\.p, \1\.k\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A call of a function that steps its parameter in a loop recovers with the argument it entered with", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function digits(n)
    local total = 0
    while n > 0 do
        total += n % 10
        n = n // 10
    end
    return total
end
local function rank(card, wild)
    if card == wild then
        return 15
    end
    return card * 3 - 2
end
local function weigh(lap, bias)
    return lap * 3 - bias
end
local function sums(x)
    return digits(x) + digits(x + 11)
end
local function tied(a, b)
    if rank(a, 3) == rank(b, 3) then
        return "tie"
    end
    return "clear"
end
local function front(a, b)
    if weigh(a, 2) <= weigh(b, 2) then
        return "first"
    end
    return "second"
end
print(sums(19), sums(904), tied(3, 3), tied(3, 4), tied(5, 5), front(1, 2), front(2, 1))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(digits\(\w+\) \+ digits\(\w+ \+ 11\))")));
    CHECK(std::regex_search(output, std::regex(R"(if rank\(\w+, 3\) == rank\(\w+, 3\) then)")));
    CHECK(std::regex_search(output, std::regex(R"(if weigh\(\w+, 2\) <= weigh\(\w+, 2\) then)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A named local function written under a test stays that function's variable", "[Decompiler][CheckPending]") {
    const auto source = R"LUA(local function h(p)
    return p
end
if ... == nil then
    h = tostring(h) .. "x"
end
print(#h > 8)
)LUA";
    const int debug = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, 1, debug, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(then\s+local)")));
    CheckTraceWith(source, 1, debug);
}

TEST_CASE("A call inlined as the returned value and a second body after caller work on its line recover", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function clamp(v, lo, hi)
    if v < lo then
        return lo
    end
    if v > hi then
        return hi
    end
    return v
end
local function fit(t)
    return clamp(t.v, t.lo, t.hi)
end
local count = 0
local function bump(n)
    count += n
    return count
end
local function step(t)
    return bump(t.n) * 10 + bump(1)
end
print(fit({ v = 15, lo = 0, hi = 10 }), fit({ v = -3, lo = 0, hi = 10 }), fit({ v = 4, lo = 0, hi = 10 }))
print(step({ n = 3 }), step({ n = 2 }), count)
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return clamp\(\w+\.v, \w+\.lo, \w+\.hi\))")));
    CHECK(std::regex_search(output, std::regex(R"(return bump\(\w+\.n\) \* 10 \+ bump\(1\))")));
    CHECK(lifting_semantics_test::Contains(output, "step({ n = 3 })"));
    CHECK(lifting_semantics_test::Contains(output, "step({ n = 2 })"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "+= 1"));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Caller work after a one-line inlined body is not taken for a second body", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function f(amount, length)
    amount = (amount * 7 + (pair(0 + length) - amount)) % 9973
    return amount
end
print(f(5, 9), pair(7))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\(\w+ \* 7 \+ \(pair\(0 \+ \w+\) - \w+\)\) % 9973)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("An inlined constant default and a call nested two bodies deep recover", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function get_or(t, key, default)
    local v = t[key]
    if v == nil then
        return default
    end
    return v
end
local function read(cfg)
    return get_or(cfg, "width", 80) + get_or(cfg, "height", 24)
end
local function square(x)
    return x * x
end
local function hypot(x, y)
    return math.sqrt(square(x) + square(y))
end
local function dist(p, q)
    return hypot(p.x - q.x, p.y - q.y)
end
print(read({ width = 120 }), read({}))
print(dist({ x = 0, y = 0 }, { x = 3, y = 4 }))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return get_or\((\w+), "width", 80\) \+ get_or\(\1, "height", 24\))")));
    CHECK(lifting_semantics_test::Contains(output, "print(dist({ x = 0, y = 0 }, { x = 3, y = 4 }))"));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A folded inlined call in an or term lands on its result register", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pick(...)
    return (...)
end
local sum33, tasks34 = 5, { 1, 2 }
local function triple(x)
    return x, x + 1, x + 2
end
local function compactDemand3(a, b)
    if ((100 - a) >= (b % 11) or pick((triple(-3))) % 2 == 1) then
        while a < 0 do
        end
    end
    local resolveSupply42
    resolveSupply42 = function(amount43)
        return select(2, triple((-(b) % 11)))
    end
    for i44 = 4, 1, -1 do
        local ok45, fault46 = pcall(function()
        end)
        b = (b * 7 + (resolveSupply42(a) + bit32.bor((a + b) % 256, 15))) % 9973
        local sweepSupply49 = function(arg50)
        end
        if (5 > (i44 + sum33) and ((b - i44) == select(2, triple(b)) or 13 < i44)) then
            if sum33 >= sum33 then
            end
        end
    end
    for step56 = 1, #tasks34 do
    end
    return sum33, #tostring(b), sum33
end
print(compactDemand3(1, 2))
print(compactDemand3(200, 3))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 2, flags);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "or pick((triple(-3))) % 2 == 1 then"));
    CheckTraceWith(source, 2, 2, flags);
}

TEST_CASE("An inlined call folded to a vector constant is recovered with its argument", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function offset(value)
    return value + vector.create(1.5, -2.25, 3)
end
local sum = offset(vector.create(4, 5, 6))
local scaled = sum * 2
print(sum, scaled, offset(vector.create(1, 1, 1)))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "offset(vector.create(4, 5, 6))"));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A negated comparison used as a value keeps its not", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local t = { 1, 2 }
local x, y = t[1], t[2]
local a = not (x ~= 1)
local b = not (x == y)
print(a, b, not (x == y) and y)
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "not (v2 ~= 1)"));
    CHECK(lifting_semantics_test::Contains(output, "not (v2 == v3)"));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A list whose item needed branches stays a list", "[Decompiler][CheckPending][Tables]") {
    const auto source = R"LUA(local function f() return 7, 8 end
local function g(q, b, x)
    local row = { (x == q and b or q), q }
    local pair = { (x == q and b or q), (f()) }
    return #row + #pair
end
print(g(1, 2, 3), g(2, 2, 2))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "[1] ="));
    CHECK((lifting_semantics_test::Contains(output, "arg0 and arg1 or arg0, (f()) }") || lifting_semantics_test::Contains(output, "arg0 and arg1 or arg0, 7 }")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A local nothing reads keeps its declaration and its register", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local quota = ...
local function tally(n)
    local q = quota
    local s = 0
    for i = 1, n do s += i end
    return s
end
print(tally(4))
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\n    (local|const) v2 = v1\n    local \w+ = 0\n)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("An and-or whose middle term calls stays one expression", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local INF = math.huge
local function foo(x) return x end
local function mk(child, min, max)
    local budget = child.budget or 1
    local multiplier = max == INF and math.max(min, 1) or max
    local other = max == INF and foo(min) or max
    return budget * multiplier + other
end
print(mk({}, 2, INF), mk({ budget = 3 }, 2, 5))
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(= arg2 == \w+ and math\.max\(arg1, 1\) or arg2\n)")));
    CHECK(std::regex_search(output, std::regex(R"(= arg2 == \w+ and foo\(arg1\) or arg2\n)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("An unread flag the bytecode still stores is reassigned, not redeclared", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function is_digit(c) return c >= "0" and c <= "9" end
local function f(text, position, length)
    local upper = string.upper(text)
    if string.match(upper, "^%u+$") then
        local ref = true
        for i = position + 1, length do
            if is_digit(string.sub(text, i, i)) then
                ref = false
                break
            end
        end
        return upper
    end
    return text
end
print(f("ab1", 1, 3), f("AB", 1, 2))
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local (\w+) = true\n[\s\S]*\n +\1 = false\n)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A swap through locals stays one multiple assignment", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function pick(...) return select("#", ...) end
local function f(b, total, prefix, ...)
    for i = 1, 2 do
        local row = { (1.5 // 16), (i - pick(...)), prefix }
        b, total = total, b
    end
    return b, total
end
local function g(x, y, z)
    x, y, z = y, z, x
    return x, y, z
end
print(f(1, 2, 3, 4), g(1, 2, 3))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\n +arg0, arg1 = arg1, arg0\n)")));
    CHECK(lifting_semantics_test::Contains(output, "arg0, arg1, arg2 = arg1, arg2, arg0"));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A copied constant stays the local its update assigns", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function mk(x) return x end
local function e(a, b)
    local x = mk(a)
    local flags = ""
    x = x * 2
    flags ..= tostring(x) .. #tostring(b)
    return flags
end
print(e(1, 2))
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local (\w+) = mk\(\w+\)\n +local (\w+) = ""\n +\1 \*= 2\n +\2 \.\.= )")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A constant false term drops the code it skips but keeps the test before it", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function f(a, b, c)
    local x = -((c > a and false) and b or 10.5)
    return x + a
end
local function k(a, b, c)
    if (c > a and false) and b then return 1 end
    return 2
end
print(f(1, 2, 3), f(3, 2, 1), k(1, 2, 3), k(3, 2, 1))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto flags = DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OptimizeIR;
    const auto output = DecompileWith(source, optimization, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(-\(\w+ < \w+ and false or 10\.5\))")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "return 1"));
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A revived constant term keeps its group and the condition around it", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function f(a, b)
    if a < b or b == 7 then
        local n = 0
        repeat
            n += 1
            if b == -a and (n ~= a and not (-1 <= 31)) then
                return n
            end
        until n >= 4
    end
    local s = 0
    while s < 6 do
        s += 1
    end
    return a
end
print(f(1, 2), f(10, 200), f(10, 7), f(10, 50))
)LUA";
    const int optimization = GENERATE(1, 2);
    const auto flags = DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment;
    const auto output = DecompileWith(source, optimization, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if \w+ < \w+ or \w+ == 7 then)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A value computed before the table it is stored into stays a local", "[Decompiler][CheckPending][Tables]") {
    const auto source = R"LUA(local function f(a)
    local m = math.abs(a)
    local u = math.floor(a)
    return { m = m, u = u }
end
print(f(-2.5).u)
)LUA";
    const int optimization = GENERATE(1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((local|const) (\w+) = math\.floor\(\w+\)\n +return \{ \w+ = \w+, u = \2 \})")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A revived constant term keeps the and-or value it skips", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function f(a, b, c, d)
    local t = { -(((-3 >= c and 10 == 13) and (d == a and b or c) or (10 + 0.5))), b }
    return t[1]
end
print(f(1, 2, 3, 4), f(1, 2, -5, 1))
)LUA";
    const auto flags = DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment;
    const auto output = DecompileWith(source, 1, 0, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(-\(\w+ <= -3 and false and \(\w+ == \w+ and \w+ or \w+\) or 10\.5\))")));
    CheckTraceWith(source, 1, 0);
}

TEST_CASE("Calls declared together stay one local statement", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function g(a) return a * 2 end
local function two(a) return a, a + 1 end
local function f(a, b, t)
    local x, y, z = g(a), g(b), g(a + b)
    local p, q, r = g(a), two(b)
    local s, u = t:find("a"), 3
    return x + y * z + p + q + r + (s or 0) + u
end
print(f(1, 2, "cat"))
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((local|const) \w+, \w+, \w+ = g\(\w+\), g\(\w+\), g\(\w+ \+ \w+\)\n)")));
    CHECK(std::regex_search(output, std::regex(R"((local|const) \w+, \w+, \w+ = g\(\w+\), two\(\w+\)\n)")));
    CHECK(std::regex_search(output, std::regex(R"((local|const) \w+, \w+ = \w+:find\("a"\), 3\n)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A fallback value a closure later reassigns stays one expression", "[Decompiler][CheckPending][Closures]") {
    const auto source = R"LUA(local function f(p)
    local c = p.Character or p.CharacterAdded:Wait()
    local h = c:WaitForChild("Humanoid")
    local function g() return c.Name end
    local function k() c = nil end
    return g, h, k
end
local obj = { Character = false, CharacterAdded = { Wait = function() return { Name = "n", WaitForChild = function() return 1 end } end } }
local g, h, k = f(obj)
print(g(), h)
)LUA";
    const int optimization = GENERATE(1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local \w+ = \w+\.Character or \w+\.CharacterAdded:Wait\(\)\n)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A constant local a closure later reassigns keeps its declaration", "[Decompiler][CheckPending][Closures]") {
    const auto source = R"LUA(local function f(a)
    local v = 0.5
    local x = math.max(v, a) + (7 + v)
    local function bump() v = v * 3 + a end
    bump()
    return x, v
end
print(f(2))
)LUA";
    const int optimization = GENERATE(1, 2);
    const auto output = DecompileWith(source, optimization, 0, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(local (\w+ = 0\.5|(\w+)\n\s*\2 = 0\.5)\n)")));
    CHECK(output.find("7.5") == std::string::npos);
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A list kept below the register its reader writes stays a local", "[Decompiler][CheckPending][Tables]") {
    const auto source = R"LUA(local function g(q, b, x)
    local row = { (x == q and b or q), q }
    return #row
end
print(g(1, 2, 3), g(2, 2, 2))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"((local|const) (\w+) = \{ [^\n]+ \}\n +return #\2\n)")));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A short-circuit join inside one inlined body is not where a second body begins", "[Decompiler][CheckPending][Semantics]") {
    const auto source = R"LUA(local b, total = ...
b = b or 5
total = total or 100
local function trim(delta)
    b = (b * 31 + delta) % 9973
    local sweep = function(d)
        b = (b * 7 + d) % 9973
        return ((total % 3 == 1 and math.max(b, d) or d) - (b + (if d ~= 13 then 0 else delta)))
    end
    b = (b * 7 + sweep(b)) % 9973
    return sweep(total)
end
local fns = { trim }
print(fns[1](total), fns[1](13), b))LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(\w+\(\w+\) - \(\w+ \+ \(\w+ ~= 13)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Adjacent inlined bodies of one callee belong to the encloser beside each", "[Decompiler][CheckPending][Roundtrip]") {
    const auto source = R"LUA(local M = {}
local function mean(values)
    if #values == 0 then
        return 0
    end
    local total = 0
    for index = 1, #values do
        total = total + values[index]
    end
    return total / #values
end
local function variance(values)
    local average = mean(values)
    local sum = 0
    for index = 1, #values do
        local delta = values[index] - average
        sum = sum + delta * delta
    end
    return sum / math.max(#values, 1)
end
local function stddev(values)
    return math.sqrt(variance(values))
end
local function describe(values)
    return string.format("%.3f/%.3f/%.3f", mean(values), variance(values), stddev(values))
end
function M.selftest()
    return describe({ 1200, 1350, 900 }) .. "|" .. describe({})
end
print(M.selftest())
return M)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(format\("%\.3f/%\.3f/%\.3f", mean\((\w+)\), variance\(\1\), stddev\(\1\)\))")));
    CHECK(std::regex_search(output, std::regex(R"(return describe\(\{ 1200, 1350, 900 \}\) \.\. "\|" \.\. describe\(\{\}\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A cast builtin call keeps its one result below O2", "[Decompiler][CheckPending][AdjustToOne]") {
    const auto source = R"LUA(local function f(p)
    local proxy = {}
    return setmetatable(proxy, p) :: any
end
local function g(x)
    return math.floor(x)
end
print(f({}), g(os.clock()))
)LUA";
    CheckRecompilesIdentically(source, 1);
}

TEST_CASE("A single-result builtin in a spreading slot stays bare at O2", "[Decompiler][CheckPending][AdjustToOne]") {
    const auto source = R"LUA(local Acc = {}
function Acc.new(x) return { x } end
local function f(a, b, v)
    local d = Acc.new(math.ceil(a))
    v = math.max(v, math.abs(b))
    return d, v
end
print(f(1.5, -2, 3))
)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(".new(math.ceil(") != std::string::npos);
    CHECK(output.find(", math.abs(") != std::string::npos);
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("A guarded copy of a local or constant folds into or", "[Decompiler][CheckPending][ShortCircuit]") {
    const auto source = R"LUA(local function f(t, pos, s)
    local first = nil
    local slot = t[s]
    while slot do
        if slot == 2 then
            if not first then
                first = pos
            end
        end
        local a = t.x
        if not a then a = 5 end
        print(a)
        t.y = a
        slot = t[slot]
        pos += 1
    end
    return first
end
print(f({2, 3}, 1, 1))
)LUA";
    const auto output = DecompileWith(source, 1, 0, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(= \w+\.x or 5)")));
    CheckTraceWith(source, 1, 0);
    // the lines tell the test was a statement
    const auto lined = DecompileWith(source, 1, 1, static_cast<DecompilerFlags>(0));
    INFO(lined);
    CHECK(std::regex_search(lined, std::regex(R"(if not \w+ then\s+\w+ = 5\s)")));
    CheckTraceWith(source, 1, 1);
}

TEST_CASE("Swaps through table fields stay one assignment", "[Decompiler][CheckPending][Assignments]") {
    const auto source = R"LUA(local function f(t, u, i, j, key)
    t[i], key = key, t[i]
    t[i], t[j] = t[j], t[i]
    u.a, u.b = u.b, u.a
    t[i + 1], key = key, t[i + 1]
    u.list[j], u.n = u.n, u.list[j]
    return key
end
local t = { 1, 2, 3, 4 }
local u = { a = 1, b = 2, n = 9, list = { 5, 6 } }
print(f(t, u, 1, 2, 7), t[1], t[2], t[3], u.a, u.b, u.n, u.list[2])
)LUA";
    CheckRecompilesIdentically(source, 1);
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\w+\[\w+\], \w+\[\w+\] = \w+\[\w+\], \w+\[\w+\]\n)")));
    CHECK(std::regex_search(output, std::regex(R"(\w+\.a, \w+\.b = \w+\.b, \w+\.a\n)")));
    CHECK(output.find("do\n") == std::string::npos);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Stores whose keys read the table stay apart", "[Decompiler][CheckPending][Assignments]") {
    const auto source = R"LUA(local x = 1
local out = {}
do
    local x = x + 1
    out[#out + 1] = x
    do
        local x = x * 10
        out[#out + 1] = x
    end
    out[#out + 1] = x
end
out[#out + 1] = x
print(table.concat(out, ","))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("+ 1], ") == std::string::npos);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A parameter write without line info stays an assignment", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function f(a, b)
    local sum = a * 2
    b, sum = sum, (((b + 0.5) * 10) * (sum + sum))
    b = (b * 3 + (if (b or b) % 3 == 1 then 0 else (a + 2))) % 9973
    a = (a * 7 + -(a)) % 9973
    return a, b, sum
end
print(f(4, 5))
print(f(5, 1))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 0, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\n\s+(\w+) = \(\1 \* 7 \+ -\1\) % 9973\n)")));
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A merged value read once by its expression folds into it", "[Decompiler][CheckPending][Expressions]") {
    const auto source = R"LUA(local function f(x, y, t)
    local s = x + (y > x and t.z or 5)
    local u = t.w + (y > x and x or 5)
    t.m = "unm" .. (type(t) == "table" and t.n or t)
    print(t.q, (y > x and x or 5))
    return s, u
end
local t = { z = 1, w = 2, n = 3 }
print(f(1, 2, t), t.m)
)LUA";
    CheckRecompilesIdentically(source, 1);
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\w+ \+ \(\w+ < \w+ and \w+\.z or 5\))")));
    CHECK(output.find("\"unm\" .. (type(") != std::string::npos);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("An if-expression with a constant arm stays one at O0", "[Decompiler][CheckPending][Expressions]") {
    const auto source = R"LUA(local function g(c, x)
    local a = if c == 1 then 0 else x + 2
    local b = c == 1 and 0 or x + 2
    return a, b
end
print(g(1, 2), g(2, 3))
)LUA";
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment);
    INFO(output);
    CHECK(output.find("if ") != std::string::npos);
    CHECK(output.find(" and 0 or ") != std::string::npos);
    CheckTraceWith(source, 0, 1, DecompilerFlags::VanillaEnvironment);
}

TEST_CASE("A local assigned before stores in an arm keeps its write", "[Decompiler][CheckPending][Assignments]") {
    const auto source = R"LUA(local function g() return 7 end
local function f(w, c)
    local x = 0
    local t = {}
    if c then
        x = g()
        t.y = w
        t.z = x
    end
    return x, t.y, t.z
end
print(f(1, true))
print(f(1, false))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Guards over folded constants and negated tests keep their values", "[Decompiler][CheckPending][Expressions]") {
    const auto source = GENERATE(std::string(R"LUA(local function f(t)
    local v = t.x
    if not v then v = -1 end
    print(v)
end
f({})
f({ x = 2 })
)LUA"),
                                 std::string(R"LUA(local function f(a, b, e)
    local v = true
    if a < b then v = e end
    print(v)
end
f(1, 2, 5)
f(2, 1, 5)
)LUA"));
    CheckTraceWith(source, 1, 1);
}

TEST_CASE("An inlined constant argument does not mark the module below O2", "[Decompiler][CheckPending][Calls]") {
    const auto source = R"LUA(local function k() return 2.5 end
local function f(x)
    print(math.ceil(k()))
    return math.abs(x)
end
print(f(-3))
)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment);
    INFO(output);
    CHECK(output.find("(math.abs(") == std::string::npos);
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("A call bound to several locals keeps every result", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function f(t)
    local success, _ = pcall(function() return t.x end)
    if success then
        print("ok")
    end
    local a, b = string.find(t.s, "x")
    return a
end
print(f({ s = "axb" }))
)LUA";
    CheckRecompilesIdentically(source, 1);
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A loop closure's identity anchor does not shadow a global it reads", "[Decompiler][CheckPending][Closures]") {
    const auto source = R"LUA(_ = "global"
for i = 1, 2 do
    local g = function() return _ end
    print(g())
end
)LUA";
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, 0, debug);
}

TEST_CASE("A receiver renamed to self is renamed in constructor keys too", "[Decompiler][CheckPending][Methods]") {
    const auto source = R"LUA(local M = {}
M.f = function(p)
    local t = { [p] = 1 }
    return p.x, t[p]
end
print(M.f({ x = 5 }))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A method stored under a non-identifier key keeps the index form", "[Decompiler][CheckPending][Methods]") {
    const auto source = R"LUA(local Stack = {}
Stack.__index = Stack
Stack["my-key"] = function(self) return 42 end
Stack["end"] = function(self) return 7 end
local s = setmetatable({}, Stack)
print(s["my-key"](s), s["end"](s))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("Guards and empty then arms keep their jumps", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function guard(a, b)
    if a == b then return end
    print("x")
end
local function empty(c)
    if c then
    else
        print("else arm", c)
    end
    print(2)
end
local function tail(c)
    if c then
    else
        print("tail", c)
    end
end
guard(1, 2) guard(1, 1) empty(false) empty(true) tail(false) tail(true)
)LUA";
    const int debug = GENERATE(0, 1);
    CheckRecompilesIdentically(source, debug);
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Keyed stores the empty constructor's size hint never counted stay stores", "[Decompiler][CheckPending][Tables]") {
    const auto source = R"LUA(local t = {}
t[1.5] = 7
t[true] = 1
t[3] = 2
local u = {}
u[1e300] = 7
print(t[1.5], t[true], t[3], u[1e300])
)LUA";
    CheckRecompilesIdentically(source, 1);
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A generic for keeps a two-value next loop and drops a padded control", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local t = { a = 1, b = 2 }
local n = 0
for k, v in next, t do n += v end
for k, v in next, t, nil do n += v end
local function it(s, c) if c == nil then return 1, s end end
for k, v in it, 5 do print(k, v) end
print(n)
)LUA";
    CheckRecompilesIdentically(source, 1);
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("A break arm with its own jump keeps its else", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local function a(t)
    for i = 1, #t do
        if t[i] then break else print(i) end
    end
end
local function b(t)
    for i = 1, #t do
        if t[i] then break end
        print(i)
    end
end
a({ false, false, true }) b({ false, true })
)LUA";
    const int debug = GENERATE(0, 1);
    CheckRecompilesIdentically(source, debug);
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("An operator chain the registers hold stays one expression", "[Decompiler][CheckPending][Expressions]") {
    const std::string source = "local one = tonumber(\"1\")\nlocal v = 0 + CHAIN\nprint(v)\n";
    const auto program = std::regex_replace(source, std::regex("CHAIN"), "one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one + one");
    CheckRecompilesIdentically(program, 1);
    const auto output = DecompileWith(program, 1, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("chain") == std::string::npos);
}

TEST_CASE("Guards written apart stay apart; a guard written with or keeps its or", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function full(b)
    if b[1] == "" then return false end
    if b[2] == "" then return false end
    return true
end
local function shared(a, b)
    if a == 1 or b == 2 then return false end
    if a then return 1 elseif b then return 1 end
    return true
end
print(full({ 1, 2 }), full({ 1, "" }), shared(1, 0), shared(0, 2), shared(false, 3), shared(5, nil))
)LUA";
    const int debug = GENERATE(0, 1);
    const int optimization = GENERATE(0, 1, 2);
    const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if \w+\[1\] == "" then\s+return false\s+end\s+if \w+\[2\] == "" then)")));
    CHECK(std::regex_search(output, std::regex(R"(if \w+ == 1 or \w+ == 2 then)")));
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A renamed shadowing local does not capture a global its suffix spells", "[Decompiler][CheckPending][Naming]") {
    const auto source = R"LUA(x_2 = "global"
for _, v in { 1, "s", false } do
    local x = { v }
    do
        local x = { v, v }
        local function g() return x_2 end
        print(g(), #x)
    end
    print(#x)
end
)LUA";
    const int optimization = GENERATE(0, 2);
    CheckTraceWith(source, optimization, 2);
}

TEST_CASE("A negated test over any value keeps its preset boolean", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function p(a)
    local v = true
    if not a then v = "E" end
    local w = if not a then false else true
    return v, w
end
for _, a in { 0, 1, "7", "", true, false, {} } do
    print(p(a))
end
print(p(nil))
)LUA";
    CheckTraceWith(source, 0, 0);
}

TEST_CASE("A local a sibling closure writes is read before that closure runs", "[Decompiler][CheckPending][Closures]") {
    const auto source = R"LUA(local o = 0
local function f() o = o + 1 return o end
local function probe(p, q)
    local a = p
    local function h() a = q return 0 end
    local x = a
    print(h(), x)
    local s = p == nil or f()
    print(o, s)
end
for _, v in { 0, "7", false, {} } do
    probe(v, 1)
end
probe(nil, 2)
)LUA";
    const int optimization = GENERATE(0, 1);
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A field function reading an outer self stays a dot function", "[Decompiler][CheckPending][Methods]") {
    const auto source = R"LUA(self = "G"
local T = {}
T.m = function(x) return x.k, self end
T.n = function(x) return self end
local A = { tag = "A" }
function A:outer()
    local M = {}
    M.f = function(y) return y.k, self.tag end
    return M.f({ k = 3 })
end
print(T.m({ k = 1 }))
print(T.n({ k = 2 }))
print(A:outer())
)LUA";
    const int optimization = GENERATE(0, 2);
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A long constant sum over unnamed locals decompiles in linear time", "[Decompiler][CheckPending][Performance]") {
    std::string source = "local function pad()\n";
    for (int k = 0; k < 60; ++k)
        source += std::format("local L{} = {}\n", k, k);
    source += "local s = 0\n";
    for (int k = 0; k < 60; ++k)
        source += std::format("s = s + L{}\n", k);
    source += "print(s)\nend\npad()\n";
    CheckTraceWith(source, 1, 0);
}

TEST_CASE("A long value chain ending in a constant stays within the parser's nesting", "[Decompiler][CheckPending][Expressions]") {
    std::string source = "local function F(p)\nlocal r\n";
    for (int k = 0; k < 320; ++k)
        source += std::format("{} p == {} then r = {}\n", k == 0 ? "if" : "elseif", k, k);
    source += "else r = -1 end\nreturn r\nend\nfor _, v in { 0, 1, 7, 319, 320, \"7\", false } do print(F(v)) end\n";
    const int optimization = GENERATE(1, 2);
    CheckTraceWith(source, optimization, 0);
}

TEST_CASE("A split register chain's local does not capture a global read after it", "[Decompiler][CheckPending][Naming]") {
    std::string source = "chain = \"G\"\nchain1 = \"G1\"\nlocal function f(b)\n";
    for (int k = 0; k < 120; ++k)
        source += std::format("local p{} = {{ {} }}\n", k, k);
    source += "local s = { m = b }\ns.n = s\nlocal r = s";
    for (int k = 0; k < 200; ++k)
        source += ".n";
    source += "\nprint(r == s, r.m, chain, chain1)\nlocal keep = 0\n";
    for (int k = 0; k < 120; ++k)
        source += std::format("keep += p{}[1]\n", k);
    source += "return keep\nend\nprint(f(1), f(\"x\"))\n";
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, 1, debug);
}

TEST_CASE("Calls inlined at debug level 0 are rebuilt from their callee's body", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local Quota = {}
local function makeQuota(initial)
    local remaining = initial
    local function limit() return remaining end
    local function shrink() remaining -= 1 end
    return limit, shrink
end
local function numericQuota(initial)
    local limit, shrink = makeQuota(initial)
    local granted = 0
    for i = 1, limit() do
        granted += 1
        shrink()
    end
    return granted
end
local function whileQuota(initial)
    local limit, shrink = makeQuota(initial)
    local i, granted = 1, 0
    while i <= limit() do
        granted += 1
        shrink()
        i += 1
    end
    return granted
end
print(numericQuota(6) .. "|" .. whileQuota(6), numericQuota(0))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
    const auto output = DecompileWith(source, 2, 0, flags);
    INFO(output);
    size_t shrinks = 0;
    for (size_t at = output.find("-= 1"); at != std::string::npos; at = output.find("-= 1", at + 1))
        ++shrinks;
    CHECK(shrinks == 1);
}

TEST_CASE("A library call shaped like an inlined callee's body stays a library call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function deep(acc, value, depth)
    if type(value) == "table" and depth < 3 then
        for _, item in value do
            acc = deep(acc, item, depth + 1)
        end
        return acc
    end
    return (acc * 31 + #tostring(value)) % 65521
end
local function mix(acc, value)
    return deep(acc, value, 0)
end
local function finish(entries)
    local acc = 7
    local count = #entries
    for index = 1, count do
        acc = mix(acc, entries[index])
    end
    return string.format("%05x:%d", acc, count)
end
print(finish({ 1, "two", { 3, { 4 } } }), finish({}))
)LUA";
    CheckTraceWith(source, 2, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}

TEST_CASE("A copy ahead of an inlined body that the body never reads stays the caller's", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local V = {}
local function mk(n)
    return setmetatable({ n = n }, V)
end
local function triple(a, b)
    local x, y, z = mk(a), mk(b), mk(1)
    y = z
    return x.n, y.n, z.n
end
print(triple(9, 7))
print(triple("p", false))
)LUA";
    CheckTraceWith(source, 2, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}

TEST_CASE("Many unused local functions of one shape decompile at debug level 0 without pairing every two", "[Decompiler][CheckPending][Performance]") {
    std::string source = "local function used(x) return x * 7 + 1 end\n";
    for (int k = 0; k < 2000; ++k)
        source += std::format("local function f{}(x) return x * {} + 1 end\n", k, k);
    source += "print(used(3), used(4))\n";
    CheckTraceWith(source, 2, 0, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}

TEST_CASE("A local passed to an inlined call stays a local where its register lies below the call's result", "[Decompiler][CheckPending][Inline]") {
    const auto body = [](bool named) {
        return std::format(R"LUA(local function at(light, distance)
    local f = light.falloff
    f ^= 2
    return light.intensity / (1 + f * distance * distance)
end
local function integrate(light)
    local total = 0
    for i = 1, light.steps do
        {}
    end
    return total
end
print(integrate({{ falloff = 1.2, intensity = 8, steps = 6 }}))
)LUA", named ? "local d = i * 0.5\n        total += at(light, d)" : "total += at(light, i * 0.5)");
    };
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const bool named = GENERATE(true, false);
    const int debug = GENERATE(0, 1);
    CheckTraceWith(body(named), 2, debug, flags);
    const auto output = DecompileWith(body(named), 2, debug, flags);
    INFO(output);
    CHECK((output.find("i * 0.5)") == std::string::npos) == named);
}

TEST_CASE("An inlined body that creates a closure is rebuilt as the call that shares its prototype", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function safeSpawn(t)
    local ok = pcall(function()
        t[#t + 1] = "z"
    end)
    return ok
end
local t = { "a" }
local ok = safeSpawn(t)
print(ok, #t)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, 2, debug, flags);
    const auto output = DecompileWith(source, 2, debug, flags);
    INFO(output);
    size_t closures = 0;
    for (size_t at = output.find("function()"); at != std::string::npos; at = output.find("function()", at + 1))
        ++closures;
    CHECK(closures == 1);
}

TEST_CASE("A field function its prototype names keeps the function statement form", "[Decompiler][CheckPending][Naming]") {
    const auto source = R"LUA(local cfg = {}
function cfg.load(x) return x + 1 end
local other = {}
other.f = function(x) return x * 2 end
print(cfg.load(1), other.f(2))
)LUA";
    CheckTraceWith(source, 1, 1);
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(".load(") != std::string::npos);
    CHECK(output.find("function ") < output.find(".load("));
    CHECK(output.find(".f = function") != std::string::npos);
}

TEST_CASE("A multiple assignment after an inlined call into its captured locals stays the caller's", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function outer(a, b)
    local t = 5
    local function f(x)
        b = (b * 3 + t) % 97
        local g
        g = function(y) return -y end
        a = (a * 7 + g(t)) % 97
        return t * 13 + x
    end
    b, a = a, f(-b)
    return a, b
end
print(outer(2, 1))
print(outer(9, 4))
)LUA";
    const int debug = GENERATE(0, 1, 2);
    CheckTraceWith(source, 2, debug, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}

TEST_CASE("An inlined call's result written straight into a local its callee captures is the call's result", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function outer(a, b)
    local tally = #tostring(a) + 3
    local threat = 2
    local function route(amount)
        b = (b * 3 + threat) % 9973
        local banner
        banner = function(x)
            return -math.abs(#`{threat}:{31}`)
        end
        a = (a * 7 + banner(tally)) % 9973
        return 13 * ((tally // 2) * 10)
    end
    a = route(-b)
    local later
    later = function(x)
        a = (a * 7 + x) % 9973
        return route(threat) - x
    end
    a = (a * 3 + later(-math.min(a, threat))) % 9973
    return a, b
end
print(outer(2, 1))
print(outer(9, 4))
)LUA";
    const int debug = GENERATE(0, 1, 2);
    CheckTraceWith(source, 2, debug, DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
}

TEST_CASE("Constant arguments of an inlined call stay in the call when the inliner gave them its parameter slots", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function levelUp(hp, shield)
    hp, shield = hp + 1, hp * 2
    return hp, shield
end
local function expBase(scale)
    scale = 2 ^ scale
    return scale
end
local log = {}
local function note(a, b)
    log[#log + 1] = a .. ":" .. b
end
local hp, shield = levelUp(10, 3)
local e = expBase(3)
note(hp, "x")
print(hp, shield, e, log[1])
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, 2, debug, flags);
    const auto output = DecompileWith(source, 2, debug, flags);
    INFO(output);
    CHECK(output.find("(10, 3)") != std::string::npos);
    if (debug > 0)
        CHECK(output.find("(3)") != std::string::npos);
    CHECK(output.find(", \"x\")") != std::string::npos);
}

TEST_CASE("A literal read where no constant could stand is rebuilt as the folded call it came from", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pick(...)
    return select("#", ...)
end
local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function half(x)
    return x / 2
end
local function run(a, b)
    local ok, r = pcall(function()
        local bus, env = (pair(-3))
        b = (b * 7 + (env or 4)) % 9973
        local tail = half(3) + 100
        return (bus ~= bus and 3 or 13) + -(1.5) + bus // 4 + tail
    end)
    return ok, r, a, b, pick(pair(a))
end
print(run(2, 3))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
    const auto output = DecompileWith(source, 2, 0, flags);
    INFO(output);
    CHECK(output.find("9970 ~= 9970") == std::string::npos);
    CHECK(output.find("1.5 + 100") == std::string::npos);
}

TEST_CASE("A literal local the function writes again stays a literal rather than a folded call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function run(a)
    local total = 13
    total += 100
    local k = 64
    k -= k
    local w = 2
    local bump = function()
        w = w * 3 + a
    end
    bump()
    return total, k, w < 7, w + 1
end
print(run(1), (pair(a or 5)))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
    const auto output = DecompileWith(source, 2, 0, flags);
    INFO(output);
    for (const auto *literal : {"(13)", "(64)", "(2)"})
        CHECK(output.find(literal) == std::string::npos);
}

TEST_CASE("Unoptimized code keeps its literal locals because nothing there folds", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function run(a)
    local total = 2
    local k = 64
    return total * 3 + a, k // 4, pair(a)
end
print(run(1))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 0, 0, flags);
    const auto output = DecompileWith(source, 0, 0, flags);
    INFO(output);
    for (const auto *literal : {"(2)", "(64)"})
        CHECK(output.find(literal) == std::string::npos);
}

TEST_CASE("Two bodies of one callee on the same lines split where the lines restart", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local value = 0
local function f(x)
    value = (value * 31 + x) % 9973
    local s = #`{7 - x}:{x}`
    return (x or 255) // 16 + 0.5 + s
end
local function g(c)
    value = (value * 3 + c) % 9973
    return f(f(c)) + value
end
print(g(31), value)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const int debug = GENERATE(1, 2);
    CheckTraceWith(source, 2, debug, flags);
    const auto output = DecompileWith(source, 2, debug, flags);
    INFO(output);
    CHECK(output.find("g(31)") != std::string::npos);
    CHECK(output.find("f(f(") != std::string::npos);
}

TEST_CASE("A callee whose unrolled loop repeats its first line stays one call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local Acc = {}
Acc.__index = Acc
function Acc.new(v)
    return setmetatable({ total = v, n = 0 }, Acc)
end
function Acc:bump(d)
    self.total = (self.total + d) % 9973
    self.n += 1
    return self.total
end
function Acc.peek(o, d)
    return (o.total * 3 + d) % 9973
end
function Acc.mix(d, o)
    return (d * 5 + o.total) % 9973
end

local function pick(...)
    local n = select("#", ...)
    local a, b = ...
    return n + (a or 0) * 2 + (b or 0)
end
local function pair(x)
    return x % 9973, (x * 3 + 1) % 9973
end
local function triple(x)
    return x, x + 1, x + 2
end
local function expandSeq2(a, b) return a + b end
local function scanPayload9(a, b, ...)
    local sum161 = select("#", ...)
    if a ~= 0.5 then
        a = (a * 7 + (sum161 - -1)) % 9973
        local payloadAcc162 = Acc.new(math.max(b, bit32.bxor(b % 256, 85)))
    elseif (b // 3) ~= (bit32.band(a % 256, 3) or (... or 0)) then
        sum161 = (sum161 * 31 + 0.5) % 9973
    end
    b, sum161 = sum161, sum161
    local flattenSlice163 = function(arg164)
        for i165 = 0, 4, 3 do
            local chunk166 = a
            arg164 = (arg164 * 3 + (((chunk166 + i165) + sum161) + ((13 + 255) + i165))) % 9973
        end
        return ((not (31 <= -1) and (1.5 > a) == (a <= 64)) and (a + (arg164 + sum161)) or 100)
    end
    sum161 = (sum161 * 31 + flattenSlice163((64 or (if (b == 2 or a < a) then sum161 else bit32.band(b % 256, 3))))) % 9973
    local ok167, fault168 = pcall(function()
        local prefixRow169 = { 1, (flattenSlice163(sum161) - #`{(b - a)}:{(sum161 + b)}`), ((1 // 2) < (b // 4) and math.min(b, a) or b), ((math.min(3, a) - b) * pick((triple((b - b))))), math.max((b + pick(pair(a))), 0.5), triple((math.floor((255 + sum161)) % 7)) }
        local chunk170, fence171 = (b - (#prefixRow169 - (b * sum161)))
        a = (a * 3 + (fence171 or 4)) % 9973
        if -((chunk170 - 0)) < flattenSlice163((chunk170 * chunk170)) then
            error(#`{(if (a > chunk170 and sum161 ~= chunk170) then math.max(-1, chunk170) else math.floor(sum161))}:{flattenSlice163(a)}`)
        end
        return math.max(b, expandSeq2(a, flattenSlice163(0.5)))
    end)
    b = (b * 31 + (if ok167 then 1 else 2) + (if type(fault168) == "number" then fault168 else 5)) % 9973
    local function mergeSlice172(delta173, ...)
        a = (a * 3 + delta173) % 9973
        local seq174 = bit32.band(a % 256, 170)
        return #`{a}:{(b % 11)}`
    end
    a = (a * 31 + mergeSlice172((if ((sum161 <= b or sum161 < sum161) or a == a) then ((sum161 // 3) % 11) else (b >= 0.5 and #`{a}:{b}` or (sum161 - sum161))))) % 9973
    a -= 2
    local slice175 = 0
    while slice175 < 7 and not ((pair(sum161)) % 4 == 0) do
        slice175 += 1
        local fence176 = #tostring((a >= a and (a + 31) or math.abs(1.5)))
        local frame177 = 0
        repeat
            frame177 += 1
            local chunk178 = slice175
            for pass179 = 8, 1, -1 do
                local fenceAcc180 = Acc.new(((pass179 or 31) % 97))
                local symbol181 = 64
                local flattenSymbol182
                flattenSymbol182 = function(amount183)
                    a = (a * 7 + amount183) % 9973
                    return ((10 + -(100)) - (bit32.bxor(amount183 % 256, 170) - (if 5 < frame177 then chunk178 else fence176)))
                end
                a = (a * 31 + flattenSymbol182((pick(...) or -(pick(frame177, triple(symbol181)))))) % 9973
                local frame184 = (#`{#tostring(sum161)}:{(sum161 or fence176)}` + 255)
            end
        until frame177 >= 5 or chunk178 % 3 == 0
        local auditPrefix185 = function(arg186)
            a = (a * 3 + arg186) % 9973
            return (if (31 - arg186) ~= bit32.bor(fence176 % 256, 170) then ((fence176 // 3) // 3) else fence176)
        end
        a = (a * 31 + auditPrefix185(a)) % 9973
    end
    return sum161
end
print(scanPayload9(2, 2))
print(scanPayload9(9, 4))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    size_t doubled = 0;
    for (size_t open = output.find('('); open != std::string::npos; open = output.find('(', open + 1)) {
        size_t start = open;
        while (start > 0 && (std::isalnum(static_cast<unsigned char>(output[start - 1])) || output[start - 1] == '_'))
            --start;
        const auto name = output.substr(start, open - start);
        doubled += !name.empty() && output.compare(open + 1, name.size() + 1, name + "(") == 0;
    }
    CHECK(doubled == 0);
}

TEST_CASE("Bodies of a branching callee unrolled back to back each become a call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function tick(plot)
    if plot.dead then
        return plot
    end
    plot.ticks += 1
    if plot.ticks % 4 == 0 then
        plot.yield += 0.5
    end
    return plot
end
local function advance(plot, n)
    for _ = 1, n do
        tick(plot)
    end
    return plot
end
local plot = { dead = false, ticks = 0, yield = 1 }
advance(plot, 3)
print(plot.ticks, plot.yield)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    size_t calls = 0;
    for (size_t at = output.find("tick("); at != std::string::npos; at = output.find("tick(", at + 1))
        ++calls;
    CHECK(calls >= 4);
}

TEST_CASE("Without line info a body a constant argument partly folded is still its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local value = 0
local function f(x)
    value = (value * 31 + x) % 9973
    local s = #`{7 - x}:{x}`
    return (x or 255) // 16 + 0.5 + s
end
local r = f(31)
print(r, f(r), value)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
    const auto output = DecompileWith(source, 2, 0, flags);
    INFO(output);
    CHECK(output.find("(31)") != std::string::npos);
    CHECK(output.find("-24") == std::string::npos);
}

TEST_CASE("A statement shaped like an unread closure's body stays the caller's own", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local value = 3
local function run(c)
    local hook
    if c then
        hook = function(x)
            value = (value * 31 + x) % 9973
            return 100
        end
    else
        value = (value * 31 + value) % 9973
    end
    return value
end
print(run(false), run(true), run(false))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
}

TEST_CASE("Number literals print their exponent the way source writes it", "[Decompiler][CheckPending][SourceGen]") {
    const auto source = R"LUA(print(3e6, 1e-5, 2.5e-300, 1.5e300, -4e10)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    CheckTraceWith(source, 1, 1, flags);
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(output.find("3e6") != std::string::npos);
    CHECK(output.find("1e-5") != std::string::npos);
    CHECK(output.find("2.5e-300") != std::string::npos);
    CHECK(output.find("e+") == std::string::npos);
}

TEST_CASE("An inlined call indexing by a constant argument is still its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function build(keys, index, limit)
    if index > limit then
        return nil
    end
    return {
        key = keys[index],
        left = build(keys, index * 2, limit),
        right = build(keys, index * 2 + 1, limit),
    }
end
local function pick(keys, index, limit)
    if index > limit then
        return nil
    end
    return { key = keys[index], n = index * 2 }
end
local keys = { "a", "b", "c" }
local tree = build(keys, 1, #keys)
local leaf = pick(keys, 1, #keys)
print(tree.key, tree.left.key, leaf.n)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("= build(") != std::string::npos);
    CHECK(output.find("= pick(") != std::string::npos);
}

TEST_CASE("A local declared ahead of its function takes the function's name", "[Decompiler][CheckPending][Naming]") {
    const auto source = R"LUA(local odd
local function even(n) if n == 0 then return true end return odd(n - 1) end
function odd(n) if n == 0 then return false end return even(n - 1) end
gx = function(a) return a end
print(even(10), odd(7), gx(1))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    CheckTraceWith(source, 1, 1, flags);
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(output.find("local odd\n") != std::string::npos);
    CHECK(output.find("function odd(") != std::string::npos);
    CHECK(output.find("gx = function(") != std::string::npos);
}

TEST_CASE("A merged local read by field keeps the dot", "[Decompiler][CheckPending][SourceGen]") {
    const auto source = R"LUA(local keys = { "a", "b", "c" }
local tree
if #keys < 1 then tree = nil else tree = { key = keys[1] } end
print(tree.key)
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    for (const int optimization : {0, 1, 2}) {
        CheckTraceWith(source, optimization, 1, flags);
        const auto output = DecompileWith(source, optimization, 1, flags);
        INFO(output);
        CHECK(output.find("[\"key\"]") == std::string::npos);
    }
}

TEST_CASE("An inlined wrapper of a function argument is its call with the function written in place", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function identity(fn)
    return function(...)
        return fn(...)
    end
end
local function build()
    local base = identity(function(...)
        return select("#", ...)
    end)
    return base
end
print(build()(1, 2))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("identity(function(") != std::string::npos);
}

TEST_CASE("A skip guard before a loop's last statement wraps that statement", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local function compact(entries)
    local out = {}
    for k, v in pairs(entries) do
        if v ~= 0 then
            out[k] = v
        end
    end
    return out
end
local function same(a, b)
    for k, v in pairs(a) do
        if b[k] ~= v then
            return false
        end
    end
    return true
end
print(compact({ 1, 0, 3 })[3], same({ 1 }, { 1 }), same({ 1 }, { 2 }))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    for (const int optimization : {0, 1}) {
        CheckTraceWith(source, optimization, 1, flags);
        const auto output = DecompileWith(source, optimization, 1, flags);
        INFO(output);
        CHECK(output.find("continue") == std::string::npos);
        CHECK(output.find("] ~= v") != std::string::npos);
    }
}

TEST_CASE("A metamethod declared with function syntax keeps it", "[Decompiler][CheckPending][Naming]") {
    const auto source = R"LUA(local V = {}
V.__index = V
function V.__add(a, b)
    return setmetatable({ x = a.x + b.x }, V)
end
local u = setmetatable({ x = 1 }, V)
print((u + u).x)
return V
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    CheckTraceWith(source, 1, 1, flags);
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(output.find(".__add(") != std::string::npos);
    CHECK(output.find("__add = function") == std::string::npos);
}

TEST_CASE("Skip guards on lines of their own stay guards; without lines the rest is wrapped", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local function process(items)
    local count = 0
    for index = 1, #items do
        local item = items[index]
        if item == nil then
            continue
        end
        if item.skip then
            continue
        end
        count += 1
    end
    return count
end
print(process({ { skip = true }, {}, {} }))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, 1, debug, flags);
    const auto output = DecompileWith(source, 1, debug, flags);
    INFO(output);
    CHECK(lifting_semantics_test::CountOccurrences(output, "continue") == (debug == 1 ? 2 : 0));
    CHECK(std::regex_search(output, std::regex(debug == 1 ? R"(if \w+ == nil then\s+continue\s+end\s+if \w+\.skip then\s+continue\s+end)"
                                                         : R"(if \w+ ~= nil and not \w+\.skip then)")));
}

TEST_CASE("An inlined iterator factory a for loop reads three values from is its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local M = {}
local function ramp(stop, step)
    local cur = 0
    return function()
        cur = cur + step
        if cur <= stop then
            return cur, cur * 2
        end
    end
end
function M.run()
    local sum = 0
    for v, dbl in ramp(1, 0.25) do
        sum += v + dbl
    end
    return sum
end
print(M.run())
return M
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("in ramp(1, 0.25) do") != std::string::npos);
}

TEST_CASE("Locals opened by an inlined call returning two values hold its results directly", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local Quota = {}
local function makeQuota(initial)
    local remaining = initial
    local function limit()
        return remaining
    end
    local function shrink()
        remaining -= 1
    end
    return limit, shrink
end
function Quota.run(initial)
    local limit, shrink = makeQuota(initial)
    local granted = 0
    for i = 1, limit() do
        granted += 1
        shrink()
    end
    return granted
end
print(Quota.run(6))
return Quota
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
    const auto output = DecompileWith(source, 2, 0, flags);
    INFO(output);
    size_t copies = 0;
    for (size_t at = 0; (at = output.find("const ", at)) != std::string::npos; ++at) {
        const auto end = output.find('\n', at);
        const auto line = output.substr(at, end - at);
        const auto equals = line.find(" = ");
        if (equals != std::string::npos && line.find_first_of("(,{.+-*/", equals) == std::string::npos)
            ++copies;
    }
    CHECK(copies == 0);
}

TEST_CASE("A rebuilt call whose results go unused leaves the caller's registers alone", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local M = {}
local inited = false
local function Init()
    if inited then return end
    inited = true
    print("init")
end
function M.a(x)
    Init()
    return x + 1
end
print(M.a(1), M.a(2))
return M
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("= Init\n") == std::string::npos);
}

TEST_CASE("A nested or-chain ending in a call is one expression", "[Decompiler][CheckPending][ShortCircuit]") {
    const auto source = R"LUA(local function g(x) return x * 2 end
local function f(a, b)
    a = (a * 31 + (math.floor(b) ~= a and (math.min(a, 255) + 2) or (100 == b and a or g(b)))) % 9973
    return a
end
print(f(3, 4), f(4, 4), f(100, 100), f(0, 100))
return f
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    CheckTraceWith(source, 1, 1, flags);
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(output.find(" and math.min(") != std::string::npos);
    CHECK(output.find("if ") == std::string::npos);
}

TEST_CASE("An inlined call whose unread local reuses a dead caller register is still its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local total39, reserve47, pending40 = 100, 5, {}
local function trimStack9(a, b)
    local auditReserve41 = function(input42)
        a = (a * 31 + input42) % 9973
        local pouch43 = #`{(7 - input42)}:{#`{(total39 - input42)}:{#tostring(total39)}`}`
        return (((input42 or 255) // 16) + 0.5)
    end
    if (-1 // 16) == math.min((0 <= 64 and b or 255), auditReserve41(a)) then
    end
    local trackPouch45 = function(arg46)
        return (auditReserve41(auditReserve41(arg46)) + (#`{arg46}:{total39}` + (a * b)))
    end
    local function settleStack48(input49, ...)
        local scanReserve50 = function(amount51)
        end
    end
    reserve47 = (reserve47 * 7 + trackPouch45(31)) % 9973
    for pass53 = 1, #pending40 do
    end
end
print(trimStack9(3, 4), reserve47)
print(trimStack9(50, 7), reserve47)
return trimStack9
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 0, flags);
    const auto output = DecompileWith(source, 2, 0, flags);
    INFO(output);
    CHECK(output.find("(31)") != std::string::npos);
    CHECK(output.find("1.5") == std::string::npos);
}

TEST_CASE("A repeat body's closing chain runs its shared tail once, skipped by continue", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local function play(events)
    local stage, idx, notes = 0, 0, {}
    repeat
        idx += 1
        local ev = events[idx]
        if ev == "start" then
            stage = 1
        elseif ev == "reset" then
            stage = 0
            continue
        elseif ev == "win" then
            stage = 3
            break
        end
        notes[#notes + 1] = tostring(stage)
    until stage == 3 or idx > 20
    return stage, idx, table.concat(notes, " ")
end
print(play({ "start", "reset", "x", "start", "win" }))
return play
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    CheckTraceWith(source, 1, 1, flags);
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    size_t tails = 0;
    for (size_t at = output.find("tostring("); at != std::string::npos; at = output.find("tostring(", at + 1))
        ++tails;
    CHECK(tails == 1);
    CHECK(output.find("continue") != std::string::npos);
    CHECK(std::regex_search(output, std::regex(R"(until [A-Za-z_]\w* == 3 or [A-Za-z_]\w* > 20)")));
}

TEST_CASE("Inlined calls nested as an argument read their arguments in place", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function vec(x, y, z)
    return { x = x, y = y, z = z }
end
local function add(a, b)
    return vec(a.x + b.x, a.y + b.y, a.z + b.z)
end
local function scale(a, s)
    return vec(a.x * s, a.y * s, a.z * s)
end
local function closest(shapes, origin, dir, tMin, tMax)
    local best = nil
    for _, s in ipairs(shapes) do
        if s and origin.x + dir + tMin < tMax then best = s end
    end
    return best
end
local function shade(shapes, lights, hit)
    local result = 0
    for _, light in ipairs(lights) do
        local dist = light.d
        local blocker = closest(shapes, add(hit.p, scale(hit.n, 1e-4)), light.dir, 1e-4, dist)
        if blocker == nil then
            result += dist
        end
    end
    return result
end
print(shade({ 1 }, { { d = 2, dir = 3 } }, { p = vec(1, 2, 3), n = vec(0, 1, 0) }))
print(shade({}, { { d = 2, dir = 3 } }, { p = vec(1, 2, 3), n = vec(0, 1, 0) }))
return shade
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(closest\([A-Za-z_]\w*, add\(([A-Za-z_]\w*)\.p, scale\(\1\.n, 1e-4\)\), v\.dir, 1e-4, d\))")));
}

TEST_CASE("A list ending in an inlined call stays one constructor", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function f()
    return 7, 8
end
local function g(q, b, x)
    local pair = { (x == q and b or q), (f()) }
    return #pair
end
print(g(1, 2, 3), g(2, 2, 2))
)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "arg0 and arg1 or arg0, 7 }"));
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("An inlined one-line function is still its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function scale(a, s) return { x = a.x * s, y = a.y * s } end
local function f(shapes, hit)
    local o = scale(hit.n, 1e-4)
    return o.x + o.y
end
print(f({ 1 }, { n = { x = 1, y = 2 } }))
return f
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("scale(arg1.n, 1e-4)") != std::string::npos);
}

TEST_CASE("An inlined body re-creating a one-line closure is still its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function make(acc)
    local deeper = function()
        return function() return acc + 1 end
    end
    return deeper()()
end
print(make(2))
return make
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("()()") != std::string::npos);
}

TEST_CASE("A list whose last item was an inlined call keeps its neighbours' calls", "[Decompiler][CheckPending][Inline]") {
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    SECTION("two copies of one body around the list's SETLIST") {
        const auto source = R"LUA(local function node(name, kids)
    return { name = name, kids = kids or {} }
end
local function build()
    local root = node("root", {
        node("arm", { node("hand") }),
        node("leg"),
    })
    return root
end
print(#build().kids)
return build
)LUA";
        CheckTraceWith(source, 2, 1, flags);
        const auto output = DecompileWith(source, 2, 1, flags);
        INFO(output);
        CHECK(output.find("node(\"arm\", {") != std::string::npos);
    }
    SECTION("the item's body nested in the list's own inlined body") {
        const auto source = R"LUA(local cases = {}
cases.n = function(v) return tostring(v) end
local function encode(kind, value)
    local encoded = cases[kind](value)
    return encoded
end
local function params(name, list)
    return "(" ..
        table.concat({name, encode("n", list)}, ",") ..
        ")"
end
print(params("x", 3))
return params
)LUA";
        CheckTraceWith(source, 2, 1, flags);
        const auto output = DecompileWith(source, 2, 1, flags);
        INFO(output);
        CHECK(output.find("print(params(\"x\", 3))") != std::string::npos);
    }
}

TEST_CASE("Recovered calls side by side in one return stay in it", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function f(rounds)
    local early = function() return rounds end
    local shared = 1
    local readShared = function() return shared end
    local bumpShared = function(v) shared += v; return shared end
    bumpShared(rounds)
    return early(), readShared(), 5
end
print(f(3))
return f
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("(), 5") != std::string::npos);
    CHECK(output.find("const ") == std::string::npos);
}

TEST_CASE("A recovered call writing an upvalue stays ahead of a later read of it", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function make(a, b)
    local bump = function(delta)
        a = (a * 31 + delta) % 9973
        return 0
    end
    a = (a * 7 + bump(b)) % 9973
    return function(x)
        return (bump(x == 0 and 13 or b) + (a - x))
    end
end
print(make(3, 4)(0), make(3, 4)(1))
return make
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"([A-Za-z_]\w*\([A-Za-z_]\w* == 0 and 13 or [A-Za-z_]\w*\) \+ \([A-Za-z_]\w* - [A-Za-z_]\w*\))")));
}

static constexpr const char *kTracedGlobals = R"LUA(
local function traced(name, value)
    return setmetatable({}, {
        __index = function(_, key) print("index", name, key) return value end,
        __unm = function() print("unm", name) return value end,
        __concat = function() print("concat", name) return setmetatable({}, { __index = function(_, key) print("index", key) return value end }) end,
    })
end
a, b, x, n = traced("a", 1), traced("b", 2), traced("x", 3), traced("n", false)
g = function(...) print("call", ...) end
)LUA";

TEST_CASE("A local read in a later argument stays after an earlier argument's metamethod", "[Decompiler][CheckPending][EffectOrder]") {
    const auto source = std::string(kTracedGlobals) + R"LUA(
local f = g
local v = (x .. 1).z
f(-b, v)
)LUA";
    for (int optimization : {1, 2}) {
        CheckTraceWith(source, optimization, 2);
        CheckTraceWith(source, optimization, 0);
    }
}

TEST_CASE("A mirrored comparison value keeps its operands' source order", "[Decompiler][CheckPending][EffectOrder]") {
    const auto source = std::string(kTracedGlobals) + R"LUA(
local h = { [true] = "yes", [false] = "no" }
print(h[a[1] >= b.c], a.k > b.k)
)LUA";
    for (int optimization : {1, 2}) {
        CheckTraceWith(source, optimization, 2);
        CheckTraceWith(source, optimization, 0);
    }
    const auto output = DecompileWith(source, 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("a[1] >= b.c") != std::string::npos);
    CHECK(output.find("a.k > b.k") != std::string::npos);
}

TEST_CASE("A closure the compiler folded away leaves nothing ahead of a trailing value-if return", "[Decompiler][CheckPending][Orphan]") {
    const auto source = R"LUA(pairs2 = (if nil then function() return 1 end else 5)
return (if pairs2 then function() return 2 end else 7)
)LUA";
    for (int optimization : {1, 2}) {
        const auto output = DecompileWith(source, optimization, 2, DecompilerFlags::OmitFissionComments);
        INFO(output);
        const Luau::CompileOptions options{optimization, 2};
        const auto recompiled = Luau::compile(output, options);
        REQUIRE_FALSE(recompiled.empty());
        CHECK(recompiled.front() != '\0');
        CHECK_FALSE(lifting_semantics_test::Contains(output, "if false then"));
    }
}

TEST_CASE("A call stays out of the arm of a value-if that reads it", "[Decompiler][CheckPending][EffectOrder]") {
    const auto source = std::string(kTracedGlobals) + R"LUA(
local f = g
local v = f("ran")
local w = if n[1] then v else 5
print(w)
)LUA";
    for (int optimization : {1, 2}) {
        CheckTraceWith(source, optimization, 2);
        CheckTraceWith(source, optimization, 0);
    }
}

TEST_CASE("Three repeats opening on one block each keep their own until", "[Decompiler][CheckPending][Loop]") {
    const auto source = R"LUA(local n = 0
local function step(tag)
    n += 1
    print(tag, n)
    return n
end
repeat
    repeat
        repeat
            step("f")
        until step("a") % 3 == 0
        if step("b") % 7 == 0 then
            if step("c") % 2 == 0 then
                continue
            end
        else
            step("h")
        end
        if step("e") % 11 == 0 then
            break
        end
    until step("k") % 3 == 0 or n % 5 == 0
    step("g")
until step("d") > 60
)LUA";
    for (int optimization : {0, 1, 2}) {
        CheckTraceWith(source, optimization, 2);
        CheckTraceWith(source, optimization, 0);
    }
    const auto output = DecompileWith(source, 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::CountOccurrences(output, "repeat") == 3);
}

TEST_CASE("A closure updated in place keeps its name into the loop that reassigns it", "[Decompiler][CheckPending][Naming]") {
    const auto source = R"LUA(print((if ipairs then t else nil))
local function f1(p2)
end
f1 *= v0.field
tonumber = #function(p2, p3)
end
obj = function(p2, p3, p4, ...)
    for i5 = nil, 795 do
    end
end
while (if v0(false) then obj[nil] else v0.field) do
    f1 = { 183.5, k = true, data = math }
end
return next(f1)
)LUA";
    lifting_semantics_test::EnableLuauFFlagsOnce();
    for (int optimization : {1, 2}) {
        const Luau::CompileOptions options{optimization, 2};
        const auto output = DecompileWith(source, optimization, 2, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("f1_0") == std::string::npos);
        std::vector<std::string> preludes;
        for (size_t i = 0; i < fuzz::kSemPreludeCount; ++i)
            preludes.push_back(Luau::compile(fuzz::kSemPreludes[i], options));
        const auto verdict = fuzz::CompareSemantics(Luau::compile(source, options), Luau::compile(output, options), preludes);
        INFO("original:\n" << verdict.original.trace << "decompiled:\n" << verdict.decompiled.trace);
        CHECK(verdict.kind != fuzz::SemVerdict::Kind::Diverge);
    }
}

TEST_CASE("An inlined call whose argument only fed folded work is still its call", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function vec(x, y, z)
    return { x = x, y = y, z = z }
end
local function makeSphere(center, radius, color)
    local r2 = radius * radius
    local function hit(origin)
        if origin.x - center.x < r2 then
            return nil
        end
        return { t = origin, color = color, kind = "sphere" }
    end
    return { hit = hit, name = "sphere" }
end
local shapes = {
    makeSphere(vec(0, 0, -3), 1, vec(0.9, 0.2, 0.2)),
    makeSphere(vec(-1.8, -0.2, -4.5), 0.8, vec(0.2, 0.8, 0.3)),
}
for _, shape in shapes do
    local hit = shape.hit(vec(3, 0, 0))
    print(shape.name, hit and hit.color.x)
end
return shapes
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("makeSphere(vec(-1.8, -0.2, -4.5), 0.8, vec(0.2, 0.8, 0.3)),") != std::string::npos);
    CHECK(lifting_semantics_test::CountOccurrences(output, "local function hit") == 1);
}

TEST_CASE("A list whose items needed control flow is still one constructor", "[Decompiler][CheckPending][Table]") {
    const auto source = R"LUA(function g(x)
    print("g", x)
    return x * 2
end
local function f(a, b, d)
    local list = { a, b, math.max(math.ceil(g(b)), 3), bit32.band(((b + d) or (d // 2)) % 256, 85), #`{d}:{a}` }
    return list
end
print(table.concat(f(1, 2, 3), ","))
return f
)LUA";
    for (int optimization : {1, 2}) {
        CheckTraceWith(source, optimization, 1);
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("g(arg1))") != std::string::npos);
        CHECK(output.find("[1] =") == std::string::npos);
    }
}

TEST_CASE("An or whose second term compares two joined values keeps one body", "[Decompiler][CheckPending][Condition]") {
    const auto source = R"LUA(local function f(a, b, c, d)
    if a <= 1 or (d > 13 and c) == (b >= 255 and (b > c or d == a)) then
        print("body", a)
    else
        print("else")
    end
    print("after")
end
for _, args in { {1, 2, 3, 4}, {5, 300, 3, 20}, {5, 300, 400, 20}, {5, 2, false, 20}, {5, 2, 3, 4}, {5, 300, 400, 5} } do
    f(table.unpack(args))
end
return f
)LUA";
    for (int optimization : {0, 1, 2}) {
        CheckTraceWith(source, optimization, 1);
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        size_t bodies = 0;
        for (size_t at = output.find("\"body\""); at != std::string::npos; at = output.find("\"body\"", at + 1))
            ++bodies;
        CHECK(bodies == 1);
        CHECK(output.find(" and arg2) == (") != std::string::npos);
    }
}

TEST_CASE("A condition whose alternatives share a later test keeps it once", "[Decompiler][CheckPending][Condition]") {
    const auto source = R"LUA(local function f(d1, d2, d3, d4)
    if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)) then
        print("cross")
    end
    print("done")
end
for _, args in { {1, -1, 1, -1}, {-1, 1, -1, 1}, {1, 1, 1, -1}, {1, -1, 0, 0}, {0, 0, 1, -1}, {-1, 1, 1, 1} } do
    f(table.unpack(args))
end
return f
)LUA";
    for (int optimization : {0, 1, 2}) {
        CheckTraceWith(source, optimization, 1);
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("if (arg0 > 0 and arg1 < 0 or arg0 < 0 and arg1 > 0) and (arg2 > 0 and arg3 < 0 or arg2 < 0 and arg3 > 0) then") !=
              std::string::npos);
    }
}

TEST_CASE("An or nested in an and keeps each comparison's sense", "[Decompiler][CheckPending][Condition]") {
    const auto source = R"LUA(local UNARY_OP = { ["-"] = true, ["not"] = true }
local function unary(token)
    if token and (token.kind == "op" or token.kind == "keyword") and UNARY_OP[token.text] then
        return "unary " .. token.text
    end
    return "primary"
end
for _, token in { { kind = "op", text = "-" }, { kind = "keyword", text = "not" }, { kind = "ident", text = "-" }, { kind = "op", text = "+" } } do
    print(unary(token))
end
print(unary(nil))
return unary
)LUA";
    for (int optimization : {0, 1, 2}) {
        CheckTraceWith(source, optimization, 1);
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("kind ~=") == std::string::npos);
    }
}

TEST_CASE("Code after a recovered inline call reads its own source lines", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function ramp(stop, step)
    local cur = 0
    return function()
        cur = cur + step
        if cur <= stop then
            return cur, cur * 2
        end
    end
end
local function run()
    local sum = 0
    for v, dbl in ramp(1, 0.25) do
        sum += v + dbl
    end
    local acc = {}
    for i = 10, 1, -3 do
        i = i * 10
        acc[#acc + 1] = i
    end
    return sum, table.concat(acc, "/")
end
print(run())
return run
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("ramp(1, 0.25)") != std::string::npos);
    CHECK(output.find("*= 10") != std::string::npos);
}

TEST_CASE("Loops O2 unrolled are rolled back up", "[Decompiler][CheckPending][Reroll]") {
    const auto source = R"LUA(local function f(t, s)
    for i = 1, 4 do
        t[i] = i * 2
    end
    for i = 1, 3 do
        local v = s[i] + i
        print(v, i)
    end
    for i = 10, 1, -3 do
        print("x", i)
    end
    for i = 1, 3 do
        if t[i] > 2 then
            t[i] = 0
        end
    end
    for i = 1, 2 do
        for j = 1, 3 do
            print(i, j, i * 10 + j)
        end
    end
    return t
end
print(table.concat(f({}, { 5, 6, 7 }), ","))
return f
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(output.find("for i = 1, 4 do") != std::string::npos);
    CHECK(output.find("i * 2") != std::string::npos);
    CHECK(output.find("for i = 10, 1, -3 do") != std::string::npos);
    CHECK(std::regex_search(output, std::regex(R"([A-Za-z_]\w*\[i\] \+ i)")));
    CHECK(output.find("[1] = 2") == std::string::npos);
    size_t loops = 0;
    for (size_t at = output.find("for "); at != std::string::npos; at = output.find("for ", at + 1))
        ++loops;
    CHECK(loops == 6);
}

TEST_CASE("An unrolled fill of a fresh table rolls back up instead of becoming a constructor", "[Decompiler][CheckPending][Reroll]") {
    const auto source = R"LUA(local function squares()
    local t = {}
    for i = 1, 8 do
        t[i] = i * i
    end
    return t
end
local function odds()
    local t = {}
    for i = 1, 3 do
        t[i] = 2 * i + 1
    end
    return t
end
local function cubes()
    local t = {}
    for i = 1, 5 do
        t[i] = i * i * i
    end
    return t
end
local function literal()
    local t = {
        [1] = 1, [2] = 4, [3] = 9, [4] = 16,
    }
    return t
end
local function square(x)
    return x * x
end
local function mapped(a)
    local out = {}
    for i = 1, 3 do
        out[i] = square(a[i])
    end
    return out
end
print(table.concat(squares(), ","), table.concat(odds(), ","), table.concat(cubes(), ","), table.concat(literal(), ","))
print(table.concat(mapped({ 4, 5, 6 }), ","))
return squares
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 8 do\s+\w+\[i\] = i \* i\s+end)")));
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 3 do\s+\w+\[i\] = i \* 2 \+ 1\s+end)")));
    // no polynomial of degree two fits the cubes, and no tail of their copies is a loop of its own
    CHECK(output.find("[5] = 125") != std::string::npos);
    CHECK(std::regex_search(output, std::regex(R"(\[1\] = 1, \[2\] = 4, \[3\] = 9, \[4\] = 16)")));
    // a recovered call's stream outgrows the original code; its stores keep their lines
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 3 do\s+\w+\[i\] = square\(\w+\[i\]\)\s+end)")));
    size_t loops = 0;
    for (size_t at = output.find("for "); at != std::string::npos; at = output.find("for ", at + 1))
        ++loops;
    CHECK(loops == 3);
}

TEST_CASE("An unrolled loop that breaks rolls back up from its chain of guards", "[Decompiler][CheckPending][Reroll]") {
    const auto source = R"LUA(local function prefix_sum(a)
    local s = 0
    for i = 1, 4 do
        if a[i] == nil then
            break
        end
        s += a[i]
    end
    return s
end
local function nested(a)
    if a[1] ~= nil then
        print(a[1])
        if a[2] ~= nil then
            print(a[2])
        end
    end
end
print(prefix_sum({ 1, 2, 3, 4 }), prefix_sum({ 5, 6 }), prefix_sum({}))
nested({ 1 })
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 4 do\s+if (\w+)\[i\] == nil then\s+break\s+end\s+\w+ \+= \1\[i\]\s+end)")));
    // hand-written guards sit on lines of their own
    size_t loops = 0;
    for (size_t at = output.find("for "); at != std::string::npos; at = output.find("for ", at + 1))
        ++loops;
    CHECK(loops == 1);
}

TEST_CASE("An unrolled loop alternating two arms on parity rolls back up", "[Decompiler][CheckPending][Reroll]") {
    const auto source = R"LUA(local function alternate(a)
    local s = 0
    for i = 1, 5 do
        if i % 2 == 0 then
            s += a[i]
        else
            s -= a[i]
        end
    end
    return s
end
local function odd(a)
    local s = 0
    for i = 0, 5 do
        if i % 2 == 1 then
            s += a[i + 1] * 3
        else
            s -= a[i + 1]
        end
    end
    return s
end
print(alternate({ 3, -2, 7, 5, 1 }), odd({ 3, -2, 7, 5, 1, 4 }))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 5 do\s+if i % 2 == 0 then\s+\w+ \+= (\w+)\[i\]\s+else\s+\w+ -= \1\[i\]\s+end\s+end)")));
    // the folded index `i + 1` is all the copies show of the loop variable
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 6 do\s+if i % 2 == 0 then\s+\w+ \+= \w+\[i\] \* 3)")));
}

TEST_CASE("An unrolled accumulator stays one update per copy and rolls back up", "[Decompiler][CheckPending][Reroll]") {
    const auto source = R"LUA(local function weighted(a)
    local s = 0
    for i = 1, 4 do
        s += a[i] * i
    end
    return s
end
local function total(m)
    local s = 0
    for i = 1, 2 do
        for j = 1, 3 do
            s += m[i][j]
        end
    end
    return s
end
print(weighted({ 3, -2, 7, 5 }), total({ { 1, 2, 3 }, { 4, 5, 6 } }))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 4 do\s+\w+ \+= \w+\[i\] \* i\s+end)")));
    CHECK(std::regex_search(output, std::regex(R"(for i = 1, 2 do\s+for j = 1, 3 do\s+\w+ \+= \w+\[i\]\[j\]\s+end\s+end)")));
}

TEST_CASE("A rolled loop keeps copies whose locals outlive them apart", "[Decompiler][CheckPending][Reroll]") {
    const auto source = R"LUA(local function f(t)
    t[1] = 10
    t[2] = 20
    t[3] = 30
    local last = t[3]
    print(last)
    for i = 1, 3 do
        if t[i] == 20 then
            break
        end
        print("seen", i)
    end
    return t
end
print(table.concat(f({}), ","))
return f
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments |
                       DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    for (int optimization : {1, 2})
        CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("Arms a never-written false local or a literal comparison decides are pruned", "[Decompiler][CheckPending][DeadArm]") {
    const auto source = R"LUA(local CRIT_ENABLED = false
local function hit(power, armor)
    local dmg = power - armor
    if CRIT_ENABLED then
        print("dead-0", dmg)
        dmg = dmg * 2
    end
    return dmg
end
local function total(list, armor)
    local sum = 0
    for _, p in ipairs(list) do
        sum = sum + hit(p, armor)
        if 1 > 2 then
            print("dead-1", p)
        end
    end
    return sum
end
print("live", total({ 12, 13, 9 }, 3))
)LUA";
    for (int optimization : {0, 1}) {
        CheckTraceWith(source, optimization, 1);
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("dead-") == std::string::npos);
    }
}

TEST_CASE("A loop the constants rule out keeps the junk local it tests", "[Decompiler][CheckPending][DeadArm]") {
    const auto source = R"LUA(local w = select("#", ...)
local f = function(...)
    local a = true a = a
    if a then
        local b = false b = b
        if b then
            print("x")
            local c = 0.1 c = c
            if c + 0.2 == 0.3 then print("y") end
        end
    else
        print("z")
    end
    local t = {} t[1] = 61 t[2] = 47
    if #t ~= 2 or t[1] ~= 61 then
        local n = 0
        local go = true go = go
        if go then
            n = n
            for i = 1, n do
                local k = true k = k
                if k then print("dead") end
            end
        end
        print("dead2")
    end
    return 449 - w
end
print(f())
)LUA";
    CheckTraceWith(source, 2, 1);
}

TEST_CASE("A test that always passes and has no else keeps its condition", "[Decompiler][CheckPending][DeadArm]") {
    const auto source = R"LUA(local inf = 1 / 0
if inf > 1e308 and -inf < -1e300 then
    print("huge", inf)
end
print(select("#", ...))
)LUA";
    CheckTraceWith(source, 0, 1);
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if \w+ > 1e308 and -\w+ < -1e300 then)")));
}

TEST_CASE("A swap after a skipped continue writes the captured locals", "[Decompiler][CheckPending][Upvalue]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const auto source = R"LUA(local function f(rows)
    local out = {}
    for i = 1, #rows do
        local key, value = i, rows[i]
        out[i] = function()
            return key, value
        end
        if not value then
            continue
        end
        value, key = key, value
    end
    return out
end
local o = f({ 5, false, 7 })
print(o[1]())
print(o[2]())
print(o[3]())
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        CheckTraceWith(source, opt, 0);
}

TEST_CASE("A call into a captured local past a break keeps the cell", "[Decompiler][CheckPending][Upvalue]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const auto source = R"LUA(local function fetch(p, c) return p - 2, c + p end
local function run(limit)
    local readers = {}
    local pc, channel = 0, 0
    repeat
        pc += 1
        local cell = channel
        channel, cell = fetch(pc, cell)
        readers[#readers + 1] = function(step) cell += step return pc, cell end
        if channel == 0 then break end
        channel, cell = fetch(-pc, cell)
    until pc >= limit or cell == -1
    return readers, channel
end
for _, limit in { 1, 2, 5 } do
    local readers, channel = run(limit)
    print(channel, #readers)
    for _, reader in readers do
        print(reader(1))
        print(reader(2))
    end
end
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        CheckTraceWith(source, opt, 0);
}

TEST_CASE("A swap the arms share keeps its temporary when hoisted past the chain", "[Decompiler][CheckPending][Loop]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const auto source = R"LUA(local function f(data)
    local total, carry = 0, 1
    local cursor = 0
    repeat
        cursor += 1
        local token = data[cursor]
        if token < 0 then
            total += 5
        elseif token > 50 then
            continue
        else
            total += 2
        end
        carry += token
        token, carry = carry, token
    until cursor >= #data or token == -1
    return total, carry
end
print(f({ 2, -3, 8, 60, 4 }))
print(f({ 1, -2, 70, -1 }))
)LUA";
    for (int opt = 0; opt <= 2; ++opt) {
        CheckTraceWith(source, opt, 0);
        CheckTraceWith(source, opt, 1);
    }
}

TEST_CASE("Tests over global class instances decide through stores, calls and table arguments", "[Decompiler][CheckPending][Class]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::vector<std::pair<Luau::FValue<bool> *, bool>> saved;
    for (auto *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (std::strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 || std::strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0) {
            saved.emplace_back(flag, flag->value);
            flag->value = true;
        }
    REQUIRE(saved.size() == 2);
    const auto decided = R"LUA(local v0 = 0
class Box
    public x
    function __init(self, x)
        self.x = x
    end
end
class K
    public x
end
local b = Box({ x = 77 })
b.x = 84 - v0
if b.x ~= 84 then
    print("dead-1")
end
local k = K({ x = 1 })
k.x = 3
print(k.x)
if k.x ~= 3 then
    print("dead-2")
end
print(b.x)
)LUA";
    for (int opt = 0; opt <= 2; ++opt) {
        const auto output = DecompileWith(decided, opt, 1, DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("dead-") == std::string::npos);
        CheckTraceWith(decided, opt, 1);
    }
    const auto rebound = R"LUA(class K
    public x
end
K = K
local k = K({ x = 1 })
k.x = 3
if k.x ~= 3 then print("kept") end
print(k.x)
)LUA";
    const auto output = DecompileWith(rebound, 2, 1, static_cast<DecompilerFlags>(0));
    INFO(output);
    CHECK(output.find("kept") != std::string::npos);
    CheckTraceWith(rebound, 2, 1);
    for (auto [flag, value] : saved)
        flag->value = value;
}

TEST_CASE("A method returning a self method call decides through the override", "[Decompiler][CheckPending][Class]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::vector<std::pair<Luau::FValue<bool> *, bool>> saved;
    for (auto *flag = Luau::FValue<bool>::list; flag; flag = flag->next)
        if (std::strcmp(flag->name, "DebugLuauUserDefinedClasses") == 0 || std::strcmp(flag->name, "DebugLuauUserDefinedClassesRuntime") == 0) {
            saved.emplace_back(flag, flag->value);
            flag->value = true;
        }
    REQUIRE(saved.size() == 2);
    const auto source = R"LUA(local open class A
    function f(self) return 52 end
    function h(self) return self:f() end
end
local class B extends A
    function f(self) return 61 end
end
if B({}):h() ~= 61 then print("dead-1") end
print(B({}):h())
)LUA";
    for (int opt = 1; opt <= 2; ++opt) {
        const auto output = DecompileWith(source, opt, 1, DecompilerFlags::OptimizeIR);
        INFO(output);
        CHECK(output.find("dead-") == std::string::npos);
        CheckTraceWith(source, opt, 1);
    }
    for (auto [flag, value] : saved)
        flag->value = value;
}

TEST_CASE("Check pending: a repeat exit that skips its pruned close block ends the captured cell", "[CheckPending][Closures]") {
    // the `until` exit jumps onto a CLOSEUPVALS block CFA prunes; without it the register's later multret call
    // was taken for a write to the captured local and truncated to one value
    const auto source = R"LUA(local function triple(x) return x, x + 1, x + 2 end
local function f(a)
    local pending = {}
    for pass = 0, 3, 3 do
        local reserve = 0
        repeat
            reserve += 1
            local ledger = reserve + pass
            pending[#pending + 1] = function(d) ledger = ledger * 31 + d return ledger end
        until reserve >= 2 or ledger % 3 == 0
    end
    return #pending, -(select(2, triple(a)))
end
print(f(3))
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 1; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: a reassigned generic-for variable shadowing an outer local stays one name", "[CheckPending][Names]") {
    // the loop's defs and header phis took the plain debug name while body writes took the shadow-suffixed one,
    // so the write landed on a separate variable and the read saw nil
    const auto source = R"LUA(local function w(t, k)
    for k, v in pairs(t) do
        if v == 2 then k = "changed" end
        print(k, v)
    end
    return k
end
local function s(t)
    for s in t:gmatch("%a+") do
        if #s > 2 then s = s:upper() end
        print(s)
    end
    return s
end
print(w({a = 1}, "K"))
print(w({b = 2}, "K"))
print(s("ab cde f"))
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 1; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: a return jumped to from an arm is not elided when the else arm is the join", "[CheckPending][Return]") {
    // the shared trailing return was dropped, so the then-arm's jump to it fell into the else arm's code
    const auto source = R"LUA(local function f(a, c)
    if c then
        if a then print("A") return end
    else
        print("D")
    end
end
for _, a in {true, false} do f(a, true) f(a, false) end
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: a repeat-until-true arm returning early does not become an endless loop", "[CheckPending][Return]") {
    const auto source = R"LUA(local function r15(a, b)
    if a then
        repeat
            if b then print("rp") return end
        until true
    else
        print("r15e")
    end
end
local function r15b(b)
    repeat
        if b then print("rp2") return end
    until true
    print("after")
end
for _, a in {true, false} do for _, b in {true, false} do r15(a, b) end r15b(a) end
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: a copy of a by-reference captured local is not inlined past the call that rewrites it", "[CheckPending][Inline][Capture]") {
    const auto source = R"LUA(local function u11(p) local q = p; local function set(v) p = v end; set(9); return p, q end
local function u11b(p) local q = p; local function set(v) p = v end; set(9); print(q); return p end
local function u11c(p, r) local q, s = p, r; local set = function(v) p = v; r = v end; set(9); return p, q, r, s end
local function u11d() local p = 1; local q = p; local function set(v) p = v end; set(9); return p, q end
local function u11e(...) local p = ...; local q = p; local function set(v) p = v end; set(9); return p, q end
print(u11(1)) print(u11b(1)) print(u11c(1, 2)) print(u11d()) print(u11e(1))
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: a raising value is not sunk into a lazy conditional-value arm", "[CheckPending][Inline][CondValue]") {
    const auto source = R"LUA(local function tern(c, a, b) if c then return a end return b end
local function f(c, t) return 10 + tern(c, t.x, 0) end
local function g(c, t, u) return tern(c, #t, u .. "s") end
print(pcall(f, true, {x = 1})) print((pcall(f, false, nil))) print((pcall(g, true, {}, {}))) print((pcall(g, false, nil, "a")))
)LUA";
    for (int debug = 0; debug <= 2; ++debug)
        CheckTraceWith(source, 2, debug);
}

TEST_CASE("Check pending: a call is not sunk into a lazy conditional-value arm", "[CheckPending][Inline][CondValue]") {
    const auto source = R"LUA(local n = 0
local function inc() n = n + 1 return n end
local function tern(c, a, b) if c then return a end return b end
for i = 0, 2 do
    local v = 10 + tern(i > 0, inc(), 0)
    print(v, n)
end
local function guard(a, b) if not a then return "none" end return b end
for i = 0, 2 do
    print(guard(i > 0, inc()), n)
end
)LUA";
    for (int debug = 1; debug <= 2; ++debug)
        CheckTraceWith(source, 2, debug, DecompilerFlags::RecoverInline);
}

TEST_CASE("Check pending: a body of a callee with other short-circuit control flow is not recovered as that callee", "[CheckPending][Inline][Recover]") {
    const auto source = R"LUA(local log = {}
local function t(n, v) log[#log + 1] = n return v end
local function s5(a, b, c) if (t(1, a) and t(2, b)) or t(3, c) then return "y" else return "n" end end
local function s6(a, b, c) if t(1, a) and (t(2, b) or t(3, c)) then return "y" end return "n" end
for _, a in {true, false} do for _, b in {true, false} do
    print(s5(a, b, a), s6(a, b, true))
end end
print(table.concat(log, ","))
)LUA";
    CheckTraceWith(source, 2, 0, DecompilerFlags::RecoverInline);
}

TEST_CASE("Check pending: a caller copy is not aligned with the callee's upvalue read", "[CheckPending][Inline][Recover]") {
    const auto source = R"LUA(local log = {}
local function t(n) log[#log + 1] = n return n end
local function swap(a, b) return b, a end
local function both(a, b) t(a) t(b) return a end
for i = 1, 2 do
    local a, b = swap(t(10), t(20))
    print(a, b, both(a, b))
end
print(table.concat(log, ","))
)LUA";
    CheckTraceWith(source, 2, 0, DecompilerFlags::RecoverInline);
}

TEST_CASE("Check pending: an inlined return jumping past a for loop's exit code is not lifted into the loop body", "[CheckPending][Loops]") {
    const auto source = R"LUA(local function a(n)
    for i = 1, n do
        if i == 1 then return "one" end
        break
    end
    return "none"
end
local function b(n)
    for i = 1, n do if i == 3 then return "three" end end
    for i = 1, n do if i == 2 then return "two?" end; break end
    return "none"
end
for n = 0, 3 do
    print(a(n))
    print("after", n)
end
for n = 0, 3 do
    print(b(n))
    print("after-b", n)
    print("after-b2", n)
end
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: closures an inlined call leaves unread do not multiply the output", "[CheckPending][Closures]") {
    constexpr int depth = 20;
    std::string source = "local x0 = 1\n";
    for (int i = 0; i < depth; ++i)
        source += std::format("local function f{}()\n local x{} = x{} + 1\n", i, i + 1, i);
    source += std::format(" return x{}\n", depth);
    for (int i = 0; i < depth; ++i)
        source += i < depth - 1 ? std::format("end\n return f{}()\n", depth - 1 - i) : "end\n";
    source += "print(f0())\n";
    for (int debug = 0; debug <= 2; ++debug) {
        const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(std::ranges::count(output, '\n') < 4000);
        CheckTraceWith(source, 2, debug);
    }
}

TEST_CASE("Check pending: a generic for variable written in its body keeps a global of that name visible after the loop", "[CheckPending][Naming]") {
    const std::string source = R"LUA(
k = "global"
local function w(t)
    for k, v in pairs(t) do
        if v == 2 then k = "changed" end
        print(k, v)
    end
    return k
end
local function x(t)
    for key, v in next, t do
        if v == 2 then key = "changed" end
        print(key, v)
    end
    return key
end
print(w({1, 2, 3}))
print(x({1, 2}))
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Check pending: a test of a local a closure rewrites is not folded to its initial constant", "[CheckPending][Closures]") {
    const std::string source = R"LUA(
local flag = true
local function off() flag = false end
for i = 1, 3 do
    if flag then print("on", i) end
    off()
end
local count = 2
local function bump() count = 5 end
for i = 1, 3 do
    if count <= 2 then print("low", i) end
    bump()
end
print("done")
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("A dropped dead initializer's note goes with its declaration", "[Decompiler][DeadLocalEliminator]") {
    const auto source = R"LUA(
local s = 3
s = 7
local b
local x = tonumber("1")
print(x)
if s > 0 then
  x = 111 + s
  b = x % 15
  local t = {}
  t.k = b
  if b ~= s * 133 + 6 then print("live", t.k) else print("dead") end
end
print(b)
)LUA";
    for (int opt = 0; opt <= 2; ++opt) {
        const auto out = lifting_semantics_test::DecompileOrFail(source, opt, DecompilerFlags::OptimizeIR | DecompilerFlags::AutoNameVariables, 0);
        INFO(out);
        const std::regex note{"overwritten before any read[^\\n]*\\n\\s*(\\S+)"};
        for (auto it = std::sregex_iterator(out.begin(), out.end(), note); it != std::sregex_iterator(); ++it)
            CHECK(((*it)[1] == "local" || (*it)[1] == "const"));
    }
}

TEST_CASE("A suffixed debug name never lands on one the capture pass gave another register", "[Decompiler][Naming]") {
    const auto source = R"LUA(
local function iter(t)
  local i = 0
  return function()
    i += 1
    return t[i] and i, t[i]
  end
end
for i, v in iter({"a", "b"}) do
  for _, w in iter({10, 20}) do
    print(i, v, w)
  end
end
)LUA";
    for (int debug = 0; debug <= 2; ++debug)
        CheckTraceWith(source, 2, debug);
}

TEST_CASE("An inlined select is not taken for a callee whose test or arms differ", "[Decompiler][Inline]") {
    const auto source = R"LUA(
local function has(t, k) return t[k] ~= nil end
local function default(v, d) if v == nil then return d end return v end
local t = {}
for i = 1, 2 do
  t[i] = i
  print(has(t, i), default(t[i + 1], "none"))
end
)LUA";
    CheckTraceWith(source, 2, 0, DecompilerFlags::RecoverInline);
    CheckTraceWith(source, 2, 2, DecompilerFlags::RecoverInline);
}

TEST_CASE("A loop variable keeps its name when the body's first inlined call binds its register", "[Decompiler][Naming]") {
    const auto source = R"LUA(
local function pred(x) return x % 2 == 0 end
local n = 0
for i = 1, 6 do
  if pred(i) and not pred(i // 2) then n += i end
end
print(n)
)LUA";
    for (int debug = 0; debug <= 2; ++debug) {
        CheckTraceWith(source, 2, debug);
        CheckTraceWith(source, 2, debug, DecompilerFlags::RecoverInline);
    }
    const auto output = DecompileWith(source, 2, 2, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "if pred(i) and not pred(i // 2) then"));
}

TEST_CASE("An auto-named store inside a nested block keeps the binding it writes", "[Decompiler][Naming]") {
    const auto source = R"LUA(
local function pick(character)
	local rootPart = character:FindFirstChild("HumanoidRootPart")
		or character:FindFirstChild("UpperTorso")
		or character:FindFirstChild("Torso")
		or character.PrimaryPart
	return rootPart
end
local function relook(inst, again)
	local part = inst:FindFirstChild("Handle")
	if again then
		part = inst:FindFirstChild("Grip")
	end
	return part
end
local inst = { PrimaryPart = "pp", Grip = "grip", Handle = "handle", FindFirstChild = function(self, n) return self[n] end, game = game }
print(pick(inst), relook(inst, true), relook(inst, false))
inst.Torso = "torso"
print(pick(inst), rawget(getfenv(), "torso"), rawget(getfenv(), "upperTorso"), rawget(getfenv(), "grip"))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    for (int opt = 0; opt <= 2; ++opt)
        CheckTraceWith(source, opt, 1, flags);
}

TEST_CASE("An or-chain ending in a field read folds whole after a call-statement head", "[Decompiler][ShortCircuit]") {
    const auto source = R"LUA(
local function four(t)
	return t.a() or t.b() or t.c() or t.d
end
local function assign(t, r)
	r = t.a() or t.b() or t.c() or t.d
	print(r, r)
end
print(four({ a = function() end, b = function() end, c = function() return 3 end, d = 4 }))
assign({ a = function() return 1 end, b = function() end, c = function() end, d = 4 })
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(return \w+\.a\(\) or \w+\.b\(\) or \w+\.c\(\) or \w+\.d)")));
    CHECK(std::regex_search(output, std::regex(R"(\w+ = \w+\.a\(\) or \w+\.b\(\) or \w+\.c\(\) or \w+\.d)")));
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("Closures on both sides of a conditional break share the loop body's cells", "[Decompiler][Closures]") {
    const auto source = R"LUA(
local function f(n)
    local live = {}
    for i = 1, n do
        local x, y = i, -i
        live[#live + 1] = function() return x, y end
        x, y = y, x
        if x == -3 then break end
        live[#live + 1] = function() return x, y end
    end
    live.n = #live
    return live
end
for _, g in ipairs(f(4)) do print(g()) end
)LUA";
    for (int opt = 0; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("A builtin call's argument folded to a constant keeps matching its FASTCALL", "[Decompiler][ConstantPropagation]") {
    const auto source = R"LUA(
local x = tonumber("1")
local h
if x then
    h = 7
else
    h = 7
end
print(bit32.lrotate(h, 12))
)LUA";
    for (int opt = 1; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug, DecompilerFlags::OptimizeIR);
}

TEST_CASE("An arm that continues to the latch takes the rest of the loop body as its else", "[Decompiler][IfChainSimplifier]") {
    const auto source = R"LUA(
local function f(bytes, total, emit)
    local i, pending = 1, false
    local s = 3
    while s ~= 0 do
        if s == 1 then
            local byte = bytes[i]
            total = math.abs(total - byte)
            i += 1
            s = 3
        elseif s == 2 then
            local byte = bytes[i]
            if byte == 255 then
                s = 5
            elseif byte == 0 then
                s = 4
            else
                total = bit32.bxor(total, byte)
                i += 1
                s = 3
            end
        elseif s == 3 then
            if i <= #bytes then s = 2 else s = 6 end
        elseif s == 4 then
            emit(total)
            total = 0
            i += 1
            s = 3
        elseif s == 5 then
            i += 1
            if i <= #bytes then
                s = 1
            else
                pending = true
                s = 6
            end
        elseif s == 6 then
            s = 0
        end
    end
    return total, pending
end
print(f({1, 2, 0, 255, 7, 3, 255}, 5, print))
)LUA";
    for (int opt = 1; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug) {
            CheckTraceWith(source, opt, debug, DecompilerFlags::OptimizeIR);
            CHECK(DecompileWith(source, opt, debug, DecompilerFlags::OptimizeIR).find("continue") == std::string::npos);
        }
}

TEST_CASE("A loop header entered from an if test and from inside that test's other arm lifts as a loop on both paths", "[Decompiler][Lifter]") {
    // the walk inside the repeat cached its header as a plain block, and the second entry copied that body without the loop
    // around it, leaving `continue` and `break` outside any loop
    const auto source = R"LUA(
local function f(a, b, s, i, n)
    local d
    while true do
        if a then
            if b then
                d = 2
            end
            if d then
                break
            end
        end
        while true do
            if s[i] then
                d = 1
                break
            end
            i = i + 1
            if i < n then
                continue
            end
            break
        end
        break
    end
    return i, d
end
print(f(true, true, {}, 0, 3), f(true, false, {}, 0, 3), f(false, true, {[2] = true}, 0, 3), f(false, false, {}, 5, 3))
)LUA";
    for (int opt = 1; opt <= 2; ++opt)
        for (int debug = 0; debug <= 2; ++debug)
            CheckTraceWith(source, opt, debug, DecompilerFlags::OptimizeIR);
}

TEST_CASE("A run of continue guards in a loop body stays flat instead of nesting past the parser", "[Decompiler][IfChainSimplifier]") {
    // each `if v == i then ...; continue end` lifted as an if/else around the rest of the body, one level per guard: 1200
    // guards nested deeper than the Luau parser accepts and the decompile failed
    std::string source = "local function run(t)\n    local acc = 0\n    for _, v in pairs(t) do\n";
    for (int i = 0; i < 1200; ++i)
        source += "        if v == " + std::to_string(i) + " then acc += 1 continue end\n        if acc > " + std::to_string(i) + " then acc -= v end\n";
    source += "    end\n    return acc\nend\nprint(run({1, 2, 3, 700, 1199, 5000}))\n";
    CheckTraceWith(source, 1, 1, DecompilerFlags::OptimizeIR);
    const auto out = DecompileWith(source, 1, 1, DecompilerFlags::OptimizeIR);
    CHECK(out.find("continue") != std::string::npos);
    CHECK(out.find("            if v == 1 then") == std::string::npos);
}

// fixtures are compiled O2 debug 1 and then dispatcher-threaded: each state's `s = K; jump` retargeted at state K's body
static std::string CheckThreadedFixture(
    const char *name,
    const DecompilerFlags flags = DecompilerFlags::OptimizeIR | DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops
) {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::ifstream fixture{std::string{FISSION_SOURCE_DIR "/Samples/FuzzFindings/"} + name, std::ios::binary};
    REQUIRE(fixture);
    const std::string bytecode{std::istreambuf_iterator<char>(fixture), std::istreambuf_iterator<char>()};
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, flags);
    REQUIRE(result.resultCode == DecompileResult::Success);
    const Luau::CompileOptions options{2, 2};
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
    INFO(name << "\n" << result.decompilationOutput);
    INFO("original:\n" << original.trace << "decompiled:\n" << decompiled.trace);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
    return result.decompilationOutput;
}

TEST_CASE("A dispatcher header with many back-edges keeps its guard continue enclosing", "[Decompiler][CFA]") {
    CheckThreadedFixture("threaded_dispatcher_guard_continue.luauac");
}

TEST_CASE("A test in a relaid loop body jumping back to its latch is a branch, not the loop's latch", "[Decompiler][CFA]") {
    CheckThreadedFixture("relaid_loop_body_test_jumps_back_to_latch.luauac");
}

TEST_CASE("State body copies keep their line info, so relaid code rolls no loop out of unrelated statements", "[Decompiler][CFA]") {
    CheckThreadedFixture("threaded_body_copies_keep_line_info.luauac");
    std::ifstream fixture{FISSION_SOURCE_DIR "/Samples/FuzzFindings/threaded_body_copies_keep_line_info.luauac", std::ios::binary};
    REQUIRE(fixture);
    const std::string bytecode{std::istreambuf_iterator<char>(fixture), std::istreambuf_iterator<char>()};
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(
        bytecode, DecompilerFlags::OptimizeIR | DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK_FALSE(std::regex_search(result.decompilationOutput, std::regex{R"(for \w+ = 15, 16 do)"}));
}

TEST_CASE("A break tail two arms of an if-chain share is emitted in both", "[Decompiler][CFA]") {
    CheckThreadedFixture("threaded_shared_break_tail.luauac");
}

TEST_CASE("With OptimizeIR, a local table only its own field stores reach is dropped with them", "[Decompiler][CheckPending][Optimization]") {
    const auto source = R"LUA(local function f(n)
    local t = {}
    print(n)
    t.k = 22
    t[2] = n
    print(n + 1)
    t[1] = 5
    return n + 1
end
print(f(1))
)LUA";
    const int optimization = GENERATE(1, 2);
    const auto flags = DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR;
    const auto output = DecompileWith(source, optimization, 1, flags);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "= 5"));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "= 22"));
    CheckTraceWith(source, optimization, 1, DecompilerFlags::OptimizeIR);
}

TEST_CASE("With OptimizeIR, a dispatcher whose states add a frozen upvalue threads away", "[Decompiler][CheckPending][Optimization]") {
    const auto source = R"LUA(local Z = 0 Z = Z
local function f(x)
    local s = 1
    while s ~= 0 do
        if s == 1 then
            x = x + 1
            s = 2 + Z
        elseif s == 2 then
            x = x * 2
            s = 3 - Z
        elseif s == 3 then
            x = x - 5
            s = Z
        end
    end
    return x
end
print(f(1), f(2))
)LUA";
    const int optimization = GENERATE(1, 2);
    const auto flags = DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR;
    const auto output = DecompileWith(source, optimization, 1, flags);
    INFO(output);
    CHECK_FALSE(lifting_semantics_test::Contains(output, "while"));
    CheckTraceWith(source, optimization, 1, DecompilerFlags::OptimizeIR);
}

TEST_CASE("Returns written twice stay twice; guards written with and or or not keep their operator", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local log = {}
local function test(tag, v)
    log[#log + 1] = tag
    return v
end
local function all(a, b)
    if test("a", a) then
        if test("b", b) then
            return true, 1
        else
            return false, "denied"
        end
    else
        return false, "denied"
    end
end
local function veto(a, b)
    if test("b", b) then
        return "skip"
    elseif test("a", a) then
        return "ok"
    else
        return "skip"
    end
end
local function pair(a, b)
    if test("a", a) and test("b", b) then
        return "both"
    end
    return "none"
end
local function veto2(a, b)
    if test("b", b) or not test("a", a) then
        return "skip"
    end
    return "ok"
end
print(all(true, true), all(true, false), all(false, true), veto(true, false), veto(false, true), veto(false, false), pair(true, false), veto2(false, true), table.concat(log))
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if test\("a", \w+\) then\s+if test\("b", \w+\) then\s+return true, 1\s+end\s+return false, "denied"\s+end\s+return false, "denied")")));
    CHECK(std::regex_search(output, std::regex(R"(if test\("a", \w+\) and test\("b", \w+\) then)")));
    CHECK(std::regex_search(output, std::regex(R"(if test\("b", \w+\) or not test\("a", \w+\) then)")));
    CHECK(lifting_semantics_test::CountOccurrences(output, "return \"skip\"") == 3);
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("With OptimizeIR, a boolean field store on a parameter folds into the test, read at the store as before", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function apply(object)
    local first = object
    local swap = setmetatable({}, { __index = function() object = { tag = "new" } return "fast" end })
    if swap.mode == "fast" then
        object.fast = true
    else
        object.fast = false
    end
    return first.fast, object.fast
end
local function plain(cfg, object)
    if cfg.mode == "fast" then
        object.fast = true
    else
        object.fast = false
    end
    return object
end
print(apply({}), plain({ mode = "fast" }, {}).fast, plain({}, { fast = "unset" }).fast)
)LUA";
    const int optimization = GENERATE(0, 1);
    const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\w+\.fast = \w+\.mode == "fast")")));
    CHECK_FALSE(lifting_semantics_test::Contains(output, "fast = true"));
    CheckTraceWith(source, optimization, 1);
}

TEST_CASE("Dropping commuting number annotations stays linear over an obfuscated chain of locals", "[Decompiler][CheckPending][Types]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::ifstream fixture{std::string{FISSION_SOURCE_DIR "/Samples/FuzzFindings/luraph_checksum_codec_number_guard.luauac"}, std::ios::binary};
    REQUIRE(fixture);
    const std::string bytecode{std::istreambuf_iterator<char>(fixture), std::istreambuf_iterator<char>()};
    Decompiler decompiler{};
    decompiler.SetDecompileBudget(std::chrono::seconds(20));
    const auto result = decompiler.DecompileVanillaBytecode(
        bytecode, DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments | DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
}

TEST_CASE("A failed inner test of an or-chain arm still reaches the shared second arm", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function check(read)
    return if (read("local") and (if read("expired") then false else read("trusted")))
        or (read("shared") and (if read("signed") then read("owner") else nil))
        then read("accept") else read("reject")
end
local function run(values)
    local log = {}
    local result = check(function(key)
        table.insert(log, key)
        return values[key]
    end)
    return tostring(result) .. ":" .. table.concat(log, ",")
end
print(run({ reject = false }))
print(run({ ["local"] = true, trusted = 0, accept = "local" }))
print(run({ ["local"] = true, expired = true, shared = true, signed = true, owner = "", accept = false }))
print(run({ ["local"] = 0, trusted = false, shared = true, signed = false, reject = "none" }))
print(run({ shared = true, signed = true, owner = false, reject = 0 }))
print(run({ shared = true, signed = true, owner = true }))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A tail shared by an elseif arm and its first branch runs every statement on both paths", "[Decompiler][CheckPending][Conditions]") {
    const auto source = R"LUA(local function auction(bidders, stop, read)
    local i, high, winner = 0, 0, nil
    if #bidders > 0 then
        repeat
            i += 1
            local entry = bidders[i]
            local bid = entry.amount
            local price
            if bid > 0 and read("signed", i) then
                price = math.max(0, bid - entry.credit)
            elseif bid < 0 or read("backup", i) then
                price = entry.credit + entry.cap
            else
                read("skip", i)
                continue
            end
            if entry.units > 1 and price > high then
                high, winner = price, i
            end
            if high >= stop then break end
            read("standing", i, high, winner)
        until i == #bidders
    end
    return high, winner, i
end
local log = {}
local function read(key, ...)
    table.insert(log, key .. ":" .. table.concat({ ... }, "/"))
    return key ~= "skip" and (... % 3 ~= 0)
end
local bidders = {
    { amount = 5, credit = 1, cap = 2, units = 2 },
    { amount = -4, credit = 3, cap = 4, units = 2 },
    { amount = 7, credit = 2, cap = 1, units = 1 },
    { amount = 9, credit = 0, cap = 9, units = 3 },
    { amount = 2, credit = 9, cap = 5, units = 2 },
}
print(auction(bidders, 100, read))
print(auction(bidders, 7, read))
print(table.concat(log, ","))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 1);
    CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A kind name given in a nested block never repeats a name an enclosing block binds", "[Decompiler][CheckPending][Naming]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const auto read = [](const char *name) {
        std::ifstream fixture{std::string{FISSION_SOURCE_DIR "/Samples/FuzzFindings/"} + name, std::ios::binary};
        REQUIRE(fixture);
        return std::string{std::istreambuf_iterator<char>(fixture), std::istreambuf_iterator<char>()};
    };
    const auto source = read("kind_names_nested_block_shadow.luau");
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(
        read("kind_names_nested_block_shadow.luauac"), DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments |
                                                           DecompilerFlags::VanillaEnvironment | DecompilerFlags::RecoverInline |
                                                           DecompilerFlags::RerollLoops | DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    const Luau::CompileOptions options{2, 0};
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
    INFO("decompiled:\n" << result.decompilationOutput);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
}

TEST_CASE("A store inside a loop that also builds a closure keeps the local unknown after the loop", "[Decompiler][CheckPending][DeadArms]") {
    const auto source = R"LUA(local function trackBlock(seed)
    local acc = seed % 997
    local captured = {}
    for outer = 1, 3 do
        local index = 0
        local last = 0
        repeat
            index += 1
            local snapshot = outer * 100 + index + acc % 7
            local closure = function() return snapshot + index + outer end
            captured[#captured + 1] = closure
            acc = (acc + snapshot) % 100003
            if index == 2 then
                last = closure()
                continue
            end
            if acc % 11 == 0 then
                last = -snapshot
                break
            end
            acc = (acc + 13) % 100003
        until snapshot > 400 or index > 5
        if last ~= 0 and outer > 1 then
            acc = (acc + last) % 100003
        end
    end
    return acc, #captured
end
print(trackBlock(3))
)LUA";
    const int optimization = GENERATE(0, 1, 2);
    CheckTraceWith(source, optimization, 2, DecompilerFlags::OptimizeIR);
}

TEST_CASE("An unread local written over an expression temporary's register is declared, not assigned", "[Decompiler][CheckPending][Naming]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::ifstream fixture{std::string{FISSION_SOURCE_DIR "/Samples/FuzzFindings/dead_local_in_temp_register.luau"}, std::ios::binary};
    REQUIRE(fixture);
    const std::string source{std::istreambuf_iterator<char>(fixture), std::istreambuf_iterator<char>()};
    const Luau::CompileOptions compiled{0, 0};
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(
        Luau::compile(source, compiled), DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment |
                                             DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO("decompiled:\n" << result.decompilationOutput);
    CHECK(std::regex_search(result.decompilationOutput, std::regex{R"((local|const) \w+ = 1\.5 \+ 10\n)"}));
    const Luau::CompileOptions options{1, 0};
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
}

TEST_CASE("A threaded counter loop stays one loop, and a counted repeat with a literal bound is a numeric for", "[Decompiler][CheckPending][Loops]") {
    const auto early = R"LUA(local function run(n)
    local state = 1
    local acc = n
    local i = 0
    while state ~= 0 do
        if state == 1 then
            i += 1
            acc += i * 2
            if i >= 5 or acc > 30 then
                state = 9
            else
                state = 1
            end
        elseif state == 9 then
            state = 0
        end
    end
    return acc, i
end
for n = 0, 40, 7 do
    print(run(n))
end
)LUA";
    const auto exits = R"LUA(local function run(n)
    local state = 2
    local acc = n + 1
    local step = 0
    while state ~= 0 do
        if state == 2 then
            step += 1
            acc *= 3
            if acc > 500 then
                state = 40
            else
                state = 3
            end
        elseif state == 3 then
            acc += 20
            if step >= 3 then
                state = 41
            else
                state = 2
            end
        elseif state == 40 then
            acc -= 1
            state = 0
        elseif state == 41 then
            acc -= 2
            state = 0
        end
    end
    print("live", acc, step)
    return acc
end
for n = 0, 30, 6 do
    print(run(n))
end
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment;
    CheckTraceWith(early, 1, 1, flags);
    CheckTraceWith(exits, 1, 1, flags);
    const auto first = DecompileWith(early, 1, 1, flags);
    INFO(first);
    CHECK(std::regex_search(first, std::regex{R"(repeat\n[\s\S]*until \w+ >= 5 or)"}));
    CHECK_FALSE(std::regex_search(first, std::regex{R"(\bif \w+)"}));
    const auto second = DecompileWith(exits, 1, 1, flags);
    INFO(second);
    // both ways out of the loop share the one print after it
    CHECK(std::regex_search(second, std::regex{R"(while true do\n[\s\S]*break[\s\S]*break[\s\S]*print\("live", )"}));
    CHECK(second.find("print(\"live\"") == second.rfind("print(\"live\""));
}

TEST_CASE("A loop bound in a register an expression later targets stays a literal, and a counter declared ahead of its loop is a local", "[Decompiler][CheckPending][Loops]") {
    const auto source = R"LUA(local function f(a, b, t)
    local c = -#tostring(b)
    t[(a - (if b <= 64 then (if a ~= a then a else 5) else 10)) % 5 + 1] = c
    for s = 0, 3, 2 do
        local fence = 0
        while true do
            fence += 1
            if fence > 3 then
                break
            end
            c, a = ((if c <= s then b else b) or 100) - t.x, (t[a] ~= nil and #t or c)
        end
    end
    return c, a, b
end
print(f(3, 4, { x = 1 }))
print(f(100, 2, { 1, 2, x = 7 }))
)LUA";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment;
    CheckTraceWith(source, 2, 1, flags);
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex{R"(local (\w+) = 0\n\s*while true do\n\s*\1 \+= 1\n\s*if \1 > 3 then\n\s*break)"}));
    CHECK_FALSE(std::regex_search(output, std::regex{R"(local \w+ = 3\b)"}));
}

TEST_CASE("A builtin call ahead of a later argument's nested builtin call still renders inline", "[Decompiler][CheckPending][Inlining]") {
    const auto source = R"LUA(local function recover(data, offset, label, key)
    return string.lower(label), math.max(buffer.readi8(data, offset), -math.abs(key))
end
print(recover(buffer.create(4), 0, "A", 3))
print(pcall(recover, nil, 0, "A", 3))
)LUA";
    for (const int optimization : {1, 2}) {
        CheckTraceWith(source, optimization, 1, DecompilerFlags::AutoNameVariables);
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::AutoNameVariables);
        INFO(output);
        CHECK(std::regex_search(output, std::regex{R"(return string\.lower\(\w+\), math\.max\(buffer\.readi8\(\w+, \w+\), -math\.abs\(\w+\)\))"}));
    }
}

TEST_CASE("A swap temporary reused by an or-expression copied into a local stays one local, not a scoped block per swap", "[Decompiler][CheckPending][Locals]") {
    const auto source = R"LUA(local function crunch(flag, seed)
    local a, b, c, d = seed, seed + 1, seed * 2, 0
    if flag then
        c = c ~= 7049 and c or c + 1 a, b = b, a + 9352 c = c ~= 8396 and c or c + 1 d = d + (a - b) // 53
        a, b = b, a + 5884 d = d + (a - b) // 33 a, b = b, a + 5791 a, b = b, a + 9139 c = c ~= 5945 and c or c + 1
    end
    return a, b, c, d
end
print(crunch(true, 3), crunch(false, 4))
)LUA";
    CheckTraceWith(source, 1, 1, DecompilerFlags::AutoNameVariables);
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::AutoNameVariables);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex{R"(\n\s*do\n)"}));
}

TEST_CASE("A boolean diamond merging into a repeat loop's head is the value the loop tests", "[Decompiler][Lifter]") {
    CheckThreadedFixture(
        "bool_diamond_into_repeat_header.luauac",
        DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops | DecompilerFlags::InferTypes |
            DecompilerFlags::InferRobloxTypes
    );
}

TEST_CASE("A loop a threaded jump enters past its head gets a copy of what that entry runs", "[Decompiler][CFA]") {
    CheckThreadedFixture(
        "threaded_loop_second_entry_split.luauac",
        DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops | DecompilerFlags::InferTypes |
            DecompilerFlags::InferRobloxTypes
    );
}

TEST_CASE("A latch recorded with another loop's exit still closes the loop its header heads", "[Decompiler][Lifter]") {
    CheckThreadedFixture(
        "threaded_five_state_web_split.luauac",
        DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops | DecompilerFlags::InferTypes |
            DecompilerFlags::InferRobloxTypes
    );
}

static constexpr auto kBenchFlags =
    DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops | DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes;

TEST_CASE("Two fresh tables compare unequal, so a guard on them folds", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_fresh_tables_compare_unequal.luauac", kBenchFlags);
}

TEST_CASE("A guard on values that differ by path still folds where every path decides it alike", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_phi_guard_range_join.luauac", kBenchFlags);
}

TEST_CASE("A numeric for loop leaves the guards above its registers known", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_guard_survives_numeric_loop.luauac", kBenchFlags);
}

TEST_CASE("A peeled copy of a loop header ahead of the loop jumps to the header instead", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_peeled_loop_header_rejoins.luauac", kBenchFlags);
}

TEST_CASE("What only fed folded junk tests is dropped with them", "[Decompiler][CFA]") {
    const auto output = CheckThreadedFixture("cfa_junk_test_operands_dropped.luauac", kBenchFlags);
    CHECK_FALSE(std::regex_search(output, std::regex{R"(= not \w+|= #\w+\n)"}));
}

TEST_CASE("An inner loop that sets a flag and jumps back to the outer test of it leaves both loops", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_flag_exit_from_inner_loop.luauac", kBenchFlags);
}

TEST_CASE("Two conditional back edges into one header each keep their exit", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_two_conditional_latches.luauac", kBenchFlags);
}

TEST_CASE("An if whose arm opens an infinite loop takes no merge from inside that loop", "[Decompiler][CFA]") {
    CheckThreadedFixture("cfa_if_merge_not_inside_arm_loop.luauac", kBenchFlags);
}

static void CheckModuleFixture(const char *name, const char *driver) {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::ifstream fixture{std::string{FISSION_SOURCE_DIR "/Samples/FuzzFindings/"} + name, std::ios::binary};
    REQUIRE(fixture);
    const std::string bytecode{std::istreambuf_iterator<char>(fixture), std::istreambuf_iterator<char>()};
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, kBenchFlags | DecompilerFlags::OmitFissionComments | DecompilerFlags::VanillaEnvironment);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{2, 0}, "", driver);
}

TEST_CASE("A copy chain read in another block renders before the copied register is reassigned", "[Decompiler][Inlining]") {
    CheckModuleFixture(
        "ssa_copy_chain_across_blocks_reads_rebound_register.luauac",
        R"(local m = __integration_subject(); for _, n in { 5, 1, -2 } do print(m.classify(n, {}, "")) end)"
    );
}

TEST_CASE("A copy of a copy renders before a later write to the captured local it reads", "[Decompiler][Inlining]") {
    integration_test::Check(R"(local function tally(n, xs)
    local count = n
    local function bump(k)
        count += k or 1
        return count
    end
    bump(2)
    count = count * 10
    local after = bump()
    return count, after, bump(#xs)
end
return tally)", "local f = __integration_subject(); print(f(1, {1, 2})); print(f(4, {}))");
}

TEST_CASE("Renaming a call's local declaration leaves the outer binding its arguments read", "[Decompiler][Renaming]") {
    CheckModuleFixture(
        "ssa_renamer_keeps_outer_read_in_call_declaration.luauac",
        R"(local m = __integration_subject(); print(m.nearest(1, { 5 }, "")); print(m.nearest(6, { 4, 6, 6, 1, 3, 9, 12 }, "")))"
    );
}

TEST_CASE("A numeric-for control local shadows an enclosing same-named local", "[Decompiler][DeadArmPruner][Semantics]") {
    const std::string source = "local function scan(limit)\n    local total = 0\n    for index = 1, 4 do\n        index = index * 2\n        total += index\n    end\n"
                               "    for index = limit, 1, -1 do\n        if index % 2 == 0 then continue end\n        total += index * 3\n    end\n    return total\nend\n"
                               "print(scan(6), scan(9), scan(2))";
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const Luau::CompileOptions options{1, 2};
    DecompilerSettings settings;
    settings.flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments;
    settings.deepDeadArms = true;
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(source, settings, options);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), Luau::compile("", options));
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), Luau::compile("", options));
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
}

TEST_CASE("Duplicate inlined helper bodies are not peeled loop entries", "[Decompiler][CFA][Semantics]") {
    const std::string source = "local function helper(x, y)\n    if x > y then\n        return x - y, y + 1\n    end\n    return x + y, y - 1\nend\n"
                               "local function run(a, b)\n    a = (a + helper(b, 2)) % 97\n    for i = 1, 3 do\n        b = (b * 3 + helper(a, i)) % 97\n    end\n"
                               "    for i = 1, 2 do\n        a = (a * 5 + helper(b, i)) % 97\n    end\n    return a, b\nend\n"
                               "print(run(1, 2), run(7, 9))";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments;
    INFO(DecompileWith(source, 2, 1, flags));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A single-pass flag loop does not leave a constant if guard", "[Decompiler][DeadArmPruner][Semantics]") {
    const std::string source = "local n = select(\"#\", ...)\nlocal total = n\nlocal running = true\n"
                               "while running do\n    total += 9\n    running = false\nend\n"
                               "print(total)\nreturn total";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(output.find("if ") == std::string::npos);
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A dispatcher arm whose body was already lifted as a threaded continuation still runs", "[Decompiler][CFA][Semantics]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    const int k1 = builder.addConstantNumber(1);
    const int k2 = builder.addConstantNumber(2);
    const int kf = builder.addConstantString({"flag", 4});
    builder.emitAD(LOP_LOADN, 0, 1);
    builder.emitAD(LOP_LOADN, 1, 0);
    const size_t header = builder.emitLabel();
    builder.emitAD(LOP_JUMPIF, 0, 0);
    builder.emitLabel();
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    const size_t c1 = builder.emitLabel();
    builder.emitAD(LOP_JUMPXEQKN, 0, 0);
    builder.emitAux(static_cast<uint32_t>(k1) | 0x80000000u);
    const size_t j1 = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t c2 = builder.emitLabel();
    builder.emitAD(LOP_JUMPXEQKN, 0, 0);
    builder.emitAux(static_cast<uint32_t>(k2) | 0x80000000u);
    const size_t j2 = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t dflt = builder.emitLabel();
    builder.emitABC(LOP_LOADB, 0, 0, 0);
    const size_t jd = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t b1 = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitABC(LOP_ADD, 1, 1, 2);
    builder.emitABC(LOP_GETGLOBAL, 3, 0, 0);
    builder.emitAux(static_cast<uint32_t>(kf));
    const size_t jDirect = builder.emitLabel();
    builder.emitAD(LOP_JUMPIF, 3, 0);
    builder.emitAD(LOP_LOADN, 2, 2);
    builder.emitABC(LOP_OR, 0, 3, 2);
    const size_t jb1 = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t pathTrue = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 0, 2);
    const size_t jPath = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t b2 = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 2);
    builder.emitABC(LOP_ADD, 1, 1, 2);
    builder.emitABC(LOP_GETGLOBAL, 3, 0, 0);
    builder.emitAux(static_cast<uint32_t>(kf));
    std::vector<size_t> chainJumps;
    for (int i = 0; i < 300; ++i) {
        chainJumps.push_back(builder.emitLabel());
        builder.emitAD(LOP_JUMPIF, 3, 0);
    }
    builder.emitABC(LOP_LOADB, 0, 0, 0);
    const size_t jb2 = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t retl = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    REQUIRE(builder.patchJumpD(header, c1));
    REQUIRE(builder.patchJumpD(c1, c2));
    REQUIRE(builder.patchJumpD(j1, b1));
    REQUIRE(builder.patchJumpD(c2, dflt));
    REQUIRE(builder.patchJumpD(j2, b2));
    REQUIRE(builder.patchJumpD(jd, header));
    REQUIRE(builder.patchJumpD(jDirect, pathTrue));
    REQUIRE(builder.patchJumpD(jPath, b2));
    REQUIRE(builder.patchJumpD(jb1, header));
    REQUIRE(builder.patchJumpD(jb2, header));
    for (const size_t jump : chainJumps)
        REQUIRE(builder.patchJumpD(jump, retl));
    builder.endFunction(6, 0);
    builder.setMainFunction(main);
    builder.finalize();

    const auto flags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::OmitFissionComments;
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerSettings{flags});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const Luau::CompileOptions options{2, 1};
    const auto originalPrelude = Luau::compile("", options);
    const auto flaggedPrelude = Luau::compile("flag = true", options);
    const auto decompiled = Luau::compile(result.decompilationOutput, options);
    for (const auto &prelude : {originalPrelude, flaggedPrelude}) {
        const auto original = fuzz::RunLuauTrace(builder.getBytecode(), prelude);
        const auto actual = fuzz::RunLuauTrace(decompiled, prelude);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        CHECK(actual.status == original.status);
        CHECK(actual.trace == original.trace);
    }
}

TEST_CASE("An arithmetic loop carried value tested after the loop is not a surviving dispatcher", "[Decompiler][CFA][Semantics]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    const int k0 = builder.addConstantNumber(0);
    const int k1 = builder.addConstantNumber(1);
    const int k2 = builder.addConstantNumber(2);
    const int k3 = builder.addConstantNumber(3);
    const int k8 = builder.addConstantNumber(8);
    const int kf = builder.addConstantString({"flag", 4});

    auto emitEqJump = [&](int reg, int constant) {
        const size_t at = builder.emitLabel();
        builder.emitAD(LOP_JUMPXEQKN, reg, 0);
        builder.emitAux(static_cast<uint32_t>(constant));
        return at;
    };

    builder.emitAD(LOP_LOADN, 1, 1);
    builder.emitABC(LOP_GETGLOBAL, 2, 0, 0);
    builder.emitAux(static_cast<uint32_t>(kf));
    const size_t limitJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIF, 2, 0);
    builder.emitAD(LOP_LOADN, 3, 4);
    const size_t loopInit = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t limitEight = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 3, 8);
    const size_t loopStart = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 0, 1);
    const size_t loopHeader = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFEQ, 0, 0);
    builder.emitAux(3);
    builder.emitABC(LOP_ADD, 0, 0, 0);
    const size_t loopBack = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t valueTest = emitEqJump(0, k8);
    builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 5);
    builder.emitABC(LOP_ADD, 1, 1, 2);
    const size_t restore = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 0, 1);
    const size_t enterDispatch = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);

    const size_t dispatch = builder.emitLabel();
    const size_t test0 = emitEqJump(0, k0);
    const size_t test1 = emitEqJump(0, k1);
    const size_t test2 = emitEqJump(0, k2);
    const size_t test3 = emitEqJump(0, k3);
    builder.emitLabel();
    builder.emitAD(LOP_LOADN, 1, 99);
    const size_t defaultExit = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);

    const size_t body1 = builder.emitLabel();
    builder.emitABC(LOP_GETGLOBAL, 2, 0, 0);
    builder.emitAux(static_cast<uint32_t>(kf));
    const size_t body1Flag = builder.emitLabel();
    builder.emitAD(LOP_JUMPIF, 2, 0);
    builder.emitAD(LOP_LOADN, 2, 1);
    builder.emitABC(LOP_ADD, 1, 1, 2);
    builder.emitAD(LOP_LOADN, 0, 2);
    const size_t body1FalseJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);
    const size_t body1True = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 10);
    builder.emitABC(LOP_ADD, 1, 1, 2);
    builder.emitAD(LOP_LOADN, 0, 3);
    const size_t body1TrueJump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);

    const size_t body2 = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 3);
    builder.emitABC(LOP_MUL, 1, 1, 2);
    builder.emitAD(LOP_LOADN, 0, 0);
    const size_t body2Jump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);

    const size_t body3 = builder.emitLabel();
    builder.emitAD(LOP_LOADN, 2, 100);
    builder.emitABC(LOP_ADD, 1, 1, 2);
    builder.emitAD(LOP_LOADN, 0, 0);
    const size_t body3Jump = builder.emitLabel();
    builder.emitAD(LOP_JUMP, 0, 0);

    const size_t exit = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 1, 2, 0);

    REQUIRE(builder.patchJumpD(limitJump, limitEight));
    REQUIRE(builder.patchJumpD(loopInit, loopStart));
    REQUIRE(builder.patchJumpD(loopHeader, valueTest));
    REQUIRE(builder.patchJumpD(loopBack, loopHeader));
    REQUIRE(builder.patchJumpD(valueTest, restore));
    REQUIRE(builder.patchJumpD(enterDispatch, dispatch));
    REQUIRE(builder.patchJumpD(test0, exit));
    REQUIRE(builder.patchJumpD(test1, body1));
    REQUIRE(builder.patchJumpD(test2, body2));
    REQUIRE(builder.patchJumpD(test3, body3));
    REQUIRE(builder.patchJumpD(defaultExit, exit));
    REQUIRE(builder.patchJumpD(body1Flag, body1True));
    REQUIRE(builder.patchJumpD(body1FalseJump, dispatch));
    REQUIRE(builder.patchJumpD(body1TrueJump, dispatch));
    REQUIRE(builder.patchJumpD(body2Jump, dispatch));
    REQUIRE(builder.patchJumpD(body3Jump, dispatch));
    builder.endFunction(4, 0);
    builder.setMainFunction(main);
    builder.finalize();

    const auto flags = DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops | DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes |
                       DecompilerFlags::OmitFissionComments;
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerSettings{flags});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const Luau::CompileOptions options{2, 1};
    const auto decompiled = Luau::compile(result.decompilationOutput, options);
    for (const auto &prelude : {Luau::compile("", options), Luau::compile("flag = true", options)}) {
        const auto original = fuzz::RunLuauTrace(builder.getBytecode(), prelude);
        const auto actual = fuzz::RunLuauTrace(decompiled, prelude);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        CHECK(actual.status == original.status);
        CHECK(actual.trace == original.trace);
    }
    CHECK(result.decompilationOutput.find("while true") == std::string::npos);
}


TEST_CASE("A non-finite arithmetic test is decided instead of left as a branch", "[Decompiler][CFA][Semantics]") {
    fuzz::EnableLuauFlags();
    Luau::BytecodeBuilder builder;
    const auto main = builder.beginFunction(0, false);
    builder.emitAD(LOP_LOADN, 1, 0);
    builder.emitAD(LOP_LOADN, 2, 5);
    builder.emitABC(LOP_DIV, 3, 2, 1);
    builder.emitABC(LOP_MOD, 4, 2, 3);
    const size_t equalJump = builder.emitLabel();
    builder.emitAD(LOP_JUMPIFEQ, 4, 0);
    builder.emitAux(4);
    builder.emitABC(LOP_RETURN, 2, 2, 0);
    const size_t notEqualArm = builder.emitLabel();
    builder.emitABC(LOP_RETURN, 1, 2, 0);
    REQUIRE(builder.patchJumpD(equalJump, notEqualArm));
    builder.endFunction(5, 0);
    builder.setMainFunction(main);
    builder.finalize();

    const auto flags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR;
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(builder.getBytecode(), DecompilerSettings{flags});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const Luau::CompileOptions options{2, 1};
    const auto decompiled = Luau::compile(result.decompilationOutput, options);
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(builder.getBytecode(), prelude);
    const auto actual = fuzz::RunLuauTrace(decompiled, prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(actual.status == original.status);
    CHECK(actual.trace == original.trace);
    CHECK(result.decompilationOutput.find("if ") == std::string::npos);
}


TEST_CASE("A four-state tandem dispatcher keeps its behaviour", "[Decompiler][Rewriters][Semantics]") {
    const std::string source = R"LUA(local function run(data, total, flag, emit)
    local i, state = 0, 2
    while state ~= 0 do
        if state == 1 then
            i += 1
            local x = data[i]
            total += x
            emit("blue", total)
            if i ~= #data then
                state = total < 0 and 1 or 3
            else
                state = 4
            end
        elseif state == 2 then
            state = flag and 1 or 3
        elseif state == 3 then
            i += 1
            local x = data[i]
            total -= x
            emit("gold", total)
            if i ~= #data then
                state = total < 0 and 3 or 1
            else
                state = 4
            end
        elseif state == 4 then
            state = 0
        end
    end
    return total
end
local out = {}
run({ 1, -2, 3 }, 4, true, function(tag, value) table.insert(out, tag .. ":" .. value) end)
print(table.concat(out, ","))
)LUA";
    const Luau::CompileOptions options{2, 1};
    const auto bytecode = Luau::compile(source, options);
    const auto flags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::OmitFissionComments;
    DecompilerSettings settings{flags};
    settings.deepDeadArms = true;
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, settings);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const auto decompiled = Luau::compile(result.decompilationOutput, options);
    const auto prelude = Luau::compile("", options);
    const auto originalTrace = fuzz::RunLuauTrace(bytecode, prelude);
    const auto actualTrace = fuzz::RunLuauTrace(decompiled, prelude);
    REQUIRE(originalTrace.status == fuzz::SemTrace::Status::Ok);
    CHECK(actualTrace.status == originalTrace.status);
    CHECK(actualTrace.trace == originalTrace.trace);
}

TEST_CASE("Calls inlined side by side recover from their lines when constants folded part of a body", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local RANK = { a = 0, b = 1, c = 2 }
local function rankOf(name)
    return RANK[name] or 0
end
local function yieldOf(plots, rain)
    return plots * 2 + rain
end
local function feeFor(km, parcel)
    if parcel > 5 then
        return km * 2 + parcel
    end
    return km + parcel
end
local M = {}
function M.a(p, q, r) return p and rankOf(q) * #r or rankOf(r) * #q end
function M.b(x, y) return yieldOf(x, 1) * 3 + yieldOf(y, 2) - yieldOf(4, x) end
function M.c(x, y) return yieldOf(y, x) + yieldOf(2, y) * yieldOf(x, 7) end
function M.d(o) return feeFor(o.km, 2) + feeFor(o.a, 9) end
function M.e(o)
    local fee = o.a > 1 and feeFor(o.km, 2) or feeFor(o.a, o.km)
    return fee + 1
end
print(M.a(true, "b", "cc"), M.a(false, "b", "c"), M.b(3, 4), M.c(3, 4))
for i = 1, 3 do
    print(M.d({ km = i * 4, a = i }), M.e({ km = i * 4, a = i }))
end
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(rankOf\(\w+\) \* #\w+ or rankOf\(\w+\) \* #\w+)")));
    CHECK(std::regex_search(output, std::regex(R"(yieldOf\(\w+, 1\) \* 3 \+ yieldOf\(\w+, 2\) - yieldOf\(4, \w+\))")));
    CHECK(std::regex_search(output, std::regex(R"(yieldOf\(\w+, \w+\) \+ yieldOf\(2, \w+\) \* yieldOf\(\w+, 7\))")));
    CHECK(std::regex_search(output, std::regex(R"(feeFor\(\w+\.km, 2\) \+ feeFor\(\w+\.a, 9\))")));
    CHECK(std::regex_search(output, std::regex(R"(and feeFor\(\w+\.km, 2\) or feeFor\(\w+\.a, \w+\.km\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A call feeding a loop's limit recovers and leaves the loop its unwritten step", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function window(rating, spread)
    if rating > spread then
        return spread
    end
    return rating * 2 + spread
end
local function scale(a, b)
    return a * 2 + b
end
local function run(pool, rating)
    local total = 0
    for slot = 1, window(#pool, rating) do
        total += pool[slot] or slot
    end
    for slot = 1, scale(rating, 1) do
        total = total * 2 + slot
    end
    return total
end
print(run({ 5, 6, 7 }, 2), run({ 5, 6 }, 4), run({}, 0))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for \w+ = 1, window\(#\w+, \w+\) do)")));
    CHECK(std::regex_search(output, std::regex(R"(for \w+ = 1, scale\(\w+, 1\) do)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A call whose own line its nested call overwrote recovers when nothing reads its closure", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local PRICE = { flour = 2, egg = 1 }
local function unitPrice(name)
    return PRICE[name] or 0
end
local function lineCost(name, qty)
    return unitPrice(name) * qty
end
local function batchCost(lines)
    return lineCost(lines[1][1], lines[1][2]) + lineCost(lines[2][1], lines[2][2])
end
local M = {}
function M.fits(lines, budget)
    return batchCost(lines) <= budget
end
function M.one(name, qty)
    return lineCost(name, qty)
end
print(M.fits({ { "flour", 3 }, { "egg", 4 } }, 10), M.fits({ { "flour", 3 }, { "egg", 4 } }, 9), M.one("egg", 5))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(lineCost\((\w+)\[1\]\[1\], \1\[1\]\[2\]\) \+ lineCost\(\1\[2\]\[1\], \1\[2\]\[2\]\))")));
    CHECK(std::regex_search(output, std::regex(R"(return batchCost\(\w+\) <= \w+)")));
    CHECK(std::regex_search(output, std::regex(R"(return lineCost\(\w+, \w+\))")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Closures an unrolled loop made roll back into it with the calls inlined in them", "[Decompiler][CheckPending][Inline]") {
    const auto source = R"LUA(local function pressCost(stock, slot)
    local base = stock[slot] or 0
    return base * 2 + slot
end
local M = {}
function M.bind(stock)
    local handlers = {}
    for slot = 2, 1, -1 do
        handlers[#handlers + 1] = function(qty)
            return pressCost(stock, slot) * qty
        end
    end
    return handlers
end
function M.apart()
    local t = {}
    t[1] = function() return 1 end t[2] = function() return 2 end
    return t
end
local b = M.bind({ 7, 9 })
local a = M.apart()
print(#b, b[1](2), b[2](3), a[1](), a[2]())
)LUA";
    const auto flags =
        DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for (\w+) = 2, 1, -1 do\s+(\w+)\[#\2 \+ 1\] = function\((\w+)[^)]*\)\s+return pressCost\(\w+, \1\) \* \3)")));
    CHECK(output.find("return 1\n") != std::string::npos);
    CHECK(output.find("return 2\n") != std::string::npos);
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("A test an earlier one settles is dropped, and one NaN or a metamethod can turn stays", "[Decompiler][CheckPending][ImpliedTests]") {
    const auto source = R"LUA(local function gauge(level, reserve)
    if level > 80 then
        if level > 25 then
            return "full"
        end
        return "never"
    end
    if level > 90 then
        return "over"
    end
    if level <= 80 then
        return level < reserve and "low" or "ok"
    end
    return "nan"
end
local function drain(n)
    local head, taken = 0, 0
    while head < n do
        head = head + 1
        taken = taken + head
        if not (head < n) then
            break
        end
    end
    return taken
end
local function zones(d)
    local out = "-"
    if d == 2 then
        out = out .. "two"
    end
    if d ~= 2 then
        out = out .. "other"
    end
    return out
end
local calls = 0
local P = { __lt = function(a, b) calls += 1 return a.v < b.v end }
local function less(a, b)
    local n = 0
    if a < b then
        n += 1
    end
    if not (a < b) then
        n += 2
    end
    return n
end
for _, v in { 85, 95, 80, 5, 0 / 0 } do
    print(gauge(v, 10), zones(v))
end
print(drain(4), drain(0), zones(2), less(setmetatable({ v = 1 }, P), setmetatable({ v = 2 }, P)), calls)
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR;
    for (const int level : {0, 1, 2}) {
        const auto output = DecompileWith(source, level, 1, flags);
        INFO(output);
        CHECK(output.find("never") == std::string::npos);
        CHECK(output.find("over") == std::string::npos);
        CHECK(output.find("nan") != std::string::npos);
        CHECK(output.find("break") == std::string::npos);
        CHECK(output.find("~= 2") == std::string::npos);
        CHECK(output.find("not (") != std::string::npos);
        CheckTraceWith(source, level, 1, flags);
    }
}

TEST_CASE("A value picked by an if chain right after its bare declaration moves into it", "[Decompiler][CheckPending]") {
    const auto source = R"LUA(local input = { 1, 12, -7, select("#", ...) }
local total = 0
for i, x in ipairs(input) do
    local value
    if x < -3 then
        value = -3
    elseif x > 7 then
        value = 7
    else
        value = x
    end
    local name
    if i == 2 then
        name = "second"
    else
        name = tostring(value)
    end
    total = total * 3 + value + #name
end
print(total)
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops;
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(!std::regex_search(output, std::regex(R"((?:local|const) (\w+)\n\s*\1 = )")));
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("A closure keeps the value it took from a register written again later", "[Decompiler][CheckPending][Captures]") {
    const auto source = R"LUA(local out = {}
local i = 0
repeat
    out[#out + 1] = function() return i end
    i += 1
until i >= 3
for _, f in out do
    print(f())
end
local x = 5
local g = function() return x end
x = 7
print(g(), x)
local function mk(n)
    local h = function() return n end
    n += 1
    return h, n
end
local h, n = mk(1)
print(h(), n)
)LUA";
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const Luau::CompileOptions options{1, 0};
    auto bytecode = Luau::compile(source, options);
    const std::string byReference{static_cast<char>(LOP_CAPTURE), static_cast<char>(LCT_REF)};
    int taken = 0;
    for (size_t at = bytecode.find(byReference); at != std::string::npos; at = bytecode.find(byReference, at + 4), ++taken)
        bytecode[at + 1] = static_cast<char>(LCT_VAL);
    REQUIRE(taken == 3);
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
}

TEST_CASE("An unrolled loop that returns early rolls back, and guards the source joined stay joined", "[Decompiler][CheckPending][LoopReroll]") {
    const auto source = R"LUA(local function full(b)
    for i = 1, 6 do
        if b[i] == "" then
            return false
        end
    end
    return true
end
local function first(b, w)
    for i = 0, 3 do
        if b[i + 1] == w then
            print("hit", i)
            return i * 2
        end
        if b[i + 1] == "stop" then
            return -1
        end
    end
    return nil
end
local function hand(b)
    if b[1] == "" or b[2] == "" or b[3] == "" then
        return false
    end
    return true
end
local g = { 1, 2, "stop", 4, 5, 6 }
print(full(g), full({ 1, "" }), hand(g), hand({ "" }))
print(first(g, 2), first(g, 9), first({}, 1))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops;
    const auto output = DecompileWith(source, 2, 1, flags);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(for \w+ = 1, 6 do\n\s*if \w+\[\w+\] == "" then\n\s*return false\n\s*end\n\s*end\n)")));
    CHECK(output.find("for i = 0, 3 do") != std::string::npos);
    CHECK(std::regex_search(output, std::regex(R"(if \w+\[1\] == "" or \w+\[2\] == "" or \w+\[3\] == "" then)")));
    CheckTraceWith(source, 2, 1, flags);
}

TEST_CASE("Parentheses around a call stay only where its function may not return one value", "[Decompiler][CheckPending]") {
    const auto source = R"LUA(local n = tonumber("7")
local function walk(b)
    local total = 0
    for i = 1, #b do
        total += b[i]
    end
    return total
end
local function through(x)
    return walk({ x, x })
end
local function part(x)
    if x > 3 then
        return x
    end
end
local function two(x)
    return x, x + 1
end
print((walk({ 1, n })))
print((through(n)))
print((part(1)))
print((two(n)))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    const auto output = DecompileWith(source, 1, 1, flags);
    INFO(output);
    CHECK(output.find("print(walk(") != std::string::npos);
    CHECK(output.find("print(through(") != std::string::npos);
    CHECK(output.find("print((part(") != std::string::npos);
    CHECK(output.find("print((two(") != std::string::npos);
    CheckTraceWith(source, 1, 1, flags);
}

TEST_CASE("The length of a list read through a copy settles its test, and a preset flag keeps its if", "[Decompiler][CheckPending][ImpliedTests]") {
    const auto source = R"LUA(local function plan(weight)
    local legs = { "north", "central", "harbor" }
    local route = legs
    if #route ~= 3 then
        print("dead length")
    end
    return route[weight]
end
local function grown(extra)
    local legs = { "a", "b", "c" }
    local route = legs
    legs[#legs + 1] = extra
    if #route ~= 3 then
        return "grew"
    end
    return "same"
end
local function live(n)
    local ok = true
    if n < 0 then
        ok = false
    end
    print(ok and "ok" or "negative")
    return ok
end
print(plan(2), grown("d"), grown(nil), live(1), live(-1), live(0 / 0))
)LUA";
    const auto flags = DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR;
    for (const int level : {0, 1}) {
        const auto output = DecompileWith(source, level, 1, flags);
        INFO(output);
        CHECK(output.find("dead length") == std::string::npos);
        CHECK(output.find("\"grew\"") != std::string::npos);
        CHECK(output.find("or false") == std::string::npos);
        CheckTraceWith(source, level, 1, flags);
    }
}

TEST_CASE("An unnamed closure updated in place ahead of a merge keeps its variable's name", "[Decompiler][CheckPending][Closures]") {
    const auto source = R"LUA(local base = setmetatable({}, {
    __sub = function(a, b) return type(a) .. type(b) end,
    __index = function(_, k) return "ix" .. tostring(k) end,
})
local op = function(p1)
    return p1
end
if select("#", ...) == 0 then
    op = base - op
else
    op = op or base
end
print(op)
local kept = function(p1)
    return p1
end
print(kept(3), kept(4))
)LUA";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            CheckTraceWith(source, optimization, debug);
            if (optimization == 0 && debug == 2) {
                const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
                INFO(output);
                CHECK(output.find("local op = function") != std::string::npos);
                CHECK(output.find("local kept = function") != std::string::npos);
            }
        }
}

TEST_CASE("The length of a number beside a folded default keeps the number", "[Decompiler][CheckPending][CFA]") {
    const auto source = R"LUA(local function f(p1)
    local a, b = (nil or 409), (#978)
    return a, b
end
print((pcall(f)))
print((pcall(function()
    local c, d = (nil or 409), (#978)
    print(c)
end)))
)LUA";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            CHECK(output.find("#978") != output.rfind("#978"));
            CheckTraceWith(source, optimization, debug);
        }
}

TEST_CASE("Closures an unoptimized loop builds are written as they are", "[Decompiler][CheckPending][Closures]") {
    const auto source = R"LUA(local seen = {}
for i = 1, 2 do
    local list = { function(x) return x end, [not i] = i }
    local function twice(x)
        return x * 2
    end
    seen[i] = { list[1], twice }
    print(list[1](i), twice(i), list[false])
end
print(seen[1][1] == seen[2][1], seen[1][2] == seen[2][2])
)LUA";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            CHECK(output.find("identity") == std::string::npos);
            CheckTraceWith(source, optimization, debug);
        }
}

TEST_CASE("With OptimizeIR, a power folds to the zero the VM gives", "[Decompiler][ConstantPropagation]") {
    const std::string source = R"LUA(
local function sign(x) return 1 / x < 0 and "negative" or "positive" end
local function run()
    local zero = 0
    zero = -zero
    local root = zero ^ 0.5
    local square, cube = zero ^ 2, zero ^ 3
    if 1 / root < 0 then print("root below") else print("root above") end
    if 1 / square < 0 then print("square below") else print("square above") end
    if 1 / cube < 0 then print("cube below") else print("cube above") end
    print(sign(root), sign(square), sign(cube))
end
local function endless()
    local big = 1 / 0
    local low = -big
    if big ^ big > 5 then print("big above") else print("big below") end
    if low ^ big > 5 then print("low above") else print("low below") end
    if big ^ low == 0 then print("big gone") else print("big left") end
    if 1 / (low ^ -3) < 0 then print("cube below") else print("cube above") end
    if low ^ 0.5 == big then print("a root") else print("no root") end
    if low ^ 3 == low then print("odd") else print("even") end
end
run()
endless()
)LUA";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug, DecompilerFlags::OptimizeIR);
}

TEST_CASE("With OptimizeIR, a function called in place stays when a store in it raises", "[Decompiler][DeadArmPruner][Semantics]") {
    const auto body = GENERATE(
        "local t = {} t[nil] = 1", "local t = {} t[0 / 0] = 1", "local t = {} local k k = nil t[k] = 1", "local s = 'a' s.x = 1", "local n = 1 n.x = 1",
        "local t t.x = 1"
    );
    const auto source = std::string("local function run(x)\nlocal v = (function() ") + body +
                        " return 5 end)()\nreturn v + x\nend\nprint((pcall(run, 1)))\nfor i = 1, 2 do print(i, (pcall(run, i))) end";
    for (const int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 1, DecompilerFlags::OptimizeIR);
    const auto dead = DecompileWith(
        "local function run(x)\nlocal v = (function() local t = {} t.x = 1 t[2] = 3 return 5 end)()\nreturn v + x\nend\nprint(run(1))", 1, 1,
        DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR
    );
    INFO(dead);
    CHECK(dead.find("function()") == std::string::npos);
}

TEST_CASE("With OptimizeIR, a value read back past a later local of the same register is the earlier one", "[Decompiler][DeadArmPruner][Semantics]") {
    const auto source = GENERATE(
        as<std::string>{},
        R"LUA(
local function pick(p, q)
    local x = p(q)
    local y = nil
    repeat y, x = x, y break until y == 1
    if y then return y and 1 or 2 end
    return x, y
end
print(pick(tostring, 1), pick(rawlen, "a"), (pick(function() return false end)))
)LUA",
        R"LUA(
local function pick(p, q)
    local x = p(q)
    local kept = x
    if q then
        local y = false
        local held = kept
        do local x = y kept = x end
        if held then return held and "set" or "unset" end
        return kept, x
    end
    return kept
end
print(pick(tostring, 1), pick(tostring), pick(function() return false end, 1))
)LUA"
    );
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug, DecompilerFlags::OptimizeIR);
}

TEST_CASE("A value a constructor's entry needs worked out first leaves the constructor whole", "[Decompiler][Tables]") {
    const auto [body, entries] = GENERATE(
        table<std::string, std::string>({
            {"return { g(1), (function() local on = f(state) return icon('heart', on) end)(), 5 }", ", 5 }"},
            {"return {\n g(1),\n (function()\n local on = f(state)\n return icon('heart', on)\n end)(),\n 5\n }", ", 5 }"},
            {"return { a = g(1), b = (function() local on = f(state) return icon('heart', on) end)(), c = g(5) }", "c = g(5)"},
            {"return { a = 1, b = (function() local on, off = f(state), f(2) return icon(on, off) end)(), c = 5 }", ", c = 5 }"},
            {"return { g(1), g(2), (function() local on = f(state) local off = f(1) return icon(on, off) end)(), g(3) }", ", g(3) }"},
        })
    );
    const std::string source = "local g, f\nfunction g(x) print('g', x) return x end\nfunction f(x) print('f', x) icon = function(...) print('icon', ...) return ... end "
                               "return x end\nlocal function make(state) " +
                               body + " end\nfor k, v in make(7) do print(k, v) end";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
    const auto output = DecompileWith("return function(state) " + body + " end", 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(entries) != std::string::npos);
    CHECK(output.find("{}") == std::string::npos);
}

TEST_CASE("A table filled by its own stores around a branch keeps them", "[Decompiler][Tables]") {
    const auto body = GENERATE(
        "local t = {} local v = g(1) t[1] = v if q then v = f(p) end t[2] = v return t", "local t = {} t[1] = g(1) if q then h(t) end t[2] = 4 return t",
        "local t = {} t[1] = g(1) if q then return p end t[2] = 4 return t"
    );
    const std::string program = std::string("local function make(p, q) ") + body + " end";
    const std::string source = "local function g(x) print('g', x) return x end local function f(x) print('f', x) return x end local function h(t) print('h', #t) t[2] = 9 end\n" +
                               program + "\nfor _, q in { true, false } do local t = make({ 3 }, q) print(#t, t[1], t[2]) end";
    for (const int optimization : {0, 1, 2}) {
        CheckTraceWith(source, optimization, 1);
        const auto output = DecompileWith("return function(p, q) " + std::string(body) + " end", optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("= {}") != std::string::npos);
    }
}

TEST_CASE("A constructor with its names in brackets or numbered keys comes back whole", "[Decompiler][Tables]") {
    const auto source = GENERATE(
        as<std::string>{},
        R"LUA(
local function show(name, t) print(name) for k, v in t do print(k, type(v)) if type(v) == "table" then show(k, v) end end return t end
show("tab", {
    ["Args"] = { ["Text"] = 1, ["Hide"] = 2 },
    ["Events"] = {
        ["clicked"] = show("inner", { 1 }),
        ["selected"] = { ["Init"] = function() end, ["Get"] = function(q) return q.last end },
        ["closed"] = { ["Init"] = function() end, ["Get"] = function(q) return q.first end },
    },
    ["Generate"] = function(q) return q end,
})
)LUA",
        R"LUA(
local slots = {
    [1] = "head", [2] = "neck", [3] = "arm", [5] = "chest", [6] = "waist", [7] = "legs",
    [8] = "feet", [9] = "wrist", [11] = "finger", [12] = "finger",
    [13] = "ring", [14] = "ring", [15] = "back",
}
for slot = 1, 15 do print(slot, slots[slot]) end
)LUA",
        R"LUA(
local events = { on = "on", off = "off" }
local function make(p, create)
    return create("button", {
        a = 1, b = p.x, c = if p.off then 0.75 else 0,
        [events.on] = p.y,
        [events.off] = function() return p end,
    })
end
for k, v in make({ x = 1, y = 2 }, function(name, t) print(name, t.off().x) t.off = nil return t end) do print(k, v) end
)LUA"
    );
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            CHECK(output.find("{}") == std::string::npos);
            CHECK(output.find("= \"finger\"\n    end") == std::string::npos);
            CheckTraceWith(source, optimization, debug);
        }
}

TEST_CASE("A table its own statements fill stays filled by them", "[Decompiler][Tables]") {
    const auto body = GENERATE(
        "local t = {} t.a = f(p) t.b = function() return p end return t", "local t = {} t.a = f(p) t.b = function() return p end p.x = t return p.x",
        "local t = {} t.a = f(p) t.b = p f(t) return t", "local t = {} function t.a() end function t.b() end t[5] = p t[6] = 2 return t",
        "local t = {}\nfor i = 1, 3 do\nt[i] = p\nend\nreturn t"
    );
    const std::string program = std::string("function(p) ") + body + " end";
    for (const int optimization : {0, 1, 2}) {
        const auto output = DecompileWith("return " + program, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("= {}") != std::string::npos);
        CheckTraceWith("local function f(x) print(type(x)) return x end\nfor k, v in (" + program + ")({ x = 1 }) do print(k, type(v)) end", optimization, 1);
    }
}

TEST_CASE("A default chosen by a test that calls is part of one expression", "[Decompiler][Conditions]") {
    const auto [body, wanted] = GENERATE(
        table<std::string, std::string>({
            {"local s = g(p) or (if h(q) then 1 else 2) return s, s", "or (if h("},
            {"local s = g(p) or (q and h(q)) and true or false return s, s", " and h("},
            {"return f({ a = g(q), b = g(p) or (if q and h(q) then 'x' else 'y') })", " and h("},
            {"local s = 0 f(s) s = if h(q) then g(p) else 2 return s, s", "if h("},
        })
    );
    const std::string prelude = "local function g(x) print('g', x) return x end\nlocal function h(x) print('h', x) return x == 3 end\n"
                                "local function f(x) print('f', type(x)) return x end\n";
    const std::string made = "local function make(p, q) " + body + " end\n";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(prelude + made + "for _, p in { false, 7 } do for q = 2, 3 do print(make(p, q)) end end", optimization, debug);
    const auto output = DecompileWith("local g, h, f = ...\n" + made + "return make", 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(wanted) != std::string::npos);
    CHECK(output.find("else\n") == std::string::npos);
}

TEST_CASE("Arms written over several lines stay statements when they call", "[Decompiler][Conditions]") {
    const std::string source = R"LUA(
local g, h = ...
local function make(p, q)
    local s = g(p)
    if not s then
        if h(q) then
            s = g(q)
        else
            s = 2
        end
    end
    return s, s
end
return make
)LUA";
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("else\n") != std::string::npos);
}

TEST_CASE("A helper that chooses is called again wherever its result goes, without line info too", "[Decompiler][Inline]") {
    const auto use = GENERATE("p.x = num(p.y) p.z = num(q)", "print(num(p.y), num(q))", "if num(p.y) > num(q) then print(q) end", "return num(p.y) + num(q)");
    const std::string source = std::string("local type = type\nlocal function num(x)\n    return if type(x) == 'number' then x else 0\nend\n") +
                               "local function run(p, q)\n    " + use + "\nend\nreturn { run, num }";
    for (const int debug : {0, 1, 2}) {
        const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(lifting_semantics_test::CountOccurrences(output, "== \"number\"") == 1);
    }
}

TEST_CASE("Code that chooses otherwise than the helper stays as it is", "[Decompiler][Inline]") {
    const std::string source = R"LUA(
local type = type
local function num(x)
    return if type(x) == "number" then x else 0
end
return function(p)
    p.x = if type(p.y) == "number" then p.y else 0
    local z = p.z
    p.z = if type(z) == "number" then z else 1
end, num
)LUA";
    const auto output = DecompileWith(source, 2, 0, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(lifting_semantics_test::CountOccurrences(output, "== \"number\"") == 3);
}

TEST_CASE("A call leaves out what the helper puts in by itself", "[Decompiler][Inline]") {
    const auto chosen = GENERATE("if solid == nil then true else solid", "solid == nil or solid");
    const std::string source = std::string("local function part(parent, size, solid)\n    local p = Instance.new('Part')\n    p.CanCollide = ") + chosen +
                               "\n    p.Size = size\n    p.Parent = parent\n    return p\nend\n" +
                               "return function(m)\n    local a = part(m, 4)\n    part(a, 6, false)\n    part(a, 7, m.solid)\n    return a\nend";
    for (const int debug : {0, 1, 2}) {
        const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(output.find(", 4)") != std::string::npos);
        CHECK(output.find(", 6, false)") != std::string::npos);
        CHECK(output.find(", 7, ") != std::string::npos);
    }
}

TEST_CASE("A literal the helper has no default for stays in the call", "[Decompiler][Inline]") {
    const std::string source = R"LUA(
local function part(parent, size, solid)
    local p = Instance.new("Part")
    p.CanCollide = solid
    p.Size = size
    p.Shown = if solid then 1 else 2
    p.Parent = parent
    return p
end
return function(m)
    return part(m, 4, true)
end
)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(output.find("4, true)") != std::string::npos);
}

TEST_CASE("A return shared with the function's end leaves no empty arm", "[Decompiler][Conditions]") {
    const std::string source = R"LUA(
local M = {}
function M.pick(e)
    return if type(e.stage) == "number" then e.stage else 1
end
function M.apply(q, e)
    local out =
        { changed = false, done = false }
    if e.progress < M.required(q) then
        return out
    end
    e.progress = 0
    if e.stage >= #q.stages then
        out.done = true
    else
    end
    return out
end
return M
)LUA";
    for (const int debug : {0, 1, 2}) {
        const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(output.find("then\n    else") == std::string::npos);
    }
}

TEST_CASE("Only text over several lines is written in brackets", "[Decompiler][SourceGen]") {
    const std::string source = R"LUA(
print("one\n", "one\ntwo\n", "([^\n]*)\n", "a\nb]]\nc\nd\ne\n", "a\nb\nc\nd\ne]")
print("\none\ntwo\nthree\nfour\n", "one\ntwo\nthree\nfour\n", "\n\none\n\n\n")
)LUA";
    CheckTraceWith(source, 1, 1);
    const auto output = DecompileWith(source, 1, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(R"(print("one\n", "one\ntwo\n", "([^\n]*)\n", "a\nb]]\nc\nd\ne\n", "a\nb\nc\nd\ne]"))") != std::string::npos);
    CHECK(output.find("print([[\n\none\ntwo\nthree\nfour\n]], [[one\ntwo\nthree\nfour\n]], ") != std::string::npos);
}

TEST_CASE("A local whose nested arms all call is declared", "[Decompiler][Conditions]") {
    const auto use = GENERATE("if not reset then g(label) end", "g(label)", "for i = 1, 2 do if h == i then g(label) end end");
    const std::string source = std::string(R"LUA(
local function f(x) print("f", x) return x end
local function g(x) print("g", x) end
local function render(v, h, reset)
    local label =
        if not v then
            if h == 0 then
                f(1)
            else
                f(2)
        else
            if h == 0 then
                f(3)
            else
                f(4)
    )LUA") + use +
                               "\n    return h\nend\nfor _, v in { true, false } do for h = 0, 1 do render(v, h, v) render(v, h, not v) end end\nprint(label)";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            if (debug == 2)
                CHECK((output.find("local label") != std::string::npos || output.find("const label") != std::string::npos));
            CheckTraceWith(source, optimization, debug);
        }
}

TEST_CASE("An argument of a helper with typed parameters is no local", "[Decompiler][Inline]") {
    const auto [attribute, optimization] = GENERATE(table<std::string, int>({{"", 2}, {"--!native\n", 0}, {"--!native\n", 1}}));
    const auto body = GENERATE(
        "return { mins = vec(buf, o), maxs = vec(buf, o + 12) }", "g(vec(buf, o), vec(buf, o + 12))", "local mins = vec(buf, o) local maxs = vec(buf, o + 12) return maxs, mins"
    );
    const std::string source = attribute + "local function vec(b: buffer, o: number)\n    return q(b, o, 1)\nend\nreturn function(buf: buffer, r)\n" +
                               "    return r(function(o)\n        " + body + "\n    end)\nend";
    for (const int debug : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(output.find(": buffer = ") == std::string::npos);
        CHECK(output.find(" + 12)") != std::string::npos);
    }
}

TEST_CASE("A typed local the caller reads itself stays one", "[Decompiler][Inline]") {
    const std::string source = R"LUA(--!native
local function vec(b: buffer, o: number)
    return q(b, o, 1)
end
return function(r, o)
    local data: buffer = r(o)
    g(data)
    local at: number = o + 12
    return vec(data, at), at
end
)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(output.find(": buffer = ") != std::string::npos);
    CHECK(output.find(": number = ") != std::string::npos);
}


TEST_CASE("A call worked out above a local that dies in it begins no list of locals", "[Decompiler][Locals]") {
    const auto [source, listed] = GENERATE(table<std::string, bool>(
        {{"local a = game.a\nlocal b = game.b\nprint(a, a)\nlocal first = require(b.x)\nlocal second = {}\nsecond.k = first\nsecond.j = 1\nprint(second)\nreturn second", false},
         {"local a = game.a\nlocal b = game.b\nprint(a, a)\nlocal first = require(b.x)\nlocal second = require(game.y)\nreturn function() return first, second end", false},
         {"local a = game.a\nlocal b = game.b\nprint(a, a)\nlocal first = b:x(1)\nlocal second = first.k\nreturn function() return first, second end", false},
         {"local first, second = require(game.x), {}\nsecond.k = first\nprint(second)\nreturn second", true},
         {"local a = game.a\nlocal b = game.b\nprint(a, a)\nlocal first, second = require(b.x), require(game.y)\nreturn function() return first, second end", true},
         {"local function trim(s) return (s:gsub('^%s+', '')) end\nlocal first, second = trim(game.x or ''), trim(game.y or '')\nreturn function() return first, second end", true}}
    ));
    for (const int optimization : {1, 2}) {
        const auto output = DecompileWith(source, optimization, 0, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(std::regex_search(output, std::regex(R"((local|const) \w+(: \w+)?, \w+(: \w+)? = )")) == listed);
    }
}

TEST_CASE("A field given twice is stored after the constructor", "[Decompiler][Tables]") {
    const auto [source, stored] = GENERATE(table<std::string, std::string>(
        {{"local t = { a = c }\n    t.a = 7\n    return t", ".a = 7"},
         {"local t = { n = 0, m = c }\n    t.n = g\n    g(t)\n    return t", ".n = "},
         {"local t = { b = nil }\n    t.b = 5\n    return t", ".b = 5"},
         {"local t = { n = 0, c, g }\n    t.n = c\n    return t", ".n = "},
         {"local t = { a = c, b = g }\n    g(1)\n    return t", ""},
         {"local t = {}\n    t.a = c\n    t.b = 7\n    return t", ""}}
    ));
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 2}) {
            const auto output = DecompileWith("return function(c, g)\n    " + source + "\nend", optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            if (!stored.empty())
                CHECK(output.find(stored) != std::string::npos);
            else
                CHECK(std::regex_search(output, std::regex(R"(a = \w+[\s\S]*b("\])? = \w+)")));
        }
}

TEST_CASE("A power of numbers in registers is written as the source had it", "[Decompiler][Math]") {
    const std::string power = GENERATE("1.3 ^ 3", "(-0) ^ 0.5", "1.1 ^ 2");
    const auto output = DecompileWith("return function(x)\n    return " + power + ", x ^ 3\nend", 0, 0, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(power) != std::string::npos);
    CHECK(output.find(" ^ 3\n") != std::string::npos);
}

TEST_CASE("A number compared with itself becomes a boolean", "[Decompiler][Types]") {
    const std::string test = GENERATE("x == 1", "x > 5", "x ~= 1");
    for (const int optimization : {0, 1, 2}) {
        const auto output = DecompileWith("local x = 10\nf(function() return x end)\nx = " + test + "\nprint(x)", optimization, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::InferTypes);
        INFO(output);
        CHECK(output.find(": number") == std::string::npos);
    }
}


TEST_CASE("A returned local that chooses its value stays one choice", "[Decompiler][Conditions]") {
    const auto [source, whole] = GENERATE(table<std::string, bool>(
        {{"local s = n > 0 and \"pos\" or \"neg\"\n    return s", true},
         {"local s = if n > 0 then \"pos\" else \"neg\"\n    return s", true},
         {"local s = n > 0 and \"pos\" or n < 0 and \"low\" or \"neg\"\n    return s", true},
         {"if n > 0 then\n        return \"pos\"\n    end\n    local s = \"neg\"\n    return s", false}}
    ));
    for (const int optimization : {0, 1, 2})
        for (const int debug : {1, 2}) {
            const auto output = DecompileWith("return function(n)\n    " + source + "\nend", optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            CHECK((output.find("return \"pos\"") == std::string::npos) == whole);
        }
}

TEST_CASE("Two tables made alike are no loop", "[Decompiler][Reroll]") {
    const auto output = DecompileWith("return function()\n    local a, b = { v = 2 }, { v = 1 }\n    return a.v, b.v\nend", 2, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops);
    INFO(output);
    CHECK(output.find("for ") == std::string::npos);
}

TEST_CASE("A value chosen in a repeat loop goes straight to its variable", "[Decompiler][Conditions]") {
    const std::string value = GENERATE("a and v or b", "a and b or v", "a and v");
    const std::string until = GENERATE("v == 3", "g()");
    for (const int debug : {0, 1, 2}) {
        const std::string source = "return function(a, b, g)\n    local v = 1\n    repeat\n        v = " + value + "\n        g(v)\n    until " + until + "\n    return v\nend";
        const auto output = DecompileWith(source, 1, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("const ") == std::string::npos);
        CHECK(lifting_semantics_test::CountOccurrences(output, "local ") == 1);
    }
}

TEST_CASE("A temporary the until test reads stays in the loop", "[Decompiler][Conditions]") {
    const std::string source = "local n = 0\nlocal function g(x) n += 1 print(x) return n end\nrepeat\n    local y = g(n)\n    local z = y and y + 1 or 0\n    g(z)\nuntil y > 3 and z > 4";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A test that breaks out behind another arm is a guard", "[Decompiler][Conditions]") {
    const auto output = DecompileWith(
        "return function(h, k, a, m)\n    while true do\n        if h() then\n            a()\n            continue\n        end\n        if k() then\n            break\n        end\n        m()\n    end\nend",
        GENERATE(0, 1, 2), GENERATE(0, 1, 2), DecompilerFlags::OmitFissionComments
    );
    INFO(output);
    CHECK(output.find("if not ") == std::string::npos);
    CHECK(std::regex_search(output, std::regex(R"(then\s+break\s+end)")));
}

TEST_CASE("A call among a constructor's entries needs no parentheses", "[Decompiler][Tables]") {
    const auto [table_, bare] = GENERATE(table<std::string, bool>(
        {{"{ f(2), n = 1 }", true}, {"{ n = 1, f(2), m = x }", true}, {"{ f(2), x, n = 1 }", true}, {"{ x, (f(2)) }", false}, {"{ n = 1, (f(2)) }", false}}
    ));
    for (const int optimization : {0, 1, 2}) {
        const auto output = DecompileWith("return function(f, x)\n    return " + table_ + "\nend", optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK((output.find("(2))") == std::string::npos) == bare);
    }
}

TEST_CASE("A list of returned values keeps the choice in it", "[Decompiler][Conditions]") {
    const std::string values = GENERATE("g(x), x or g(2)", "x.a, x and g(1) or g(2)", "g(1), if x then g(2) else 3");
    for (const int optimization : {1, 2}) {
        const auto output = DecompileWith("return function(g, x)\n    return " + values + "\nend", optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("const ") == std::string::npos);
        const auto apart = DecompileWith("return function(g, x)\n    local a = g(x)\n    local b = x or g(2)\n    return a, b\nend", optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(apart);
        CHECK(lifting_semantics_test::CountOccurrences(apart, "const ") == 2);
    }
}

TEST_CASE("One return behind an if and its else is written once", "[Decompiler][Conditions]") {
    const auto [arms, once] = GENERATE(table<std::string, bool>(
        {{"if c then y = 1 else y = 2 end return x, y", true},
         {"if c then y = 1 elseif x then y = 2 else y = x end return y, x", true},
         {"if c then y = 1 x = 2 else y = 2 end return x, y", false},
         {"if c then y = 1 return x, y end g(x) y = 2 return x, y", true},
         {"if c then y = 1 return x, y end y = 2 return y, x", false}}
    ));
    for (const int optimization : {1, 2}) {
        const auto output = DecompileWith("return function(c, g)\n    local x = g()\n    local y\n    " + arms + "\nend", optimization, 0, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(lifting_semantics_test::CountOccurrences(output, "return ") == (once ? 2 : 3));
    }
}

TEST_CASE("An inlined call whose value is an argument stays one without line info", "[Decompiler][Inline]") {
    const std::string source = "local n = 0\nlocal function f() n += 1 return n end\nreturn function(x)\n    " + std::string(GENERATE("P(f(), x)", "return P(x, f())", "local y = f() P(y, x) return y")) + "\nend";
    const auto output = DecompileWith(source, 2, 0, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(output.find("= P\n") == std::string::npos);
    CHECK(output.find("_0()\n    P(") == std::string::npos);
}


TEST_CASE("An unrolled loop with a way out is a loop again", "[Decompiler][Reroll]") {
    const std::string loop = GENERATE(
        "for i = 1, 2 do\n        last = a[i]\n        if last == nil then\n            break\n        end\n    end",
        "for i = 1, 3 do\n        if a[i] == x then\n            last = i\n            break\n        end\n    end",
        "for i = 1, 3 do\n        local v = a[i]\n        if v == x then\n            break\n        end\n        last = v\n    end",
        "for i = 2, 8, 2 do\n        print(i)\n        if a[i] then\n            print(a[i])\n            break\n        end\n        last = i\n    end"
    );
    const std::string function = "local function f(a, x)\n    local last\n    " + loop + "\n    return last\nend\n";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(function + "return f", 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops);
        INFO(output);
        CHECK(output.find("for i = ") != std::string::npos);
        CHECK(lifting_semantics_test::CountOccurrences(output, "if ") == lifting_semantics_test::CountOccurrences(loop, "if "));
    }
    const std::string source = function + "print(f({ 1, 2, 3, 4 }, 2))\nprint(f({}, 1))\nprint(f({ 1, 2 }))\nprint(f({ nil, 4, 7 }, 7))";
    for (const int debug : {0, 1, 2})
        CheckTraceWith(source, 2, debug);
}

TEST_CASE("An unrolled loop whose last test joins its way out runs the same", "[Decompiler][Reroll]") {
    const std::string source = "local function f(a, x)\n    local last\n    for i = 1, 3 do\n        if a[i] then\n            break\n        end\n        if x then\n            last = i\n        end\n    end\n    return last\nend\n"
                               "print(f({}, true))\nprint(f({}, false))\nprint(f({ nil, nil, 1 }, true))\nprint(f({ 1 }, true))";
    for (const int debug : {0, 1, 2})
        CheckTraceWith(source, 2, debug);
}

TEST_CASE("A generic loop that only leaves for a return keeps its body in place", "[Decompiler][Loop]") {
    const std::string tail = GENERATE("return n, list", "return", "return n");
    const auto output = DecompileWith("return function(list, n)\n    n += 1\n    for _, value in pairs(list) do\n        break\n    end\n    " + tail + "\nend", 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("function(list, n") != std::string::npos);
    CHECK(output.find("for _, value in pairs(list) do") != std::string::npos);
}

TEST_CASE("A function that is a loop's own test stays in it", "[Decompiler][Loop]") {
    const std::string leave = GENERATE("", "    if k() then\n        break\n    end\n");
    const std::string test = GENERATE("function(p)\n    p()\nend", "not function(p)\n    p()\nend");
    for (const int optimization : {1, 2}) {
        const auto output = DecompileWith("repeat\n    h(1)\n" + leave + "until " + test + "\nreturn 1", optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find((leave.empty() ? "until " : "until k() or ") + test.substr(0, test.find('('))) != std::string::npos);
    }
    const auto named = DecompileWith("repeat\n    local f = function(p)\n        p()\n    end\n    h(f)\nuntil f(1)\nreturn 1", 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(named);
    CHECK(named.find("until f(1)") != std::string::npos);
}

TEST_CASE("A value read ahead of a call that changes its variable stays ahead", "[Decompiler][Pruner]") {
    const std::string first = GENERATE("(function() return n end)()", "(if true then n else 0)", "(true and n)", "(function() local a = 1 return n end)()");
    const std::string rest = GENERATE(" - (function() n = n + 9 return n end)()", " < (function() n = n + 9 return n end)()", " .. (function() n = n + 9 return n end)()", " + (n + 1)");
    const std::string source = "local function run(n)\n    print(" + first + rest + ")\n    return n, function() n += 1 return n end\nend\nprint((run(1)))\nprint((run(4)))";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1})
            CheckTraceWith(source, optimization, debug, DecompilerFlags::OptimizeIR);
}

TEST_CASE("A captured choice keeps its value into the loop that shares it", "[Decompiler][Captures]") {
    const std::string first = GENERATE("n % 2 == 1 and 1 - g or g + g", "if n > 2 then g else -g", "n - g");
    const std::string leave = GENERATE("a = a + a", "a = 3", "print(a)");
    const std::string source = "local later = {}\nlocal function run(n, g)\n    local a = " + first +
                               "\n    while true do\n        if n >= g then\n            print('out')\n            break\n        end\n"
                               "        later[1] = function(v) a = a + v return a end\n        if n >= 5 then\n            " +
                               leave + "\n            break\n        end\n        n += 1\n    end\n    return n, a\nend\n"
                               "print(run(3, 1))\nprint(run(3, 9))\nprint(later[1](2))\nprint(run(4, 5))";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Code a loop's end runs through is kept once a state machine is threaded", "[Decompiler][Dispatch]") {
    const std::string source = R"LUA(
local fuel = 9
local function h(a) print("h", a) end
local function run(n, go)
    for _, value in { 4, 7, n } do
        local s = 223
        repeat
            if s == 129 then
                print(value) s = 42
            elseif s == 223 then
                n += (h(value) or 3) s = 7
            else
                fuel -= 1
                if fuel > 0 and go then s += 216 else s = 42 end
            end
        until s == 42
    end
    return n
end
print(run(1), run(2, nil), run(3, true))
)LUA";
    for (const int optimization : {0, 1, 2})
        for (const auto flags : {static_cast<DecompilerFlags>(0), DecompilerFlags::OptimizeIR})
            CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("A value set around a state machine is read behind the loop", "[Decompiler][Dispatch]") {
    const std::string source = R"LUA(
local fuel, log = 4, {}
local function run(n, w)
    local v1 = n - 5
    for _, v in { 4, 7, n } do
        while true do
            v1 = #log % 997
            if fuel < 0 then
                break
            end
            local s = 209
            repeat
                if s == 12 then
                    if n > #log then s = 59 end
                elseif s == 209 then
                    s = 278
                elseif s == 170 then
                    if fuel > 0 and (v > #log or w) then s = 368 else s = 59 end
                elseif s == 59 then
                    s = 76
                elseif s == 368 then
                    fuel -= 1
                    if fuel > 0 then s = 209 else s = 278 end
                else
                    fuel -= 1
                    if fuel > 0 and n ~= #log then s += -69 else s += -108 end
                    if s == 209 and fuel < 3 then s = 12 end
                end
            until s == 76
        end
    end
    return n, v1
end
print(run(1, false))
)LUA";
    for (const int optimization : {0, 1, 2})
        for (const auto flags : {static_cast<DecompilerFlags>(0), DecompilerFlags::OptimizeIR})
            CheckTraceWith(source, optimization, 1, flags);
}

TEST_CASE("Tests written out one by one are no loop", "[Decompiler][Reroll]") {
    const auto output = DecompileWith(
        "return function(a, x)\n    local r\n    if x == 1 then\n        r = 1\n    elseif x == 2 then\n        r = 2\n    elseif x == 3 then\n        r = 3\n    end\n    print(a[r])\n    if a[1] then\n        if a[2] then\n            x = 1\n        end\n    end\n    return r, x\nend",
        2, GENERATE(0, 1, 2), DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops
    );
    INFO(output);
    CHECK(output.find("for ") == std::string::npos);
}

TEST_CASE("A deep nest of tests on one line stays statements", "[Decompiler][Conditions]") {
    const int tests = GENERATE(3, 30, 640);
    std::string nest = "r = 0";
    for (int test = 0; test < tests; ++test)
        nest = "if x > " + std::to_string(test) + " then " + nest + " else r = " + std::to_string(test) + " end";
    const auto output = DecompileWith("local x = ...\nlocal r\n" + nest + "\nreturn r", 1, 1, DecompilerFlags::OmitFissionComments);
    CHECK(output.find("failed") == std::string::npos);
    if (tests > 3)
        CHECK(output.find("= if ") == std::string::npos);
}


TEST_CASE("An unrolled loop that returns stays a loop at the end of another", "[Decompiler][Reroll]") {
    const std::string leaves = GENERATE("return n", "return i, c", "print(c)\n                return c");
    const std::string source = "local function f(n)\n    local c = 0\n    for i = 1, n do\n        for j = 1, 3 do\n            c = c + 1\n            if c > n then\n                " +
                               leaves + "\n            end\n        end\n    end\n    return -c\nend\n";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source + "return f", 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops);
        INFO(output);
        CHECK(lifting_semantics_test::CountOccurrences(output, "for ") == 2);
        CHECK(lifting_semantics_test::CountOccurrences(output, "if ") == 1);
        CheckTraceWith(source + "print(f(1))\nprint(f(4))\nprint(f(0))", 2, debug);
    }
}

TEST_CASE("Tests that return one after another keep their arms", "[Decompiler][Reroll]") {
    const auto output = DecompileWith("return function(a, b)\n    for i = 1, a do\n        if a > i then return a end\n        if b > i then\n            return b\n        else\n            b += 1\n            if b > a then return i end\n        end\n    end\nend",
                                      2, GENERATE(1, 2), DecompilerFlags::OmitFissionComments | DecompilerFlags::RerollLoops);
    INFO(output);
    CHECK(lifting_semantics_test::CountOccurrences(output, "for ") == 1);
    CHECK(lifting_semantics_test::CountOccurrences(output, "if ") == 3);
}

TEST_CASE("An inlined helper that only sets the caller's local is a call again", "[Decompiler][Inline]") {
    const auto [helper, call] = GENERATE(table<std::string, std::string>(
        {{"local function f()\n    x = 1\n    return 1\nend", "P(f())"},
         {"local function f()\n    x = true\nend", "f()"},
         {"local function f(a)\n    x = a\nend", "f(5)"},
         {"local function f(a)\n    x = a\nend", "f(y)"},
         {"local function f(a)\n    x = a\n    y = 2\nend", "f(P())"},
         {"local function f(a, b)\n    y = b\n    x = a\n    return b\nend", "P(f(7, x))"}}
    ));
    const std::string source = "local x, y = 0, 1\n" + helper + "\nP(x)\n" + call + "\nP(x, y)";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(lifting_semantics_test::CountOccurrences(output, "f(") == 2);
    }
    for (const int debug : {0, 1, 2})
        CheckTraceWith("local function P(...) print(...) return ... end\n" + source, 2, debug);
}

TEST_CASE("A store the caller makes itself is no inlined helper", "[Decompiler][Inline]") {
    const auto output = DecompileWith("local x = 0\nlocal function f()\n    x = 1\nend\nP(x, f)\nx = 1\nP(x)", 2, GENERATE(0, 1, 2),
                                      DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(output.find("f()\nP(") == std::string::npos);
    CHECK(lifting_semantics_test::CountOccurrences(output, " = 1\n") == 2);
}

TEST_CASE("An inlined call given the result of another stays inside it", "[Decompiler][Inline]") {
    const std::string use = GENERATE("P(g(f(), a))", "return g(f(), a)", "P(1, g(f(), a), a)", "local z = g(f(), a)\nP(z, z)");
    const std::string source = "local a = 1\nlocal function f()\n    a = a + 1\n    return a\nend\nlocal function g(p, q)\n    return p + q\nend\n" + use;
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source, 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(output.find("g(f(), ") != std::string::npos);
    }
}

TEST_CASE("Two choices of one test in a list of returned values stay in it", "[Decompiler][Conditions]") {
    const std::string source = "return function(a, c, g)\n    local big = #a > 3\n    return\n        if big then c else g(c.x),\n        g(c.y),\n        if big then \"gold\" else c.id\nend";
    for (const int optimization : {1, 2}) {
        const auto output = DecompileWith(source, optimization, GENERATE(1, 2), DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(lifting_semantics_test::CountOccurrences(output, "return ") == 2);
        CHECK(lifting_semantics_test::CountOccurrences(output, "const ") == 1);
    }
}


TEST_CASE("A table given functions by name stays in reach of them", "[Decompiler][Scopes]") {
    const std::string made = GENERATE("(function() return { [2] = a, a } end)()", "{ a, 1 }", "#{ 5 } * (function() q = 3 return 3 end)()");
    const std::string source = "local G = {}\nlocal function h() return 2 end\nG.f = function(...) return ... end\nlocal c = 4\nc = " + made +
                               "\nc = 7\nlocal v = h() + h()\nlocal function get() c += 1 return c, b end\nprint(v, get())";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            CHECK(output.find("do\n") == std::string::npos);
            CheckTraceWith(source, optimization, debug);
        }
}


TEST_CASE("A loop over an inlined helper's iterator calls the helper", "[Decompiler][Inline]") {
    const std::string argument = GENERATE("s", "#s", "s.n + 1", "#s, 2", "3");
    const std::string source = "local function iter(n, step)\n    local i = 0\n    return function()\n        i = i + (step or 1)\n        if i <= n then return i end\n    end\nend\n"
                               "local function use(s)\n    for k in iter(" + argument + ") do\n        print(k)\n    end\nend\n";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source + "return use", 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(std::regex_search(output, std::regex(R"(for \w+ in iter\()")));
    }
    if (argument != "s")
        CheckTraceWith(source + "use(setmetatable({ 1, 2, 3, n = 2 }, {}))", 2, GENERATE(0, 1, 2));
}

TEST_CASE("A function the until test calls keeps its name", "[Decompiler][Loops]") {
    const std::string source = "local v = 0\nrepeat\n    local t = v\n    local function f()\n        t = t + 1\n        return t\n    end\n    v = v + 2\nuntil f() > 5\nprint(v)";
    for (const int optimization : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("until (function") == std::string::npos);
        CheckTraceWith(source, optimization, 1);
    }
    const auto direct = DecompileWith("local v = 0\nrepeat\n    v += 1\nuntil (function() return v end)() > 5\nprint(v)", 1, 1, DecompilerFlags::OmitFissionComments);
    INFO(direct);
    CHECK(direct.find("until (function") != std::string::npos);
}

TEST_CASE("A local only written stays with its stores", "[Decompiler][Locals]") {
    const std::string source = "local a = f()\nlocal r\nif a > 0 then\n    g(a)\nelse\n    r = 5\nend\nreturn a";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
            INFO(output);
            CHECK(output.find(" = 5\n") != std::string::npos);
            CHECK(DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR).find(" = 5\n") == std::string::npos);
        }
    const auto alone = DecompileWith("local a = f()\nlocal r\nreturn a", 0, 1, DecompilerFlags::OmitFissionComments);
    INFO(alone);
    CHECK(alone.find("local ") == std::string::npos);
}

// `locals` values live to the end of a function that also hands `arguments` of them, picked and worked out, to one call and one list
static std::string CrowdedProgram(int locals, int arguments, int seed) {
    uint32_t state = static_cast<uint32_t>(seed) * 2654435761u + 1;
    const auto pick = [&](uint32_t below) {
        state = state * 1664525u + 1013904223u;
        return (state >> 8) % below;
    };
    const auto local = [&] { return "a" + std::to_string(pick(static_cast<uint32_t>(locals))); };
    const auto argument = [&]() -> std::string {
        switch (pick(5)) {
        case 0:
            return "(if " + local() + " > " + local() + " then " + local() + " else h(" + local() + "))";
        case 1:
            return "h(" + local() + ")";
        case 2:
            return "(" + local() + " > " + std::to_string(pick(50)) + " and " + local() + " or h(" + local() + "))";
        case 3:
            return local() + " + " + std::to_string(pick(9));
        default:
            return local();
        }
    };
    const auto listed = [&] {
        std::string list = argument();
        for (int at = 1; at < arguments; ++at)
            list += ", " + argument();
        return list;
    };
    std::string source = "local seen = 0\n"
                         "local function f(...)\n    local s = 0\n    for k = 1, select(\"#\", ...) do\n        s = (s * 3 + (select(k, ...))) % 1000003\n    end\n    return s\nend\n"
                         "local function h(x)\n    if x % 3 == 0 then\n        seen += 1\n        return x + 1\n    end\n    return x * 2\nend\n"
                         "local function g(n, t)\n";
    for (int at = 0; at < locals; ++at)
        source += "    local a" + std::to_string(at) + " = t[" + std::to_string(at % 7 + 1) + "] * " + std::to_string(at + 1) + " + n\n";
    source += "    if n > 0 then\n        seen = f(" + listed() + ")\n    end\n    local list = { " + listed() + " }\n    local s = f(table.unpack(list))\n";
    for (int at = 0; at < locals; ++at)
        source += "    s += a" + std::to_string(at) + "\n";
    return source + "    return s\nend\nprint(g(1, { 1, 2, 3, 4, 5, 6, 7 }))\nprint(g(-2, { 3, 1, 4, 1, 5, 9, 2 }))\nprint(seen)";
}

TEST_CASE("A long call among many live locals leaves room for its registers", "[Decompiler][Limits]") {
    const auto [locals, arguments] = GENERATE(std::pair{90, 120}, std::pair{60, 150}, std::pair{40, 180}, std::pair{100, 130});
    const std::string source = CrowdedProgram(locals, arguments, locals);
    for (const int optimization : {0, 2})
        CheckTraceWith(source, optimization, 0);
}

TEST_CASE("Few values stay locals however long the call", "[Decompiler][Limits]") {
    const auto output = DecompileWith(CrowdedProgram(12, 60, 3), 2, 1, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
    INFO(output);
    CHECK(output.find("spilled") == std::string::npos);
}

TEST_CASE("A helper call whose answer nobody takes is a call again", "[Decompiler][Inline]") {
    const std::string answer = GENERATE("tool.Parent == holder", "tool.Parent ~= holder", "tool.Parent == holder and tool.Ready", "true");
    const std::string source = "local function equip(player, tool)\n    local holder = player.Character\n    if not holder or holder.Health <= 0 then\n"
                               "        return false\n    end\n    tool.Parent = holder\n    return " + answer + "\nend\n"
                               "local function use(player, tool)\n    if player.Ready then\n        equip(player, tool)\n    end\n    print(player.Name, tool.Parent)\nend\n";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source + "return use, equip", 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(std::regex_search(output, std::regex(R"(then\s+equip\(\w+, \w+\)\s+end)")));
    }
    CheckTraceWith(source + "use({ Ready = true, Name = 'a', Character = { Health = 1 } }, {})\nuse({ Ready = true, Name = 'b' }, {})", 2, GENERATE(0, 1, 2));
}

TEST_CASE("A helper's own locals do not end the call it was inlined for", "[Decompiler][Inline]") {
    const std::string source = "local function array(n, f)\n    local r = {}\n    for i = 0, n - 1 do\n        r[i] = f(i)\n    end\n    return r\nend\n"
                               "local function put(t, make)\n    t.auto = array(3, make)\n    t.fast = array(4, make)\n    return { axis = array(2, function(i)\n        return make(i) + 1\n    end), t = t }\nend\n";
    for (const int debug : {1, 2}) {
        const auto output = DecompileWith(source + "return put", 2, debug, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline);
        INFO(output);
        CHECK(lifting_semantics_test::CountOccurrences(output, "array(") == 4);
        CHECK(output.find("array(0") == std::string::npos);
    }
    CheckTraceWith(source + "local made = put({}, function(i) return i * 2 end)\nprint(made.axis[1], made.t.auto[2], made.t.fast[3], made.t.fast[4])", 2, 2);
}

TEST_CASE("A captured choice is not declared again ahead of an endless loop", "[Decompiler][Scopes]") {
    const std::string start = GENERATE("(n % 2 == 1 and 1 - #later or #later + 7)", "n + 1", "if n > 2 then n else #later");
    const std::string source = "local later = {}\nlocal function run(n)\n    local total = " + start + "\n    n = 3\n    while true do\n        if n >= #later then\n"
                               "            print('out')\n            break\n        end\n        later[#later + 1] = function() return total end\n        if 5 <= n then\n"
                               "            local v = total\n            total = (total + v) % 997\n            local w = total + v\n            total = (total + w) % 997\n"
                               "            break\n        end\n    end\n    return n, total\nend\nfor k = 0, 5 do print(run(k)) end";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A discarded test does not hide a local of the discard name", "[Decompiler][OptimizeIR]") {
    const std::string test = GENERATE("5 == _ and 11 < 5", "_ == n and 1 > 2");
    const std::string source = "local t = { 5, 8, 2, sum = 0 }\nlocal log = {}\nlocal function run(n)\n    if n < 7 then\n        local _ = t.sum\n        if " + test +
                               " then\n            print('a')\n        else\n            if #log < _ then\n                print('b')\n            end\n            _ = _ + 5\n"
                               "            _ %= 997\n            print(_)\n        end\n    end\nend\n"
                               "for k = 0, 3 do\n    log[k] = k\n    t.sum += 1\n    run(k)\nend";
    for (const int optimization : {0, 1, 2})
        CheckTraceWith(source, optimization, 2, DecompilerFlags::OptimizeIR);
}

TEST_CASE("A parameter two functions capture keeps one name", "[Decompiler][Upvalues]") {
    const std::string source =
        "local log = {}\nlocal function run(n)\n    if #log == n and n >= n then\n        n = (if n < n then 1 * n else #log) % 997\n"
        "        if not (3 <= 5 and n == n) then\n            local state = 211\n            while state ~= 317 do\n                if state == 211 then\n"
        "                    state = 141\n                elseif state == 141 then\n                    if n ~= #log then\n                        state += -123\n"
        "                    end\n                elseif state == 18 then\n                    local function add(v)\n                        return n + v\n"
        "                    end\n                    if 10 <= n then\n                        state = 317\n                    end\n                end\n            end\n"
        "        else\n            n = n + 4\n            n += (function() return n end)()\n            return n, n\n        end\n        return n % 3, n\n    end\nend\n"
        "for k = 0, 3 do print(run(k)) end";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A choice that may be nil is still tested inside a threaded state machine", "[CFG][Dispatch]") {
    const std::string choice = GENERATE("if k ~= k then 3 else nil", "if k then 3 else nil", "if k then nil else 3", "if k then false else nil", "if k then 3 else 4");
    const std::string test = GENERATE("v ~= nil", "v", "v == 3");
    const std::string source = "local function run(n, k)\n    local v = " + choice + "\n    local state = 39\n    while state ~= 156 do\n        if state == 39 then\n"
                               "            n -= 1\n            state = 6\n        elseif state == 6 then\n            state = 125\n        elseif state == 74 then\n"
                               "            state = 156\n        else\n            if " + test + " then\n            else\n                n = 9\n            end\n"
                               "            state = 74\n        end\n    end\n    return n\nend\nprint(run(0), run(0, true), run(4, false))";
    for (const int optimization : {0, 1, 2})
        for (const auto flags : {DecompilerFlags{}, DecompilerFlags::OptimizeIR})
            CheckTraceWith(source, optimization, 0, flags);
}

TEST_CASE("Writes in arms beside each other leave the declaration outside", "[Decompiler][Scopes]") {
    const std::string source = "local function run(a, b)\n    local r\n    if a then\n        if b then\n            r = f(a)\n        else\n            r = g(b)\n        end\n"
                               "        print(r)\n    else\n        r = f(b)\n        if b then\n            r = g(r)\n        end\n    end\n    return r\nend\n"
                               "function f(x) return tostring(x) .. 'f' end\nfunction g(x) return tostring(x) .. 'g' end\n"
                               "print(run(true, true), run(true, false), run(false, true), run(false, false))";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("What a loop in one arm returns from is no join of both arms", "[Decompiler][Conditions]") {
    const std::string test = GENERATE("c1 or c3", "(c1 and c2) or c3", "c1");
    const std::string tail = GENERATE("    if c4 then\n        if c5 then\n            print('n')\n        else\n            return 7\n        end\n    end\n", "    if c4 then print('n') end\n",
                                      "    for k = 1, 2 do print(k) end\n");
    const std::string source = "local fuel = 1\nlocal function h(a, b)\n    if " + test +
                               " then\n        print(a)\n    else\n        while true do\n            fuel -= 1\n            if fuel < 0 then\n                local q\n"
                               "                while true do\n                    fuel -= 1\n                    if fuel < -3 then\n                        print(2)\n"
                               "                        q = nil or 1\n                        break\n                    end\n                end\n                return q or 3\n"
                               "            end\n        end\n    end\n" + tail + "    return b\nend\n"
                               "for mask = 0, 31 do\n    fuel = 1\n    c1, c2, c3 = mask % 2 == 1, mask % 4 > 1, mask % 8 > 3\n    c4, c5 = mask % 16 > 7, mask > 15\n"
                               "    print(h(mask, 5))\nend";
    for (const int optimization : {0, 1, 2}) {
        const auto output = DecompileWith(source, optimization, 1, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("could not decompile") == std::string::npos);
        CheckTraceWith(source, optimization, 1);
    }
}

TEST_CASE("A local opened on the way out does not hide the variable the loop tests", "[Decompiler][Loops]") {
    const std::string value = GENERATE("if n <= 2 then (fuel - n) else nil", "n > 1 and fuel or nil", "fuel + n");
    const std::string source = "local fuel = 5\nlocal function run(n)\n    local s = 123\n    while s ~= 105 do\n        if s == 63 then\n            return n + 6\n"
                               "        elseif s == 163 then\n            s += -100\n        else\n            fuel -= 1\n            if fuel > 0 then\n"
                               "            else\n                s += 40\n            end\n        end\n    end\n    local v = " + value +
                               "\n    while true do\n        if fuel < 0 or n <= n then\n            print('out', v or 1)\n            break\n        end\n"
                               "        return n, print(v or 1)\n    end\n    return n\nend\nfor k = 0, 3 do print(run(k)) end";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("What a loop variable's register held ahead of the loop is no captured value", "[Decompiler][Captures]") {
    const std::string list = GENERATE("f({ 7, 8 }, g(nil, false))", "f({ 7, 8 }, g(nil, 'x'))", "f({ 7, 8 }, g(1, 2, 3))");
    const std::string inner = GENERATE("repeat\n        b = function() return a, b end\n        n += 1\n    until n % 3 == 0\n",
                                       "while n % 3 ~= 0 do\n        b = function() return a, b end\n        n += 1\n    end\n",
                                       "repeat\n        local c = b\n        b = function() return b, c end\n        n += 1\n    until n % 3 == 0\n");
    const std::string source = "local n = 1\nlocal function f(t, ...) print(...) return ipairs(t) end\nlocal function g(...) print(...) return 5 end\nfor a, b in " + list +
                               " do\n    " + inner + "    print(a, type(b), type(b) == 'function' and select('#', b()))\n    n += 1\nend";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("Writes on one line stay apart where the first moves where the second stores", "[Decompiler][Assignments]") {
    const std::string body = GENERATE("n = push(n) + 2 log[#log + 1] = t.sum % 7", "n = push(n) + 2 log[t.at] = t.sum % 7", "n = swap(n) t[1] = 5",
                                      "n = swap(n) shared[1] = 5");
    const std::string source = "local log, t = {}, { sum = 5, at = 1 }\nshared = t\nlocal function push(a)\n    log[#log + 1] = a\n    t.at += 1\n    return 3\nend\n"
                               "local function swap(a)\n    t = { sum = a, at = 1 }\n    shared = t\n    return a + 1\nend\nlocal function run(n)\n    " + body +
                               "\n    return n\nend\nfor k = 1, 3 do print(run(k), #log, log[1], log[2], t[1], shared[1], shared == t) end";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A list whose places no call can move stays one statement", "[Decompiler][Assignments]") {
    const std::string source = "local function run(n, box)\n    n, box.at = f(n), 6\n    return n\nend\nreturn run";
    const auto output = DecompileWith(source, 1, 2, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("n, box.at = f(n), 6") != std::string::npos);
}

TEST_CASE("A shared variable keeps its register's later values out of its name", "[Decompiler][Captures]") {
    const std::string last = GENERATE("n, (keep(n) or 1)", "(keep(n) or 1), n", "n, n, (keep(n) or 1)", "keep(n)");
    const std::string source = "local log, later, t = {}, {}, { 5, 8, 2, sum = 0 }\nlocal function look(a, b)\n    local x = #log\n"
                               "    local value = if b == 6 then t[1] else nil\n    b -= 1\n    return b\nend\nlocal function keep(a)\n    log[#log + 1] = t.sum\n"
                               "    a += a % 5\n    local function add(i)\n        a = (a + i) % 997\n        return a\n    end\n    later[#later + 1] = add\n"
                               "    local _ = look(a, 1)\nend\nlocal function run(n)\n    local s = 1\n    while s ~= 9 do\n        if s == 1 then\n"
                               "            if look(n, 1) <= #log then\n                log[#log + 1] = (keep(6) or 1) % 997\n            end\n            s = 4\n"
                               "        elseif s == 4 then\n            n += 1\n            if n > 2 then\n                s = 9\n            end\n        end\n"
                               "    end\n    print(1)\n"
                               "    return " + last + "\n"
                               "end\nfor k = 0, 3 do print(run(k)) end\nfor _, g in later do print(g(1), g(2)) end\n";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A value a closure took goes by the local that opens on it", "[Decompiler][Names]") {
    const std::string source = "local t, later = { 5, 8, 2 }, {}\nlocal function wrap(a)\n    local function read(v) return a + v, a end\n"
                               "    later[#later + 1] = read\n    return a\nend\nlocal function store(a)\n    t[1 + a % 3] = (a + 2) % 997\nend\n"
                               "local function run(n)\n    local f = wrap(n)\n    f = f + 8\n    f %= 997\n    store(y or 2)\n    if f % 4 == 1 then\n"
                               "        print(\"odd\", f)\n    end\n    n += 1\n    return n, f\nend\nfor k = 0, 3 do print(run(k)) end\n"
                               "for _, read in later do print(read(1)) end\n";
    for (const int optimization : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, optimization, debug);
}

TEST_CASE("A function's own name is numbered past every value's", "[Decompiler][Names]") {
    const int before = GENERATE(0, 1, 2, 3, 4);
    std::string helpers, calls;
    for (int k = 0; k < before; ++k)
        helpers += "local function p" + std::to_string(k) + "(a) return a, a end\n";
    for (int k = 0; k < 6; ++k)
        calls += "    print(" + std::to_string(k) + ", (#log * (function() y -= 1 return #log end)()))\n";
    const std::string name = GENERATE("v3", "v4", "read");
    const std::string source = "local log, c1, c2, c3, c4, c5, c6 = {}, {}, {}, {}, {}, {}, {}\n" + helpers + "local function run(n)\n    local function " + name +
                               "(q) return q end\n    local y = #log\n    c1.x, c2.x, c3.x, c4.x, c5.x, c6.x = 1, 2, 3, 4, 5, 6\n" + calls + "    return " + name +
                               "(10), y\nend\nprint(run(1), c1.x + c2.x + c3.x + c4.x + c5.x + c6.x)";
    for (const int debug : {1, 2})
        for (const auto flags : {DecompilerFlags{}, DecompilerFlags::RecoverInline})
            CheckTraceWith(source, 2, debug, flags);
}

// a state machine in the register `first` held; `seen` stands where the second state begins, `result` is what it returns
static std::string MachineAfter(const std::string &first, const std::string &seen, const std::string &result) {
    return "local fuel, log, t = 0, {}, { sum = 0 }\nlocal function run(a, b)\n" + first +
           "\n    local s = 81\n    while s ~= 283 do\n        if s == 5 then\n            if a > 5 then s = 176 else s += 278 end\n"
           "        elseif s == 176 then\n" +
           seen +
           "            if fuel > 0 and a < a then s += -95 else s += 107 end\n"
           "        elseif s == 254 then\n            if not (a < 10) then s += -78 else s = 5 end\n"
           "        else\n            if fuel > 0 and b > 0 then else s = 254 end\n        end\n    end\n    return " +
           result + "\nend\nfuel = 0 + #tostring(1) - 1\nprint(run(1, 0), run(7, 0), run(20, 0), t.sum, table.concat(log, ' '))";
}

TEST_CASE("What an inner branch next to a way out writes goes to the variable of the merge", "[Decompiler][StateMachine]") {
    const std::string first = GENERATE("    t.sum = (if b <= b then #log else b) % 997", "    t.sum = #log + b");
    const std::string seen = GENERATE("            log[#log + 1] = s\n", "            log[#log + 1] = s * 2 + a\n");
    const std::string result = GENERATE("3", "s");
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(MachineAfter(first, seen, result), opt, debug);
}

TEST_CASE("A gone state machine takes the sums between its states along", "[Decompiler][StateMachine]") {
    const std::string first = GENERATE("    t.sum = (if b <= b then #log else b) % 997", "    t.sum = #log + b", "");
    for (const int opt : {1, 2}) {
        const auto source = MachineAfter(first, "            log[#log + 1] = a\n", "3");
        CheckTraceWith(source, opt, 1);
        const auto output = DecompileWith(source, opt, 1, DecompilerFlags{});
        CAPTURE(output);
        for (const char *step : {"107", "278", "-95", "-78", "176", "254"})
            CHECK_FALSE(output.contains(step));
        // a state the program reads is its own value
        const auto read = MachineAfter(first, "            log[#log + 1] = s\n", "3");
        CheckTraceWith(read, opt, 1);
        CHECK(DecompileWith(read, opt, 1, DecompilerFlags{}).contains("176"));
    }
}

TEST_CASE("Arms that leave a loop from inside an arm keep the value of the others", "[Decompiler][StateMachine]") {
    const std::string source = R"(
local fuel, log = 4, {}
local function pick(a, b)
    log[#log + 1] = a + b
    local n = b * 2
    while fuel > 0 do
        fuel -= 1
        local kind
        if a < 10 then
            if a > 5 then kind = n + 1 else log[#log + 1] = "low" break end
        else
            kind = n - 1
        end
        log[#log + 1] = kind
        a += kind
    end
    return #log
end
for i = 0, 14, 3 do
    fuel = 4
    print(pick(i, i % 4), table.concat(log, ","))
end
local function deep(a, b, c)
    local out = {}
    while #out < 5 do
        local v
        if a then
            if b then
                if c then v = 1 else break end
            else
                v = 2
            end
        else
            if c then return "gone" else v = 3 end
        end
        out[#out + 1] = v
        a, b, c = b, c, a
    end
    return table.concat(out, " ")
end
print(deep(true, true, true), deep(true, false, true), deep(true, true, false), deep(false, true, false))
)";
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("A constant captured in an unrolled loop does not take the name of the outer variable", "[Decompiler][Closures][Names]") {
    const std::string body = GENERATE("local acc = i", "local acc = i * 2 + 1", "local acc = i print(acc)");
    const std::string source = "local acc = 0\nlocal fs = {}\nlocal function f(a0)\n    for i = 1, 2 do\n        " + body +
                               "\n        fs[#fs + 1] = function() return acc end\n    end\n    acc = acc + a0\n    return acc\nend\n"
                               "print(f(3), f(4))\nprint(fs[1](), fs[2](), fs[3](), acc)";
    for (const int opt : {0, 1, 2})
        for (const int debug : {1, 2})
            for (const auto flags : {DecompilerFlags{}, DecompilerFlags::RecoverInline, DecompilerFlags::RerollLoops})
                CheckTraceWith(source, opt, debug, flags);
}

TEST_CASE("A sum keeps its order where a value the compiler takes for a number is a table", "[Decompiler][Types]") {
    const std::string source = R"(
local log = {}
local mt = {}
mt.__add = function(a, b) log[#log + 1] = "+" .. type(a) .. type(b) return 1 end
mt.__mul = function(a, b) log[#log + 1] = "*" .. type(a) .. type(b) return 1 end
local function g() return setmetatable({}, mt) end
local function run(n)
    local a, b = n, 1
    a, b = b, a
    if n > 2 then b = g(a) end
    return a + b, a * b
end
print(run(3), run(1))
print(table.concat(log, " "))
)";
    for (const int debug : {0, 1, 2}) {
        CheckTraceWith(source, 2, debug);
        CheckTraceWith(source, 2, debug, DecompilerFlags::InferTypes);
    }
    // the same for one of several locals declared at once
    const std::string several = R"(
local mt = {}
mt.__add = function(a, b) print("+", type(a), type(b)) return 1 end
mt.__mul = function(a, b) print("*", type(a), type(b)) return 1 end
local function same(x) return x end
local held, total, step = 1, 2, 3
local function add(v)
    total = (step or 1) + same(held)
    held = v
    return (step or 1) * same(held)
end
print(add(4), total)
held = setmetatable({}, mt)
print(add(5), total)
print(pcall(add, held))
)";
    for (const int debug : {0, 1, 2}) {
        CheckTraceWith(several, 2, debug);
        CheckTraceWith(several, 2, debug, DecompilerFlags::InferTypes);
    }
    // locals declared at once and only ever given numbers stay so
    const auto numbers = DecompileWith("local a, b = 1, 2\nlocal function add(x) a = 2 + a b = 3 * b return a + b end\nprint(add(2), add)", 2, 2, DecompilerFlags::InferTypes);
    CAPTURE(numbers);
    CHECK(numbers.contains("= 1, 2"));
    // a counter only ever given numbers stays one declaration
    const auto counter = DecompileWith("local n = 1\nlocal function add(x) n = 2 + n n = 3 * n return n end\nprint(add(2), add)", 2, 1, DecompilerFlags::InferTypes);
    CAPTURE(counter);
    CHECK(counter.contains("= 1"));
    CHECK_FALSE(counter.contains("local v1\n"));
}

TEST_CASE("A recovered call takes no argument from code its decided tests cut off", "[Decompiler][Inline]") {
    const std::string source = GENERATE(
        "local function f(x, y, z)\n    if y and false then x = 4 else local q = x == nil and x == nil end\n    return acc\nend\n"
        "print(f(nil, true, 3))\nprint(f(1, false, 1))",
        "local function f(x, y)\n    if y then x = x or 2 end\n    local q = x == 1 or x == 2\n    return total\nend\nprint(f(nil, true), f(1, false), f(2, true))",
        "local function pick(at, last)\n    if at == last and false then at = 0 end\n    local first, second = at == 1, at == 1 and at ~= last\n    return at\nend\n"
        "print(pick(1, 2), pick(3, 3))\nprint(pick(1, 1))"
    );
    CAPTURE(source);
    for (const int debug : {0, 1, 2})
        for (const auto flags : {DecompilerFlags::OptimizeIR, DecompilerFlags::OptimizeIR | DecompilerFlags::RecoverInline, DecompilerFlags::RecoverInline})
            CheckTraceWith(source, 2, debug, flags);
}

TEST_CASE("A chosen value a closure changes is a new local on every turn of a repeat", "[Decompiler][Closures][Loops]") {
    const std::string head = "local kept = {}\nlocal function keep(g) if type(g) == 'function' then kept[#kept + 1] = g end return g end\n";
    const std::string body = GENERATE(
        "do local z = a * 2 keep(z) keep(z) end\nrepeat\n    local x = if n % 2 == 0 then a else b + n\n    keep(function() x += 1 return x end)\n    n -= 1\n"
        "until n < 1",
        "a, b = b, a\nrepeat\n    local x, y = (if n % 2 == 0 then keep(a) else b), keep(b) or a\n    keep(function() x += y return x end)\n    n -= 1\nuntil n < 1",
        "for j = 1, 2 do\n    local z = keep(a * j) + 1\n    repeat\n        local x = if n % 3 == 0 then a elseif n % 3 == 1 then keep(b) else z\n"
        "        keep(function() x += z z += 1 return x end)\n        n -= 1\n    until n % 3 == 0\nend",
        // one variable for all turns
        "local z = keep(a * 2)\nrepeat\n    z = if n % 2 == 0 then a else b + n\n    keep(function() z += 1 return z end)\n    n -= 1\nuntil n < 1\nkeep(z)"
    );
    const std::string source = head + "local function run(a, b, n)\n" + body + "\nend\nrun(3, 10, 5)\nfor turn = 1, 2 do for _, g in kept do print(g()) end end";
    CAPTURE(source);
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("A local of a loop's body that an arm writes again for a closure is a new one on every turn", "[Decompiler][Closures][Loops]") {
    const std::string head = "local kept, n = {}, 0\nlocal function keep(f) kept[#kept + 1] = f end\n";
    // the register held the value the exchange was done with
    const std::string body = GENERATE(
        "repeat\n    local x = 1\n    if n % 2 == 0 then x = q keep(function() x += 1 return x end) end\n    n += 1\n    print(x)\nuntil n > 5",
        "while n < 5 do\n    local x = 1\n    if n % 2 == 0 then x = q + n keep(function() x += 1 return x end) end\n    n += 1\n    print(x)\nend",
        "for i = 1, 5 do\n    local x = i\n    if i % 2 == 0 then x = q keep(function() x += 1 return x end) else print(i) end\n    print(x)\nend",
        "repeat\n    local x = 1\n    keep(function() x += 1 return x end)\n    if n % 2 == 0 then x = q end\n    n += 1\n    print(x)\nuntil n > 5",
        // one variable for all turns
        "local x = 1\nrepeat\n    if n % 2 == 0 then x = q keep(function() x += 1 return x end) end\n    n += 1\n    print(x)\nuntil n > 5"
    );
    const std::string source = head + "local function run(p, q)\nq, p = p, q\n" + body + "\nreturn p, q\nend\nprint(run(5, 6))\n"
                               "for turn = 1, 2 do for _, f in kept do print(f()) end end";
    CAPTURE(source);
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("A state machine entered again from the arms of a loop in it goes on where each arm says", "[Decompiler][ControlFlow][Routes]") {
    const std::string source = GENERATE(
        "local fuel, log = 0, {}\nlocal function run(n)\n    local s = 200\n    while s ~= 44 do\n        if s == 118 then\n            print('a', n)\n"
        "            fuel -= 1\n            if fuel > 0 then s = 307 else s = 273 end\n        elseif s == 33 then\n            s = 118\n"
        "        elseif s == 307 then\n            s += -274\n        elseif s == 216 then\n            if 4 >= n then s = 44 else s = 44 end\n"
        "        elseif s == 200 then\n            s = 33\n        else\n            fuel -= 1\n"
        "            if fuel > 0 and n == #log then s += 0 else s += -57 end\n        end\n    end\n    return n\nend\n"
        "for k = 0, 3 do fuel = 5 print(run(k)) end",
        "local fuel = 0\nlocal function run(n)\n    local s, seen = 7, ''\n    while s ~= 1 do\n        seen ..= s .. ' '\n        if s == 7 then\n"
        "            print('head', n)\n            fuel -= 1\n            if fuel > n then s = 20 else s = 30 end\n        elseif s == 8 then\n            s = 7\n"
        "        elseif s == 20 then\n            s -= 12\n        elseif s == 16 then\n            print('last')\n            s = 1\n        else\n"
        "            fuel -= 1\n            if fuel > 0 and n == 2 then s += 0 else s -= 14 end\n        end\n    end\n    return seen\nend\n"
        "for k = 0, 3 do fuel = 6 print(run(k)) end"
    );
    CAPTURE(source);
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("With routes forced, a variable from ahead of a loop stays that variable in it", "[Decompiler][ControlFlow][Routes]") {
    const std::string source = "local log, t, fuel = {}, { 5, 8, 2, sum = 0 }, 0\n" + std::string{GENERATE(
        // one the loop reads before it writes it
        "local function run(n)\n    print(6, n)\n    local n = n\n    n = n % 997\n    n += (5 == n and n or 7)\n    while true do\n        fuel -= 1\n"
        "        n += (n + n)\n        if fuel < 0 or n > 0 then break end\n        n = t.sum % 997\n        t.sum = n\n    end\n"
        "    log[#log + 1] = (if n ~= #log then #log else 4) % 997\n    return n\nend\n",
        // one an outer loop carries
        "local function run(n)\n    local i = 7 - n\n    while true do\n        fuel -= 1\n        local a = if i <= 6 and n then n else #log\n"
        "        if fuel < 0 then print('out', i) break end\n        i += 1\n        repeat\n            fuel -= 1\n            a = (a % 3 + n) % 997\n"
        "            i = a % 997\n        until fuel < 3\n        print(9, i)\n    end\n    return n, i\nend\n",
        // a parameter
        "local function run(n)\n    for i = 5, 1, -2 do\n        if #log <= n then\n            n = n % 997\n            repeat\n                fuel -= 1\n"
        "                n = (#log + 3) % 997\n            until fuel < 0\n            break\n        elseif i ~= i then\n            print(n - 8)\n"
        "        end\n    end\n    return n, n\nend\n"
    )} + "for k = 0, 3 do fuel = 8 print(run(k)) end";
    CAPTURE(source);
    for (const int routes : {1, 2, 3}) {
        struct Forced {
            explicit Forced(int count) { Fission::g_routesForced = count; }
            ~Forced() { Fission::g_routesForced = 0; }
        } const forced{routes};
        for (const int opt : {0, 1, 2})
            for (const int debug : {0, 1, 2})
                CheckTraceWith(source, opt, debug);
    }
}

TEST_CASE("What one arm works out for the code behind the branch is not an older local of its register", "[Decompiler][ControlFlow]") {
    const std::string source =
        "local fuel, later, log, t = 0, {}, {}, { 5, 8, 2, sum = 0 }\nlocal function put(a) t[1 + a % 3] = 2 end\nlocal function run(n)\n"
        "    t[1 + n % 3] = (put(7) or 3) % 997\n    if n <= n then\n        local a = 90\n        repeat\n            if a == 90 then\n"
        "                a += 111\n            elseif a == 8 then\n                later[#later + 1] = n\n                a = 104\n"
        "            elseif a == 201 then\n                a = 8\n            elseif a == 104 then\n"
        "                if fuel > 0 and #log == 3 then a = 222 else a = 138 end\n            else\n                fuel -= 1\n"
        "                if fuel > 0 and #log ~= n then a = 201 else a = 104 end\n            end\n        until a == 138\n    end\n    n = n % 997\n"
        "    local s = 215\n    repeat\n        if s == 303 then\n            if 10 < n then s = 28 else s += -192 end\n"
        "        elseif s == 360 then\n            s += -156\n        elseif s == 204 then\n            repeat\n                fuel -= 1\n"
        "                local v = if 10 >= n then #log * 6 else nil\n                if fuel < 0 then break end\n                while true do\n"
        "                    fuel -= 1\n                    if fuel < 0 then\n                        print(\"out\", v or 0)\n"
        "                        break\n                    end\n                end\n            until false\n"
        "            if #log == n then return t.sum end\n            s = 396\n        elseif s == 28 then\n            s = 111\n"
        "        elseif s == 396 then\n            if #log >= #log then s += -93 else s = 303 end\n        else\n            s = 204\n        end\n"
        "    until s == 111\n    return #log + n\nend\nfor k = 0, 3 do fuel = 25 print(run(k)) end";
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            CheckTraceWith(source, opt, debug);
            CheckTraceWith(source, opt, debug, DecompilerFlags::OptimizeIR);
        }
}

TEST_CASE("A field read from a global ahead of a choice is read whichever way it goes", "[Decompiler][Semantics]") {
    const std::string source = GENERATE(
        "local function pick(on)\n    local part = missing.part\n    part = on and part\n    return part\nend\nprint((pcall(pick, false)), (pcall(pick, 1)))",
        "local function pick(on, t)\n    local part = missing.part\n    return t[on or part]\nend\nprint((pcall(pick, 1, { 2 })), (pcall(pick, nil, {})))",
        "local function pick(on)\n    return on and missing.part\nend\nprint((pcall(pick, false)), (pcall(pick, 1)))",
        // in a register a call used before
        "local function f(v) return v end\nlocal function pick(on)\n    local first = f(on)\n    local part = missing.part\n    part = first and part\n"
        "    local last = f(part)\n    return last, on\nend\nprint((pcall(pick, false)), (pcall(pick, 1)))",
        "local function f(v) return v end\nlocal function pick(on)\n    f(2)\n    local first = f(on)\n    local part = missing.part\n    part = first or part\n"
        "    local last = f(part)\n    return last, on\nend\nprint((pcall(pick, false)), (pcall(pick, 1)))"
    );
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
    const auto direct = DecompileWith("local function pick(on)\n    return on and missing.part\nend\nprint(pick(1), pick)", 1, 1, DecompilerFlags{});
    CAPTURE(direct);
    CHECK(direct.contains(" and missing.part"));
}

TEST_CASE("Both values of a field named twice in a constructor are worked out", "[Decompiler][Tables]") {
    const std::string head = "local function h(x) print('h', x) return x end\n";
    const std::string source = head + GENERATE(
        "local q = { k = { k = h(7) }, k = { b = 3 }, b = 2 }\nprint(q.b, q.k.b, q.k.k)",
        "local q = { a = { h(1) }, k = { h(2), h(3) }, k = { [h(4)] = h(5) }, a = { h(6) }, z = h(8) }\nprint(q.a[1], q.k[4], q.z)",
        "local q = { k = { k = h(7) }, b = 2 }\nq.k = { b = 3 }\nprint(q.b, q.k.b, q.k.k)"
    );
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("What a repeat stores into a table made right before it is stored on every turn", "[Decompiler][Tables][Loops]") {
    const std::string source = GENERATE(
        "local i = 0\nlocal t = {}\nrepeat\n    t[1] = i + 1\n    i = i + 1\nuntil i > 3\nprint(t[1], i)",
        "local i = 0\nlocal t = { [7] = 0 }\nrepeat\n    t[1] = i + 1\n    t.z = i * 2\n    i = i + 1\nuntil i > 3\nprint(t[1], t.z, t[7], i)",
        "local function f(i, k)\n    local t = { kind = k }\n    repeat\n        t[k] = i * i\n        i -= 1\n    until i < 2\n    return t\nend\n"
        "print(f(5, 'a').a, f(4, 'kind').kind)",
        "for n = 1, 3 do\n    local i, t = n, { n }\n    repeat\n        t[2] = i * n\n        i += 1\n        repeat t[3] = i i += 1 until i > 4\n    until i > 6\n"
        "    print(t[1], t[2], t[3])\nend"
    );
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("Writes ahead of a repeat stay in the constructor", "[Decompiler][Tables][Loops]") {
    const auto output = DecompileWith(
        "local function f(i)\n    local t = { first = i * 2 }\n    repeat\n        i += 1\n        t.last = i\n    until i > 3\n    return t\nend\nreturn f", 1, 2,
        DecompilerFlags{}
    );
    CAPTURE(output);
    CHECK(output.contains("{ first = i * 2 }"));
    CHECK(output.contains("t.last = i"));
}

TEST_CASE("A function stored to the variable it returns is a new one each time", "[Decompiler][Closures]") {
    const std::string source = GENERATE(
        "local t = {}\nfor i = 1, 2 do\n    local cur = i\n    cur = function() return cur end\n    t[i] = cur\nend\nprint(t[1] ~= t[2], t[1]() == t[1])",
        "local function make()\n    local f\n    f = function(n) return n and f or n end\n    return f\nend\nlocal a, b = make(), make()\n"
        "print(a == b, a(1) == a, b(1) == b, b())",
        "local seen = {}\nlocal function listen()\n    local on\n    on = function() seen[on] = (seen[on] or 0) + 1 end\n    return on\nend\n"
        "local a, b = listen(), listen()\na() b() b()\nprint(seen[a], seen[b])"
    );
    for (const int opt : {1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
    // one that calls itself and is never written stays a plain local function
    const auto plain = DecompileWith("local function go(n) return n > 0 and go(n - 1) or n end\nprint(go(3))", 1, 2, DecompilerFlags{});
    CAPTURE(plain);
    CHECK(plain.contains("local function go(n"));
    // nor does one written again need its declaration ahead
    const auto written = DecompileWith("local function go(n) go = n return go end\nprint(go(3))", 1, 2, DecompilerFlags{});
    CAPTURE(written);
    CHECK(written.contains("local function go(n"));
}

TEST_CASE("A local merged from two values past a loop is not the loop's local of the same name", "[Decompiler][Names][Closures]") {
    const std::string source = GENERATE(
        "local fs = {}\nfor i = 1, 3 do\n    local x = i * 2\n    fs[#fs + 1] = function() x = x + 1 return x end\nend\ndo\n    local v = 2\nend\n"
        "local x = fs[1]() + 1 or 4\nprint(x)",
        "local fs = {}\nfor i = 1, 2 do\n    local x = i\n    fs[i] = function() x += 1 return x end\nend\ndo\n    local a, b = 1, 2\n    print(a, b)\nend\n"
        "local x = fs[1]() > 5 and fs[2]() or fs[2]()\nprint(x, fs[1](), fs[2]())"
    );
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2})
            CheckTraceWith(source, opt, debug);
}

TEST_CASE("A test on a variable a function of an earlier turn may clear stays", "[Decompiler][OptimizeIR][Loops][Closures]") {
    const std::string loop = GENERATE(
        "for i = 1, 3 do", "for _, i in { 1, 2, 3 } do", "for i = 3, 1, -1 do", "local i = 0 while true do i += 1 if i > 3 then break end",
        "local i = 0 while i < 3 do i += 1", "local i, go = 0, true while go do i += 1 go = i < 3"
    );
    const std::string source = "local kept\nlocal function call(v) if kept then kept() end return v end\nlocal function run()\n    local x\n    " + loop +
                               "\n        x = 1\n        call(i)\n        if x then\n            print('set', x)\n            kept = function() x = nil end\n"
                               "        end\n        print(i, x)\n    end\n    return x\nend\nprint(run())";
    CAPTURE(source);
    for (const int opt : {0, 1, 2})
        for (const int debug : {0, 1, 2}) {
            CheckTraceWith(source, opt, debug);
            CheckTraceWith(source, opt, debug, DecompilerFlags::OptimizeIR);
        }
}
