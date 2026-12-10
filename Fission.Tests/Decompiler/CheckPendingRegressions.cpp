//
// Created by Dottik on 25/9/2026.
//

#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include "SourceGenerator/Generator.hpp"
#include "LiftingSemanticsTestSupport.hpp"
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
    CHECK(lifting_semantics_test::Contains(output, "const value = first and 1"));
    CHECK(lifting_semantics_test::Contains(output, "return value, third"));
    CHECK(lifting_semantics_test::Contains(output, "local total = 0"));
    CHECK(lifting_semantics_test::Contains(output, "const count = #items"));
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

TEST_CASE("Arms decided by literals and never-written locals are dropped, ones decided by globals stay", "[Decompiler][CheckPending][Roundtrip]") {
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
    for (const int opt : {0, 1}) {
        const auto output = DecompileWith(source, opt, 1, flags);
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
        CHECK_FALSE(std::regex_search(output, std::regex(R"((==|~=) (\d+|"\w+")( then| do|$))")));
        CheckTraceWith(source, 1, 1, flags);
    }
}

TEST_CASE("A call with open results keeps the arguments it reads when dead junk is swept", "[Decompiler][CheckPending][Obfuscation]") {
    const auto source = R"LUA(local _ob5, _ob7; do if _ob8 == 12559 then _ob2.__concat = function(a, b) end; _ob2.__le = function(a, b) _ob14 = 39899; while true do end end; elseif (function(...) return _ob8 == 1875 end)() then _ob2.__index = function(_, k) _ob17 = 31577; while true do if _ob17 == 31577 then if s == 1 then if c0 < 3 then end end end end end; _ob8 = -66494; do local _ob30 = false _ob30 = _ob30; if _ob30 then print("rlb-dead-8") end end for key in {"", "a" , "hunter2" , "correct horse battery staple" , "\0\1\2\255" , string.rep("ROBLOX-", 9)} do end; do _ob24 = -21 if _ob24 ~= 155 then end end _ob2.__sub = function(a, b) _ob10 = 89306; while true do end end; _ob4 { }; _ob5 = function(x: any): number end; end end)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find(R"(string.rep("ROBLOX-", 9))") != std::string::npos);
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

TEST_CASE("Tests over string order, numeric strings and printed numbers fold as the VM decides them", "[Decompiler][CheckPending][Optimization]") {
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
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(output.find("dead-") == std::string::npos);
    CHECK(output.find("live-upper") != std::string::npos);
    CHECK(output.find("live-coerce") != std::string::npos);
    CHECK(output.find("live-grown") != std::string::npos);
    CHECK(output.find("live-captured") != std::string::npos);
    CheckTraceWith(source, 0, 1);
}

TEST_CASE("Overwritten fresh fields, code after endless loops and repeated guards are pruned", "[Decompiler][CheckPending][Optimization]") {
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
    const auto output = DecompileWith(source, 0, 1, DecompilerFlags::OmitFissionComments);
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

TEST_CASE("A threaded state body below a dead loop is split under its own dispatcher", "[Decompiler][CheckPending][Semantics]") {
    // a state machine whose states jump straight into each other's bodies, one of them through a `while false` loop and a dead
    // `for` that both sit inside the arm
    const std::string hex =
        "0e030d057072696e740c726c622d646561642d33373401780c7365746d6574617461626c650001610768756e746572321c636f727265637420686f72"
        "7365206261747465727920737461706c6504000102ff06737472696e670372657007524f424c4f582d045f5f6c74000cd3030b010100000603000005"
        "010347050100000402010034030000090600000507010057060202000000000604060009050000040677025705020201000000040306004f03380002"
        "000000040607001f0334000600000004060000040901000607060004080100380701003907ffff4f0319000300008035060000030000000407270004"
        "081f00040957003706070401000000030700001a070800030801001a0805000c09050000004040050a060057090201020000001800f7ff040a010034"
        "08060004090100380801003908ffff04030700170011004f03030007000080040301001800e4ff4f03030008000080040302001800faff4f03060009"
        "000080200402000500000017000600040305001800f7ff4f0303000a00008004060000040300001800c7ff160001000b02000080b537bace41020000"
        "0000c035e14002000000000000000002000000000000f03f030104000040400302020000000000000040020000000000001440020000000000001840"
        "020000000000001c40000600011800000001000000000000000001010001000001000000000000000100000000000000000000000000000000000000"
        "0000010001000200020001000100010000020002000101ee160700000000030005000a00283f0200010100000741000000090100004f010200000000"
        "0003000001030001001600020001020000000040f5dd400025000118000000000000002500000000001e000000010800024100000016000100000027"
        "0001180000270000000000006b0401010000060300000501020d360201004003020057030102000000001003029900000000090300004a3d02030300"
        "00000c010400000030401501030216010200050303050100060203040400003040010226000118000000000000000000000000002700000000010002"
        "300200010100000441000000090100002700010016000200010200000000003aba400029000118000000002900000000001901010000080001160001"
        "0000002f0001180030000000000000300200010100000441000000090100002900010016000200010200000000000018400031000118000000003100"
        "000000004202000101000007410000001301000046020000570101020000000027000100160002000102000000000046a6c001063100011800000000"
        "00000031000000000100033002000101000004410000000901000027000100160002000102000000006000eac0003700011800000000370000000000"
        "190202000008000116000100000039000118003a0000000000003e030001010000054100000009020000290102012700010016000200020200000000"
        "30d812c1020000000000001840003b00011800000000003b0000000000d9051400000108006c41000000020000000201000002020000020300000204"
        "00000205000002060000020700000408714f4f082000000000802708080113070000460106003509000006000000050c0200050d0300050e0400050f"
        "0500051006000c1109000020708005120a00041309001511030037090c0001000000020a0000020b00004c0907000c0e0c000000b040340f0d000610"
        "070006110d0015100200150e00013a09f8ff020000002708080d17003e001309010046010800150901021a0907001306020046010200130903004601"
        "08001509010206080900170033004f0803000e0000802708080f17002f004f080b001000008035040000000000004005110013090500460108001509"
        "010206080900170025001800faff170023004f0805001200008006030800290903142708091317001d004f080d001500008006010800290901172708"
        "0916350200000000000013090600460108001509010206080900170011001800faff17000f004f0809001800008040091900100902181a0000001309"
        "0800460108001509010206080900170005004f0804001b000080020900000b020000160902001800a0ff0b020000160001001c02000000004040f340"
        "02000000008073c5c003050306030703080309030a030b0400207080030c0301040000b040020000000040e4d0c00200000000e0f6f0400200000000"
        "004bc240020000000000d4b54006050200000000e041e2400200000000504108c1020000000000001c40020000000040dcd3400200000000105bf9c0"
        "0200000000000020400200000000e0c7ee400609030d020000000080b1e8400900010304050708090a01000118000000000000000000010200010100"
        "1b0000000000000000000000000000000001000000000000ff0003000100000001000300000000010001000100010002020000000000000100010000"
        "000100010000010001000000000000010001000002000000000100010000c63d000100000000007f0b";
    std::string bytecode;
    for (size_t index = 0; index + 1 < hex.size(); index += 2)
        bytecode.push_back(static_cast<char>(std::stoi(hex.substr(index, 2), nullptr, 16)));
    lifting_semantics_test::EnableLuauFFlagsOnce();
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const Luau::CompileOptions options{2, 1};
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto decompiled = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(decompiled.status == original.status);
    CHECK(decompiled.trace == original.trace);
    CHECK(result.decompilationOutput.find("rlb-dead") == std::string::npos);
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

TEST_CASE("Junk sweeping keeps unread tables and table reads in values", "[Decompiler][CheckPending][Roundtrip]") {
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
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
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
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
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

TEST_CASE("A diamond storing true or false stores the test itself", "[Decompiler][CheckPending][Semantics]") {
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
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("if ") == std::string::npos);
        CHECK(lifting_semantics_test::Contains(output, "not not "));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("A diamond whose arms store the same value still runs its test", "[Decompiler][CheckPending][Semantics]") {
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
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("if ") == std::string::npos);
        CHECK(lifting_semantics_test::Contains(output, "check("));
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("In a flattened program a junk store overwritten before any read goes", "[Decompiler][CheckPending][Semantics]") {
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
        const auto output = DecompileWith(source, optimization, debug, DecompilerFlags::OmitFissionComments);
        INFO(output);
        CHECK(output.find("4471") == std::string::npos);
        CheckTraceWith(source, optimization, debug);
    }
}

TEST_CASE("Twin arms that each continue a loop stay apart", "[Decompiler][CheckPending][ControlFlow]") {
    const auto source = R"LUA(do if 38349 then _ob4 { }; do _ob20 = _ob1128; if _ob1128 then repeat do if -95 then _ob216 = 54 if 54 then _ob217 {(94 + 5)} do do local
_ob567 do _ob1553 = _ob1553; if (_ob1553 + 0) then elseif nil then end end end end end end end; until print("rlb-dead-925") end end _ob1105
= _ob1105; if _ob1105 then _ob7 = function(key: string): number do if _ob1156 then local _ob95 if _ob96 then do local _ob248 = {79, 51}
local _ob249 = #_ob248 do if 1 then if _ob1161 then _ob600 = _ob600 end end _ob249 = _ob249 end if _ob249 ~= 173 then end print(("rlb-d" ..
"ead-422")) end end end _ob241 {51, 84} end while s do if 10 then if s == 1 then s = 2 elseif s == 7 then do local _ob679; do do _ob286 =
#_ob284 if 217 then do do local _ob288 if _ob289 then print(("rlb-dead-1" .. "42")) if _ob1212 then local _ob690 _ob690 = _ob690; if _ob690
then if _ob1213 then end end end end end end end end end local _ob281 = _ob281; do _ob693 = _ob1216; if _ob1216 then do local _ob291 = {11,
84} end end end if 512 then do local _ob697 = _ob697; if _ob697 then _ob1218 = _ob1218; elseif _ob697 ~= nil then end end print(("rlb-de" ..
"9")) while _ob696 do end end end s = 2 elseif 8 then if _ob1230 then do local _ob34 = _ob34; do if (_ob1680 or _ob1680) ~= false then end
_ob118 = 5 if 3 then _ob1685 = -36 % (1 / _ob1684) if _ob1685 then do while _ob745 do do local _ob1687 = "9" _ob1687 = _ob1687; local
_ob1688 = "10" if _ob1687 < _ob1688 then end end end end end end end end end end end end end; end; end end)LUA";
    const auto output = DecompileWith(source, 2, 1, DecompilerFlags::OmitFissionComments);
    INFO(output);
    CHECK(lifting_semantics_test::Contains(output, "while s do"));
    CHECK(lifting_semantics_test::Contains(output, "while _ob745 do"));
    CHECK(output.find("until \"9\"") == std::string::npos);
    CHECK(output.find("while true do") == std::string::npos);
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
