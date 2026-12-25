//
// Created by Dottik on 13/12/2026.
//

#include "Decompiler.hpp"
#include "LiftingSemanticsTestSupport.hpp"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <string>

using namespace lifting_semantics_test;

TEST_CASE("Lift: dead-arm pruner keeps a call that decides a test through a table it mutates", "[Decompiler][DeadArmPruner]") {
    const auto out = DecompileOrFail(
        R"(
        local obj = { flag = false }
        local function init(o)
            o.flag = true
            return true
        end
        if init(obj) and obj.flag then
            print("ready")
        else
            print("not ready")
        end
    )",
        0, static_cast<DecompilerFlags>(0)
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "init("));
    CHECK(Contains(out, "\"ready\""));
}

TEST_CASE("Lift: dead-arm pruner keeps the call of a test that a NaN comparison falsifies", "[Decompiler][DeadArmPruner]") {
    const auto out = DecompileOrFail(
        R"(
        local x = 1
        x = x + 1
        local nan = 0 / 0
        local function f()
            print("called")
            return true
        end
        if f() and x < nan then
            print("A")
        else
            print("B")
        end
    )",
        0, DecompilerFlags::OptimizeIR
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "f()"));
    CHECK_FALSE(Contains(out, "\"A\""));
}

TEST_CASE("Lift: a numeric loop whose body ends in break runs as straight code", "[Decompiler][DeadArmPruner]") {
    const auto out = DecompileOrFail(
        R"(
        local n = 0
        for _ = 1, 1 do
            n = n + 5
            break
        end
        print(n)
    )",
        0, DecompilerFlags::OptimizeIR
    );

    INFO("decompile:\n" << out);
    CHECK_FALSE(std::regex_search(out, std::regex(R"(\bfor\s+\w+\s*=)")));
    CHECK_FALSE(Contains(out, "break"));
    CHECK_FALSE(Contains(out, "const i"));
}


TEST_CASE("Lift: repeat body guard nests when the until reads no body local", "[Decompiler][IfChainSimplifier]") {
    const auto out = DecompileOrFail(R"(
        local n, s = 0, 0
        repeat
            n = n + 1
            if n < 4 then s = s + n end
        until n >= 8
        print(n, s)
    )",
        1, static_cast<DecompilerFlags>(0), 0
    );

    INFO("decompile:\n" << out);
    CHECK(std::regex_search(out, std::regex(R"(if\s+\w+\s*<\s*4\s+then)")));
    CHECK_FALSE(std::regex_search(out, std::regex(R"(continue)")));
}

TEST_CASE("Lift: equality guard with a multi-statement body nests as positive test", "[Decompiler][IfChainSimplifier]") {
    const auto out = DecompileOrFail(R"(
        local total, count = 0, 0
        for i = 1, 9 do
            local v = i * i % 3
            if v == 0 then
                total = total + i
                count = count + 1
            end
        end
        print(total, count)
    )",
        1, static_cast<DecompilerFlags>(0), 0
    );

    INFO("decompile:\n" << out);
    CHECK(std::regex_search(out, std::regex(R"(if\s+[^\n]*==\s*0\s+then)")));
    CHECK_FALSE(std::regex_search(out, std::regex(R"(continue)")));
}

TEST_CASE("Lift: method-style function declaration keeps its base table in scope", "[Decompiler][ScopeBlock]") {
    const auto out = DecompileOrFail(R"(
        local reg = {}
        local function build(n)
            local M = {}
            M.a = n
            reg[1] = M
            local before = n * 2
            print(before)
            function M.f(x) return x + 1 end
            local after = n + 1
            print(after)
            return nil
        end
        build(3)
        print(reg[1].a, reg[1].f(1))
    )",
                                                 1, static_cast<DecompilerFlags>(0), 2);
    INFO(out);
    CHECK(Contains(out, "function M.f("));
    CHECK(!Contains(out, "\n    do\n"));
}

TEST_CASE("Lift: no do-block for a single binding with register headroom", "[Decompiler][ScopeBlock]") {
    const auto out = DecompileOrFail(R"(
        local t = {1, 2, 3}
        print("A", #t)
        local s = t[1] + t[2]
        print("B", s)
        print("C", t[3])
        print("D", s)
    )",
                                                 1, static_cast<DecompilerFlags>(0), 2);
    INFO(out);
    CHECK(!Contains(out, "do\n"));
}

TEST_CASE("Lift: class closure read before its splice stays a local", "[Decompiler][ClassMethod]") {
    const auto out = DecompileOrFail(R"(
        local M = {}
        local g
        local function run(x)
            return g(x)
        end
        g = function(x)
            return x * 2
        end
        M.g = g
        print(run(3))
    )",
                                     1, DecompilerFlags::OmitFissionComments, 2);
    INFO(out);
    CHECK(Contains(out, "g = function(x)"));
    CHECK(!Contains(out, "function M.g"));
    CHECK(!Contains(out, "function M:g"));
}

TEST_CASE("Lift: method sugar follows the table that is called with colon", "[Decompiler][ClassMethod]") {
    const auto out = DecompileOrFail(R"(
        local M = {}
        M.size = function(p)
            return p.n + 1
        end
        local obj = setmetatable({n = 3}, {__index = {size = function(s) return s.n end}})
        print(obj:size())
        print(M.size({n = 7}))
    )",
                                     1, DecompilerFlags::OmitFissionComments, 2);
    INFO(out);
    CHECK(!Contains(out, "function M:size()"));
}

TEST_CASE("Lift: store into an upvalue table is not folded past a calling test", "[Decompiler][BoolStore]") {
    const auto out = DecompileOrFail(R"(
        local t = {}
        local old
        local function flip()
            old = t
            t = {}
            return true
        end
        local function f()
            if flip() then t.k = true else t.k = false end
            return t.k
        end
        local r = f()
        print(r, old.k, t.k)
    )",
                                     1, DecompilerFlags::OmitFissionComments, 2);
    INFO(out);
    CHECK(!Contains(out, "t.k = not not flip()"));
    CHECK(Contains(out, "if flip() then"));
}

TEST_CASE("Lift: deep chain split names avoid a name read by repeat-until", "[Decompiler][ChainSplit]") {
    std::string deep = "x";
    for (int i = 0; i < 300; ++i)
        deep += ".a";
    const auto out = DecompileOrFail("local t = {}\nt.a = t\nt.n = 7\nlocal calls = 0\nfunction tick() calls = calls + 1; if calls == 3 then chain = true end end\n"
                                     "local function f(x)\n local k = 0\n repeat\n k = k + 1\n local v = " + deep + ".n\n print('v', v)\n tick()\n until chain\n return k\nend\n"
                                     "print('res', f(t), calls)",
                                     1, DecompilerFlags::OmitFissionComments, 2);
    INFO(out);
    CHECK(Contains(out, "until chain"));
    CHECK_FALSE(std::regex_search(out, std::regex(R"(local chain\b)")));
}

// O0 keeps `amount = amount` as a store, which a table's entries, evaluated where it was built, cannot see through
static void CheckDeepPruned(const std::string &source, const int fromOpt = 0) {
    for (int opt = fromOpt; opt <= 2; ++opt) {
        const auto out = DecompileOrFail(source, opt, DecompilerFlags::OptimizeIR, 1);
        INFO("O" << opt << " decompile:\n" << out);
        CHECK_FALSE(Contains(out, "dead"));
        CheckSameTrace(source, out, opt);
    }
}

TEST_CASE("Lift: a closure reading an unwritten local leaves its value known", "[Decompiler][DeadArmPruner]") {
    CheckDeepPruned(R"(
        local amount = 0 amount = amount
        local function k() return amount + 93 end
        local v = false
        v = amount + 0
        if v ~= 0 then print("dead") end
        print(v, k())
    )");
}

TEST_CASE("Lift: a closure in a summing loop that writes nothing keeps the sum known", "[Decompiler][DeadArmPruner]") {
    CheckDeepPruned(R"(
        local amount = 0 amount = amount
        do
            local t = {12, 5, 49 + amount}
            local sum = 0
            for i = 1, #t do
                sum += t[i]
                local function f() return i end
            end
            if sum ~= 66 then print("dead") end
            print(sum)
        end
    )",
                    1);
}

TEST_CASE("Lift: a table built from a block's only declaration of a local is followed", "[Decompiler][DeadArmPruner]") {
    CheckDeepPruned(R"(
        local amount = 0 amount = amount
        local v = 5
        do
            local t = {amount * 954 + 16, 54, 29}
            v = 0
            for i = 1, #t do v += t[i] end
            if v ~= 99 then print("dead") end
        end
        print(v)
    )",
                    1);
}

TEST_CASE("Lift: a loop control local a body closure only reads keeps its range", "[Decompiler][DeadArmPruner]") {
    CheckDeepPruned(R"(
        local t = {...}
        for i = 1, #t do
            if i < 1 then print("dead") end
            local function f() return i end
            print(t[i], f())
        end
    )");
}

TEST_CASE("Lift: a pure first value every path overwrites before reading is dropped only when optimizing", "[Decompiler][DeadLocal]") {
    const std::string source = R"(
        local n = select("#", ...)
        local label = "first-0"
        label = "count-" .. n
        print("live", label)
        local message = "first-1"
        if n > 0 then
            message = "some"
        else
            message = "none"
        end
        print("live", message)
        local kept = "first-2"
        if n > 3 then
            kept = "many"
        end
        print("live", kept)
    )";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments;
    for (int opt = 0; opt <= 2; ++opt) {
        const auto out = DecompileOrFail(source, opt, flags, 1);
        INFO("O" << opt << " decompile:\n" << out);
        CHECK(Contains(out, "first-0"));
        CHECK(Contains(out, "first-1"));
        CHECK(Contains(out, "first-2"));
        CheckSameTrace(source, out, opt);
        const auto optimized = DecompileOrFail(source, opt, flags | DecompilerFlags::OptimizeIR, 1);
        INFO("optimized:\n" << optimized);
        CHECK_FALSE(Contains(optimized, "first-0"));
        CHECK_FALSE(Contains(optimized, "first-1"));
        CHECK(Contains(optimized, "first-2"));
        CheckSameTrace(source, optimized, opt);
    }
}
