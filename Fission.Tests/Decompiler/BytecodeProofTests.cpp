//
// Created by Dottik on 25/12/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/ProofCampaign.hpp"
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <filesystem>
#include <fstream>
#include <random>
#include <string>
#include <string_view>
#include <vector>

static std::string Function(std::string_view body) { return "return function(p, q)\n" + std::string(body) + "\nend\n"; }

static bool ProvenSame(const std::string &first, const std::string &second, int optimization) {
    std::array<std::optional<DeserializedBytecode>, 2> chunks;
    for (size_t at = 0; at < 2; ++at) {
        const auto bytecode = fuzz::CompilePattern(at == 0 ? first : second, optimization, 1);
        REQUIRE_FALSE(bytecode.empty());
        INFO(bytecode.c_str() + 1);
        REQUIRE(bytecode[0] != '\0');
        chunks[at] = Deserializer{}.Deserialize(bytecode);
        REQUIRE(chunks[at]);
    }
    return fuzz::BytecodeProof::Compare(*chunks[0], *chunks[1]).proven;
}

TEST_CASE("Bytecode proof: programs a run can tell apart are not proven the same", "[Fuzzing][Proof]") {
    fuzz::EnableLuauFlags();
    static constexpr std::array<std::pair<std::string_view, std::string_view>, 81> pairs{{
        {"return p", "return q"},
        {"return f(p)", "return (f(p))"},
        {"return f(p), nil", "return f(p)"},
        {"f(p) f(q)", "f(q) f(p)"},
        {"return p == 1", "return p ~= 1"},
        {"return not (p < q)", "return p >= q"},
        {"return p < q", "return q < p"},
        {"return p and q", "return q and p"},
        {"return p and 1 or 2", "return p and 2 or 1"},
        {"return p and q or 1", "return if p then q else 1"},
        {"return p + q", "return q + p"},
        {"return p - 1", "return p + 1"},
        {"local a = t.k return a", "return nil"},
        {"local a = t.k f(1) return a", "f(1) return t.k"},
        {"t.k = 1 f(1)", "f(1) t.k = 1"},
        {"t.k = 1", "t.n = 1"},
        {"return { p, q }", "return { q, p }"},
        {"return { p }", "return { p, nil }"},
        {"return { k = p }", "return { n = p }"},
        // one new object against two
        {"local a = {} return a, a", "return {}, {}"},
        {"local a = {} f(a) return a", "f({}) return {}"},
        {"local a = {} t.k = a t.n = a", "t.k = {} t.n = {}"},
        {"local a = {} return { a, a }", "return { {}, {} }"},
        {"local a = {} return a == a", "return {} == {}"},
        {"local a = {} return function() return a end", "return function() return {} end"},
        {"for i = 1, 2 do local a = {} keep(function() return a end) end", "local a = {} for i = 1, 2 do keep(function() return a end) end"},
        {"local a = function() return p end return a, a", "return function() return p end, function() return p end"},
        // a key no table takes
        {"local a = {} a[0 / 0] = p return 1", "return 1"},
        {"return #{ [0 / 0] = p }", "return #{}"},
        {"local a = {} a[nil] = p return 1", "return 1"},
        // one shared variable against two or none
        {"local a = 1 keep(function() a = step(a) return a end) return a", "local a = 1 keep(function() a = step(a) return a end) return 1"},
        {"local a = 1 keep(function() return a end) a = 2", "local a = 1 keep(function() return a end)"},
        {"local a = 1 keep(function() return a end) a = 2", "local a = 2 keep(function() return a end)"},
        {"local a = 1 keep(function() a = step(a) return a end) keep(function() return a end)",
         "local a, b = 1, 1 keep(function() a = step(a) return a end) keep(function() return b end)"},
        {"local a for i = 1, 2 do a = i keep(function() return a end) end", "for i = 1, 2 do local a = i keep(function() return a end) end"},
        {"for i = 1, 2 do local a = i keep(function() a = step(a) return a end) end", "for i = 1, 2 do local a = i keep(function() return step(a) end) end"},
        {"keep(function() p = q end) return p", "local a = p keep(function() p = q end) return a"},
        // loops
        {"for i = 1, 2 do f(i) end", "for i = 1, 3 do f(i) end"},
        {"for i = 1, 2 do f(i) end", "for i = 2, 1, -1 do f(i) end"},
        {"for i = 1, p do f(i) end", "for i = p, 1 do f(i) end"},
        {"for i = step(p), 3 do return 1 end", "if step(p) <= 3 then return 1 end"},
        {"for i = 1, 20 do f(i) end", "for i = 1, 21 do f(i) end"},
        {"while f(p) do end", "if f(p) then end"},
        {"while f(p) do f(q) end", "repeat f(q) until not f(p)"},
        {"for k, v in t do f(k) end", "for k, v in t do f(v) end"},
        {"for k, v in t do if v then break end end return p", "for k, v in t do if v then return p end end return q"},
        // calls gone into
        {"local function h(a) f(a) return a end return h(p)", "f(p) return q"},
        {"local function h(a) a = q return a end return h(p), p", "return q, q"},
        {"local function h(a) if a then return h(f(a)) end return 1 end return h(p)", "local a = p while a do a = f(a) end return 2"},
        {"local a = 1 local function h() a = q end h() return a", "return 1"},
        {"return t:m(p)", "return t.m(p)"},
        // library functions, commuted numbers
        {"return 1 + p", "return p + 1"},
        {"return math.floor(p)", "return math.ceil(p)"},
        {"local a = bit32 bit32 = p return a", "bit32 = p return bit32"},
        {"return bit32.band(3, 5)", "return bit32.bor(3, 5)"},
        // a table of its own read by a key nothing is known about
        {"local a = { p } return a[q]", "local a = { q } return a[q]"},
        {"local a = { p } local b = a[q] a[1] = q return b", "local a = { p } a[1] = q return a[q]"},
        {"local a = { {} } return a[q], a[1]", "local a = { {} } return a[q], {}"},
        // variables only functions of its own hold
        {"local a = 1 local function h() a = step(a) return a end return h(), h()", "local a = 1 local function h() return step(a) end return h(), h()"},
        {"local a, b = 1, 2 keep(function() return a end, function() return b end)",
         "local a, b = 1, 2 keep(function() return b end, function() return a end)"},
        {"local a = 1 local function h() return a end a = 2 keep(h)", "local a = 1 local function h() return a end keep(h)"},
        // an object made anew on one path
        {"local a = {} while f(p) do a = {} end return a, a", "local a = {} while f(p) do a = {} end return a, {}"},
        {"local a = {} while f(a) do a = {} end", "local a = {} while f(a) do end"},
        // a loop left after more turns than are followed one by one, or never
        {"local k = 0 while true do k = k + 1 if k > 4 then break end for i = 1, 5 do keep(function() p = p + 1 return p end) end end",
         "local k = 0 while true do k = k + 1 for i = 1, 5 do keep(function() p = p + 1 return p end) end end"},
        {"for i = 1, 9 do for j = 1, 9 do f(i, j) end end", "for i = 1, 9 do for j = 1, 8 do f(i, j) end end"},
        {"local k = 0 repeat k = k + 1 f(p) until k > q", "repeat f(p) until false"},
        // a variable only one of the programs shares
        {"local a = 0 return function() a = step(a) return a end", "return function() return step(0) end"},
        {"local a = 0 keep(function() a = 2 end) return function() return a end", "keep(function() end) return function() return 0 end"},
        {"local a = p local function h() return a end a = q return h", "local a = p return function() return a end"},
        {"local a = 0 return function() a = 1 end, function() return a end", "return function() end, function() return 0 end"},
        {"local a = p local function h() a = step(a) return a end keep(a) return function() f(1) return (h()) end, function() return a end",
         "local a = p keep(a) return function() f(1) a = step(a) return a end, function() return p end"},
        {"local a, b = p, p local function h() a = step(a) return a end return function() f(1) return (h()) end, function() return b end",
         "local a, b = p, p return function() f(1) a = step(a) return a end, function() return a end"},
        // one value of an open list, tables of another size or with a metatable
        {"local function h(...) return (select(2, ...)) end return h(f())", "local function h(...) return (select(1, ...)) end return h(f())"},
        {"local a = { p } setmetatable(a, q) local b = #a return 1", "local a = { p } setmetatable(a, q) return 1"},
        {"local a = { p } a[3] = q return a", "return { p, q }"},
        // what is read before a call and what after it
        {"return f(p) == G", "local a = G return f(p) == a"},
        {"local a = f(p) keep(a) return a == f(q)", "keep(f(p)) return f(p) == f(q)"},
        {"local a = p a = f(p) return a", "f(p) return p"},
        // the value put in last
        {"local a = {} a[1] = p a[1] = q return a", "local a = {} a[1] = q a[1] = p return a"},
        {"local a = { p, q } a[1] = 1 return a", "local a = { p, q } a[2] = 1 return a"},
        {"local a = {} for k, v in f do a[1] = function() return v end v = step(v) end return a",
         "local a = {} for k, v in f do a[1] = function() return v end end return a"},
    }};
    for (const auto &[first, second] : pairs)
        for (int optimization = 0; optimization < 3; ++optimization) {
            INFO("-O" << optimization << "\n" << first << "\n" << second);
            CHECK_FALSE(ProvenSame(Function(first), Function(second), optimization));
        }
}

TEST_CASE("Bytecode proof: programs written another way are proven the same", "[Fuzzing][Proof]") {
    fuzz::EnableLuauFlags();
    static constexpr std::array<std::pair<std::string_view, std::string_view>, 41> pairs{{
        {"return p", "local a = p return a"},
        {"return not (p == 1)", "return p ~= 1"},
        {"if p then return 1 else return 2 end", "if not p then return 2 end return 1"},
        {"if p and q then f(1) end", "if p then if q then f(1) end end"},
        {"return p and 1 or 2", "return if p then 1 else 2"},
        {"local a if p then a = q else a = 1 end return a", "return if p then q else 1"},
        {"while true do if not f(p) then break end end", "while f(p) do end"},
        {"while true do if f(p) then break end end", "repeat until f(p)"},
        {"while p do f(1) end", "if p then while true do f(1) end end"},
        {"for i = 1, 2 do f(i) end", "f(1) f(2)"},
        {"for i = 1, 2 do end return p", "return p"},
        {"for i = 1, 2 do end for i = step(p), 3 do q = { i } end return q", "for i = step(p), 3 do q = { i } end return q"},
        {"for i = 1, 100 do f(i) end", "local i = 1 while i <= 100 do f(i) i = i + 1 end"},
        {"local a = { p, k = q } return a", "return { p, k = q }"},
        {"return #{ p, q } == q == q", "local a = #{ p, q } == q return a == q"},
        {"return { p } == q", "local _ = p return false"},
        {"local a = { p } f(a) return a == 1", "f({ p }) return false"},
        {"return 1 < false", "return 1 < false, f(p)"},
        {"return 'a' .. -2", "return 'a-2'"},
        {"local function h(a) return a end return h(p)", "return p"},
        {"local function h(a) f(a) return a end return h(p)", "f(p) return p"},
        {"local function h(a) return a, q end return h(p)", "return p, q"},
        {"local a = 1 keep(function() a = step(a) return a end) local function h() return a end keep(h) return h()",
         "local a = 1 keep(function() a = step(a) return a end) local function h() return a end keep(h) return a"},
        {"local a = p local function h() a = q end keep(h) h() return a", "local a = p local function h() a = q end keep(h) a = q return a"},
        {"local function h(a) if a then return h(f(a)) end return 1 end return h(p)",
         "local function h(a) if a then return h(f(a)) end return 1 end if p then return h(f(p)) end return 1"},
        {"keep(function() return p end)", "local a = p keep(function() return a end)"},
        {"local a, b = p, q a, b = b, a return a, b", "return q, p"},
        {"local a = function() return p end if q then keep(a) end", "if q then keep(function() return p end) end"},
        {"for i = 1, 2 do local a = i keep(function() return a end) end", "for i = 1, 2 do keep(function() return i end) end"},
        {"local a = math.floor f(p) return a", "f(p) return math.floor"},
        {"local a = { p } return a[q]", "return ({ p })[q]"},
        {"local a = function() return p end return q", "return q"},
        {"local a = function() return p end if a then f(1) end", "f(1)"},
        {"local a = {} while f(p) do a = {} end return a", "local a while true do a = {} if not f(p) then break end end return a"},
        {"local a = p a = a return a", "return p"},
        {"local a = 0 return function() if 1 then return end a = step(a) end", "return function() end"},
        {"local a = { p } local b = #a return a[1]", "local a = { p } return a[1]"},
        {"local a = { 1, q } a[1] = p return a", "return { p, q }"},
        {"local a = {} a[1] = p a[true] = q a[1] = q return a", "local a = {} a[1] = q a[true] = q return a"},
        // loops that make ever more functions
        {"local a = {} for k, v in f do a[1] = function() return v end v = step(v) end return a",
         "local a = {} for k, v in f do local b = v a[1] = function() return b end b = step(b) end return a"},
        {"local a for k, v in f do local b = a a = function() return v, b end v = step(v) end return a",
         "local a for k, v in f do local b, c = a, v a = function() return c, b end c = step(c) end return a"},
    }};
    for (const auto &[first, second] : pairs)
        for (int optimization = 0; optimization < 3; ++optimization) {
            INFO("-O" << optimization << "\n" << first << "\n" << second);
            CHECK(ProvenSame(Function(first), Function(second), optimization));
            CHECK(ProvenSame(Function(first), Function(first), optimization));
            CHECK(ProvenSame(Function(second), Function(second), optimization));
        }
}

TEST_CASE("Bytecode proof: a program with one thing changed is told apart where a run tells it apart", "[Fuzzing][Proof]") {
    fuzz::EnableLuauFlags();
    std::mt19937_64 random{20261225};
    for (const char *grammar : {"clh3", "clhtvenmo4", "clhtvenmo8", "clhtv5", "b4", "s6"})
        for (int count = 0; count < 150; ++count) {
            const auto doubt = fuzz::Doubt(*fuzz::PatternEnumerator::Grammar::Named(grammar), random);
            INFO(doubt.value_or(""));
            CHECK_FALSE(doubt);
        }
}

static void CheckProven(const std::string &source, const std::string &name) {
    for (const auto &setting : fuzz::PatternSettings()) {
        fuzz::ProofWorker worker;
        INFO(name << "\n" << setting.Name() << "\n" << source);
        REQUIRE(worker.Take(source, setting.optimization, setting.debug));
        const auto result = worker.Check(setting);
        INFO(result.reason << " " << result.detail << "\n" << result.output);
        CHECK(result.kind == fuzz::ProofResult::Proven);
    }
}

// each was decompiled into something else once
TEST_CASE("Bytecode proof: the programs of the fixture are decompiled into what they were", "[Decompiler][Proof]") {
    fuzz::EnableLuauFlags();
    std::ifstream input(std::filesystem::path(FISSION_SOURCE_DIR) / "Fission.Tests/Fixtures/proven.luau", std::ios::binary);
    std::vector<std::pair<std::string, std::string>> programs;
    for (std::string line; std::getline(input, line);) {
        if (!line.empty() && line.back() == '\r')
            line.pop_back();
        if (line.starts_with("--@ "))
            programs.emplace_back(line.substr(4), "");
        else if (!programs.empty())
            programs.back().second += line + '\n';
    }
    REQUIRE(programs.size() > 20);
    for (const auto &[name, source] : programs)
        CheckProven(source, name);
}

TEST_CASE("Bytecode proof: every smallest program and some larger ones are decompiled into what they were", "[Decompiler][Proof]") {
    fuzz::EnableLuauFlags();
    fuzz::PatternEnumerator every{*fuzz::PatternEnumerator::Grammar::Named("clhtv1")};
    while (const auto program = every.Next())
        CheckProven(program->source, "clhtv1");
    std::mt19937_64 random{20261225};
    for (const char *grammar : {"clhtv4", "clhtvem5", "clhno4", "b3", "s6", "sclhtvm6"})
        for (int count = 0; count < 12; ++count) {
            const auto program = fuzz::PatternEnumerator::Random(*fuzz::PatternEnumerator::Grammar::Named(grammar), random);
            CheckProven(program.source, grammar + std::string("-") + fuzz::ProofId::Letters(program.choices));
        }
}

TEST_CASE("Bytecode proof: of a whole chunk each function is proven by itself", "[Fuzzing][Proof]") {
    fuzz::EnableLuauFlags();
    const auto chunk = [](const std::string &source) {
        auto read = Deserializer{}.Deserialize(fuzz::CompilePattern(source, 1, 1));
        REQUIRE(read);
        return std::move(*read);
    };
    const std::string first = "local n = 0\nlocal function add(x) n = n + x return n end\nlocal function name(o) return o.name end\n";
    const auto original = chunk(first + "return add, name, function(o) return function() return add(o.size) end end");
    const auto other = chunk(first + "return add, name, function(o) return function() return add(o.width) end end");
    const auto open = [](const std::vector<fuzz::BytecodeProof::Pair> &pairs) {
        return std::ranges::count_if(pairs, [](const auto &pair) { return !pair.verdict.proven; });
    };
    const auto same = fuzz::BytecodeProof::Each(original, original), changed = fuzz::BytecodeProof::Each(original, other);
    CHECK(same.size() == 5);
    CHECK(open(same) == 0);
    CHECK(changed.size() == 5);
    CHECK(open(changed) == 1);

    // functions that only pass another one on are told apart by what that one says
    const std::string head = "local run, x, y = ...\nreturn {\n";
    const auto passed = [&](std::initializer_list<std::string_view> results) {
        std::string source = head;
        for (const auto result : results)
            source += std::format("function() run(function() return {} end) end,\n", result);
        return chunk(source + "}");
    };
    const auto more = passed({"x.one, y", "x.two", "x.three, y", "x.four"}), less = passed({"x.one", "'two'", "x.three", "'four'"});
    const auto says = [](const DeserializedFunction &function) {
        std::string said;
        for (const auto &constant : function.constants)
            if (const auto *text = std::get_if<LuauString>(&constant.constantData))
                said += *text;
        return said;
    };
    const auto pairs = fuzz::BytecodeProof::Each(more, less);
    CHECK(pairs.size() == 9);
    for (const auto &pair : pairs)
        CHECK(says(*pair.functions[0]) == says(*pair.functions[1]));
}

TEST_CASE("Bytecode proof: an ID stands for one program at one setting", "[Fuzzing][Proof]") {
    std::mt19937_64 random{1};
    auto grammar = *fuzz::PatternEnumerator::Grammar::Named("clhtvenmo6");
    const int made = GENERATE(0, 1, 2);
    grammar.straight = made == 1;
    grammar.blocks = made == 2;
    for (const auto &setting : fuzz::PatternSettings()) {
        const auto program = fuzz::PatternEnumerator::Random(grammar, random);
        const fuzz::ProofId id{program.grammar, setting, program.choices};
        const auto read = fuzz::ProofId::Named(id.Name());
        REQUIRE(read);
        CHECK(read->Name() == id.Name());
        CHECK(read->setting.Name() == setting.Name());
        CHECK(fuzz::PatternEnumerator::Written(read->grammar, read->choices).source == program.source);
    }
    CHECK_FALSE(fuzz::ProofId::Named("clh3-10x-0"));
    CHECK_FALSE(fuzz::ProofId::Named("clh3-10r"));
    CHECK_FALSE(fuzz::ProofId::Named("q3-10r-0"));
}
