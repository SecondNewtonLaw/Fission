//
// Created by Dottik on 22/9/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "AbstractSyntaxTree/Nodes/RootNode.hpp"
#include "IntegrationTestSupport.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/DeepChainSplitter.hpp"
#include "Rewriters/LongConditionSplitter.hpp"
#include "Rewriters/KindRenamer.hpp"
#include "SourceGenerator/Generator.hpp"
#include <catch2/catch_test_macros.hpp>
#include <regex>

namespace BindingLifetimeRegressions {
    static void CheckResult(const std::string &source, const std::string &expected, bool declarationPlacementOnly = false) {
        fuzz::EnableLuauFlags();
        std::string originalBytecode;
        std::string reconstructedBytecode;
        std::string prelude;
        REQUIRE(fuzz::LuauCompiles(source, &originalBytecode));
        std::string output;
        if (declarationPlacementOnly) {
            Deserializer deserializer;
            const auto bytecode = deserializer.Deserialize(originalBytecode);
            REQUIRE(bytecode);
            Fission::InstructionDecoder decoder;
            BytecodeLifter lifter{&decoder};
            auto function = lifter.LiftDeserializedBytecode(*bytecode);
            ControlFlowAnalyzer analyzer;
            auto analyzed = analyzer.DetermineBasicBlocks(&function);
            analyzer.OptimizeGraph(analyzed);
            analyzer.PruneUnreachable(analyzed);
            analyzer.IdentifyStructures(analyzed);
            SSABuilder{}.Build(analyzed);
            auto ast = ASTLifter{}.Lift(analyzed);
            DeclarationHoister{}.Run(ast.statements);
            RootNode root{ast.statements};
            output = SourceGenerator{}.GenerateSource(&root);
        } else {
            const auto result = fuzz::FullDecompile(source);
            REQUIRE(result.code == DecompileResult::Success);
            output = result.output;
        }
        INFO(output);
        REQUIRE(fuzz::LuauCompiles(output, &reconstructedBytecode));
        REQUIRE(fuzz::LuauCompiles("", &prelude));
        const auto original = fuzz::RunLuauTrace(originalBytecode, prelude);
        const auto reconstructed = fuzz::RunLuauTrace(reconstructedBytecode, prelude);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        REQUIRE(original.trace == expected);
        CHECK(reconstructed.status == original.status);
        CHECK(reconstructed.trace == original.trace);
    }
} // namespace BindingLifetimeRegressions

TEST_CASE("Integration: inlined initializer keeps outer captured binding", "[Decompiler][BindingLifetime][Integration]") {
    integration_test::Check(R"LUA(local first = tonumber("7")
local saved = (function() local first = first + 1; return function() return first end end)()
do local first = tonumber("11"); print(saved(), first) end
print(first, saved()))LUA");
}

TEST_CASE("Captured aliases keep one binding across sibling closures", "[Decompiler][BindingLifetime]") {
    BindingLifetimeRegressions::CheckResult(
        R"LUA(
local v0 = { value = 7 }
local v1 = v0
local function first() return v0.value end
local function second() return v1.value end
v0.value = 19
return first(), second(), v0 == v1
)LUA",
        "return: 19\t19\ttrue\n"
    );
}

TEST_CASE("A dead table local frees its register for a new binding", "[Decompiler][BindingLifetime][RegisterReuse]") {
    const int previousDebugLevel = fuzz::debugLevel;
    fuzz::debugLevel = 1;
    BindingLifetimeRegressions::CheckResult(
        R"LUA(
local first = { name = "first" }
local firstSeen = first.name
local second = {}
function second.new(value) return value + 1 end
return firstSeen, second.new(2)
)LUA",
        "return: \"first\"\t3\n"
    );
    fuzz::debugLevel = previousDebugLevel;
}

TEST_CASE("Temp fallback assignment fuses into its table store", "[Decompiler][LocalFusion]") {
    const int previousDebugLevel = fuzz::debugLevel;
    fuzz::debugLevel = 1;
    const auto result = fuzz::FullDecompile(R"LUA(local function migrate(data)
    data.quests = data.quests or {}
    data.settings = data.settings or { music = true, sfx = true }
    return data
end
return migrate)LUA");
    fuzz::debugLevel = previousDebugLevel;
    REQUIRE(result.code == DecompileResult::Success);
    INFO(result.output);
    const size_t storePosition = result.output.find(".quests =");
    const size_t fallbackPosition = storePosition == std::string::npos ? std::string::npos : result.output.find("or {}", storePosition);
    const size_t lineEnd = storePosition == std::string::npos ? std::string::npos : result.output.find('\n', storePosition);
    CHECK(storePosition != std::string::npos);
    CHECK(fallbackPosition != std::string::npos);
    const bool sameLine = lineEnd == std::string::npos || fallbackPosition < lineEnd;
    CHECK(sameLine);
}

TEST_CASE("An assert condition copied into the call frame stays its local", "[Decompiler][LocalFusion]") {
    const int previousDebugLevel = fuzz::debugLevel;
    fuzz::debugLevel = 1;
    const auto result = fuzz::FullDecompile(R"LUA(local function check(buf)
    local ok = buffer.readi32(buf, 0) == 1
    assert(ok, "bad header")
    return true
end
return check)LUA");
    fuzz::debugLevel = previousDebugLevel;
    REQUIRE(result.code == DecompileResult::Success);
    INFO(result.output);
    CHECK(std::regex_search(result.output, std::regex(R"((local|const) (\w+) = buffer\.readi32\(\w+, 0\) == 1\s+assert\(\2, "bad header"\))")));
}

TEST_CASE("A held call result stays a local in the if and the return", "[Decompiler][LocalFusion]") {
    const int previousDebugLevel = fuzz::debugLevel;
    fuzz::debugLevel = 1;
    const auto result = fuzz::FullDecompile(R"LUA(local function get(...) return ... end
local function f()
    local c = get()
    if c then
        return 1
    end
    local r = get()
    return r
end
return f)LUA");
    fuzz::debugLevel = previousDebugLevel;
    REQUIRE(result.code == DecompileResult::Success);
    INFO(result.output);
    // `return 1` lands above the call's register, so the tested value is a local the then-arm still holds
    CHECK(std::regex_search(result.output, std::regex(R"((?:local|const) (\w+) = get\(\)\s+if \1 then)")));
    CHECK(std::regex_search(result.output, std::regex(R"((?:local|const) (\w+) = get\(\)\s+return \1\s)")));
}

TEST_CASE("An upvalue store is not fused into the following return", "[Decompiler][LocalFusion][Upvalue]") {
    const int previousOptimization = fuzz::optimizationLevel, previousDebugLevel = fuzz::debugLevel;
    fuzz::optimizationLevel = 1;
    fuzz::debugLevel = 1;
    BindingLifetimeRegressions::CheckResult(
        R"LUA(
local function make()
    local acc = 1
    local function bump(k)
        acc = acc * 2 + k
        return acc
    end
    local function peek() return acc end
    return bump, peek
end
local bump, peek = make()
return bump(1), peek(), bump(2), peek()
)LUA",
        "return: 3\t3\t8\t8\n"
    );
    fuzz::optimizationLevel = previousOptimization;
    fuzz::debugLevel = previousDebugLevel;
}

TEST_CASE("Inlined predicates between short-circuit tests keep every edge", "[Decompiler][ControlFlow][InlinedPredicate]") {
    const int previousOptimization = fuzz::optimizationLevel, previousDebugLevel = fuzz::debugLevel;
    fuzz::optimizationLevel = 2;
    fuzz::debugLevel = 1;
    BindingLifetimeRegressions::CheckResult(
        R"LUA(
local log = {}
local function check(tag, cond)
    log[#log + 1] = tag
    return cond
end
local function f(row)
    local out = {}
    for c = 1, #row do
        local v = row[c]
        if (check("n", v < 0) and check("e", v % 2 == 0)) or check("h", v > 50) then
            out[#out + 1] = "y" .. v
            if v > 100 then break end
            continue
        end
        out[#out + 1] = "n" .. v
    end
    return table.concat(out, ",")
end
return f({ -3, -4, 60, 7, 200, 1 }), table.concat(log, "")
)LUA",
        "return: \"n-3,y-4,y60,n7,y200\"\t\"nehnenhnhnh\"\n"
    );
    fuzz::optimizationLevel = previousOptimization;
    fuzz::debugLevel = previousDebugLevel;
}

TEST_CASE("Integration: inlined predicates share two effectful tails", "[Decompiler][ControlFlow][InlinedPredicate][Integration]") {
    integration_test::Check(R"LUA(local log = {}
local function check(tag, cond)
    table.insert(log, tag .. (if cond then "1" else "0"))
    return cond
end
local acc, matched = 0, {}
for c, v in { 0, -4, -3, 60, 55, 7, 3, 120 } do
    if check("z", v == 0) then continue end
    if (check("n", v < 0) and check("e", v % 2 == 0)) or (check("h", v > 50) and not check("m", v % 5 == 0)) then
        table.insert(matched, c)
        if v > 100 then break end
        continue
    end
    local tries = 0
    repeat
        tries += 1
        acc += v + tries
        if tries == 2 and v < 10 then continue end
        acc += 1
    until tries >= 3 or acc > 40
end
print(acc, table.concat(matched, ","), table.concat(log, ",")))LUA");
}

TEST_CASE("An accumulator updated on later lines stays a local", "[Decompiler][Accumulator]") {
    const int previousOptimization = fuzz::optimizationLevel, previousDebugLevel = fuzz::debugLevel;
    fuzz::optimizationLevel = 1;
    fuzz::debugLevel = 1;
    const auto result = fuzz::FullDecompile(R"LUA(local seed = ...
local function calls(seed)
    local total = 0
    total += math.floor(seed + 1) * math.abs(seed - 1)
    total += math.floor(seed + 2) * math.abs(seed - 2)
    local joined = seed
        + 1
        + 2
    return total, joined
end
return calls(seed))LUA");
    fuzz::optimizationLevel = previousOptimization;
    fuzz::debugLevel = previousDebugLevel;
    REQUIRE(result.code == DecompileResult::Success);
    INFO(result.output);
    CHECK(result.output.find(" = 0\n") != std::string::npos);
    CHECK(result.output.find("+= math.floor(") != std::string::npos);
    CHECK(result.output.find("+ 1 + 2") != std::string::npos);
    CHECK(result.output.find("((...))") == std::string::npos);
    CHECK(result.output.find("= ...") != std::string::npos);
}

TEST_CASE("A computed numeric-for bound stays in the loop header", "[Decompiler][ForBound]") {
    const auto result = fuzz::FullDecompile(R"LUA(local function sum(m, o)
    local t = 0
    for i = 1, #m do t += m[i] end
    for i = o.a, o.b, o.c do t += i end
    return t
end
return sum)LUA");
    REQUIRE(result.code == DecompileResult::Success);
    INFO(result.output);
    CHECK(result.output.find("= 1, #") != std::string::npos);
    CHECK(result.output.find(".a, ") != std::string::npos);
}

TEST_CASE("Repeat condition sees value selected after an early break", "[Decompiler][BindingLifetime][RepeatConditionScope]") {
    bool declarationPlacementOnly = false;
    SECTION("declaration placement") { declarationPlacementOnly = true; }
    SECTION("complete pipeline") {}
    BindingLifetimeRegressions::CheckResult(
        R"LUA(
local v0 = not nil
repeat
    if string.field then
        break
    end
until if { true, v0, true, field = "key" } then true else { tostring, key = next }
return 17
)LUA",
        "return: 17\n", declarationPlacementOnly
    );
}

TEST_CASE("Captured function keeps its local binding after global publication", "[Decompiler][BindingLifetime][CapturedGlobalAlias]") {
    std::string source;
    SECTION("function without captures") {
        source = R"LUA(local v0 = function() return 23 end
published = v0
local read = function() return v0() end
published = function() return 99 end
return read(), published()
)LUA";
    }
    SECTION("function with captures") {
        source = R"LUA(local function make(value)
    local v0 = function() return value end
    published = v0
    local read = function() return v0() end
    published = function() return 99 end
    return read(), published()
end
return make(23)
)LUA";
    }
    BindingLifetimeRegressions::CheckResult(source, "return: 23\t99\n");
}

TEST_CASE("Numeric loop pinning ends before reused return registers", "[Decompiler][BindingLifetime][PinnedSSA]") {
    BindingLifetimeRegressions::CheckResult(
        R"LUA(radix = 16
local function run(flag)
    for i = 1, 3 do
        if flag then break end
    end
    return tostring("ok"), tonumber("10", radix)
end
local a, b = run(true)
local c, d = run(false)
return a, b, c, d
)LUA",
        "return: \"ok\"\t16\t\"ok\"\t16\n"
    );
}

TEST_CASE("Duplicated numeric-loop return initializes reused bindings", "[Decompiler][BindingLifetime][PinnedSSA]") {
    fuzz::EnableLuauFlags();
    const std::string source = R"LUA((table.field)(nil, ipairs)
select = print()
next()
if (if { [12.25] = obj, field = pairs, field = t } then function()
    select(nil, nil)
    select()
    math()
    return nil, string
end else - -math) then
    local v0 = string:set()
    for i1 = false, v0, "" do
        i1(obj, string)
        v0()
        if v0 then break end
    end
else
    tonumber()
    tostring()
end
return ipairs:set(print), tostring(pairs, math)
)LUA";
    const auto result = fuzz::FullDecompile(source);
    REQUIRE(result.code == DecompileResult::Success);
    INFO(result.output);
    REQUIRE(fuzz::LuauCompiles(result.output));
    CHECK_FALSE(fuzz::UsesGeneratedLocalBeforeDeclared(result.output, &source));
}

TEST_CASE("Fixed varargs preserve return and table arity", "[Decompiler][BindingLifetime][AdjustedVararg]") {
    SECTION("empty fixed return still includes nil") { BindingLifetimeRegressions::CheckResult("return 41.25, (...)\n", "return: 41.25\tnil\n"); }
    SECTION("fixed and open return tails remain distinct") {
        BindingLifetimeRegressions::CheckResult(
            R"LUA(local function fixed(...)
    return 41.25, (...)
end
local function spread(...)
    return 41.25, ...
end
return select("#", fixed()), select("#", fixed(7, 8)), select("#", spread()), select("#", spread(7, 8))
)LUA",
            "return: 2\t2\t1\t3\n"
        );
    }
    SECTION("fixed table tail does not spread extra values") {
        BindingLifetimeRegressions::CheckResult(
            R"LUA(local function fixed(...)
    return {41.25, (...)}
end
local values = fixed(7, 8)
return values[1], values[2], values[3]
)LUA",
            "return: 41.25\t7\tnil\n"
        );
    }
}

TEST_CASE("Hoisting: a register assigned before every read in sibling arms is declared in each arm", "[Decompiler][BindingLifetime][DeclarationHoister]") {
    using Statements = std::vector<std::shared_ptr<Statement>>;
    const auto id = [](const char *name, bool global = false) {
        auto identifier = Fission::MakeShared<Identifier>(name);
        identifier->bIsGlobal = global;
        return Fission::MakeShared<IdentifierExpressionNode>(identifier);
    };
    const auto block = [](Statements body) {
        auto node = Fission::MakeShared<BlockStatementNode>();
        node->body = std::move(body);
        return node;
    };
    const auto branch = [&](const char *condition, Statements then, Statements otherwise) -> std::shared_ptr<Statement> {
        auto node = Fission::MakeShared<IfStatementNode>();
        node->condition = id(condition);
        node->thenBranch = block(std::move(then));
        node->elseBranch = block(std::move(otherwise));
        return node;
    };
    const auto assign = [&](double value) -> std::shared_ptr<Statement> {
        return Fission::MakeShared<AssignmentStatementNode>(id("v6"), Fission::MakeShared<NumberLiteralNode>(value));
    };
    const auto use = [&]() -> std::shared_ptr<Statement> {
        return Fission::MakeShared<ExpressionStatementNode>(
            Fission::MakeShared<CallExpressionNode>(id("print", true), std::vector<std::shared_ptr<Expression>>{id("v6")}, std::vector<std::shared_ptr<Expression>>{}, false, false)
        );
    };
    // `if v1 then v6 = a else v6 = b end; print(v6)`
    const auto arm = [&](double a, double b) { return Statements{branch("v1", {assign(a)}, {assign(b)}), use()}; };
    const auto hoist = [&](Statements otherArm) {
        auto loop = Fission::MakeShared<WhileStatementNode>();
        loop->condition = Fission::MakeShared<BooleanLiteralNode>(true);
        loop->body = block({branch("v0", arm(1, 2), std::move(otherArm))});
        Statements statements{loop};
        DeclarationHoister{}.Run(statements);
        RootNode root{statements};
        return SourceGenerator{}.GenerateSource(&root);
    };
    const auto declarations = [](const std::string &output) {
        static const std::regex declaration(R"(local v6\b)");
        return std::distance(std::sregex_iterator(output.begin(), output.end(), declaration), std::sregex_iterator());
    };

    const auto split = hoist(arm(3, 4));
    INFO(split);
    CHECK(declarations(split) == 2);
    CHECK(split.find("local v6") > split.find("while true"));

    // an arm reading before it writes sees the previous iteration's value: one local above the loop
    const auto carried = hoist({use(), assign(5)});
    INFO(carried);
    CHECK(declarations(carried) == 1);
    CHECK(carried.find("local v6") < carried.find("while true"));
}
TEST_CASE("An expression deeper than the compiler recursion limit is split into chunks", "[Decompiler][DeepChainSplitter]") {
    auto identifier = Fission::MakeShared<Identifier>("x");
    identifier->bIsGlobal = true;
    std::shared_ptr<Expression> chain = Fission::MakeShared<IdentifierExpressionNode>(identifier);
    for (int i = 0; i < 3000; ++i)
        chain = Fission::MakeShared<BinaryExpressionNode>(i % 2 ? "-" : "and", chain, Fission::MakeShared<NumberLiteralNode>(1));
    std::vector<std::shared_ptr<Statement>> statements{Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{chain})};
    DeepChainSplitter{}.Run(statements);
    RootNode root{statements};
    const auto output = SourceGenerator{}.GenerateSource(&root);
    CHECK(output.starts_with("local chain = "));
    const auto bytecode = Luau::compile(output);
    REQUIRE(!bytecode.empty());
    CHECK(bytecode[0] != 0);
}

TEST_CASE("A condition deeper than the parser recursion limit is split into flat guards", "[Decompiler][LongConditionSplitter]") {
    const auto name = [](const char *text) {
        auto identifier = Fission::MakeShared<Identifier>(text);
        identifier->bIsGlobal = true;
        return Fission::MakeShared<IdentifierExpressionNode>(identifier);
    };
    const auto makeBranch = [&](const char *op, const char *variable) {
        std::shared_ptr<Expression> chain = name(variable);
        for (int i = 0; i < 1500; ++i)
            chain = Fission::MakeShared<BinaryExpressionNode>(op, chain, name("y"));
        auto branch = Fission::MakeShared<IfStatementNode>();
        branch->condition = chain;
        branch->thenBranch = Fission::MakeShared<BlockStatementNode>();
        branch->thenBranch->body.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{name("ok")}));
        return branch;
    };
    std::vector<std::shared_ptr<Statement>> statements{makeBranch("and", "x"), makeBranch("or", "z")};
    LongConditionSplitter{}.Run(statements);
    RootNode root{statements};
    const auto output = SourceGenerator{}.GenerateSource(&root);
    CHECK(output.find("__fission_cond") != std::string::npos);
    CHECK(output.find("__fission_cond_2") != std::string::npos);
    const auto bytecode = Luau::compile(output);
    REQUIRE_FALSE(bytecode.empty());
    CHECK(bytecode.front() != '\0');
}

TEST_CASE("A renamer leaves a write to an outer local alone beside a nested local of the same name", "[Decompiler][KindRenamer]") {
    const auto name = [](const std::string &text, bool global = false) {
        auto identifier = Fission::MakeShared<Identifier>(text);
        identifier->bIsGlobal = global;
        return Fission::MakeShared<IdentifierExpressionNode>(identifier);
    };
    const auto number = [](double value) { return Fission::MakeShared<NumberLiteralNode>(value); };
    auto shadow = Fission::MakeShared<BlockStatementNode>();
    shadow->body.push_back(Fission::MakeShared<VariableDeclarationNode>(name("v5"), number(3)));
    shadow->body.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{name("v5")}));
    auto write = Fission::MakeShared<BlockStatementNode>();
    write->body.push_back(Fission::MakeShared<AssignmentStatementNode>(name("v5"), number(2)));
    auto inner = Fission::MakeShared<IfStatementNode>();
    inner->condition = name("h", true);
    inner->thenBranch = write;
    inner->elseBranch = shadow;
    auto outer = Fission::MakeShared<IfStatementNode>();
    outer->condition = name("g", true);
    outer->thenBranch = Fission::MakeShared<BlockStatementNode>();
    outer->thenBranch->body.push_back(inner);
    std::vector<std::shared_ptr<Statement>> statements{
        Fission::MakeShared<VariableDeclarationNode>(name("v5"), number(1)), outer,
        Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{name("v5")})
    };
    KindRenamer{}.Run(statements);
    RootNode root{statements};
    const auto output = SourceGenerator{}.GenerateSource(&root);
    INFO(output);
    const auto assignment = NodeCast<AssignmentStatementNode>(write->body.front());
    const auto declaration = NodeCast<VariableDeclarationNode>(statements.front());
    REQUIRE(assignment);
    REQUIRE(declaration);
    CHECK(NodeCast<IdentifierExpressionNode>(assignment->left)->identifier->name ==
          NodeCast<IdentifierExpressionNode>(declaration->identifier)->identifier->name);
}
