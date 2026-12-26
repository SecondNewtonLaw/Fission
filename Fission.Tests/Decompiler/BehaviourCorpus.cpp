//
// Created by Dottik on 22/12/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Decompiler.hpp"
#include "Deserializer.hpp"
#include "Rewriters/LocalLimiter.hpp"
#include "SourceGenerator/Generator.hpp"
#include <algorithm>
#include <array>
#include <cctype>
#include <chrono>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/generators/catch_generators_range.hpp>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <format>
#include <fstream>
#include <regex>
#include <string>
#include <utility>
#include <vector>

// Each file of Fixtures/behaviour holds programs, one after each `--@ name` line, that once decompiled into something else.
static std::vector<std::filesystem::path> Corpora() {
    std::vector<std::filesystem::path> files;
    for (const auto &entry : std::filesystem::directory_iterator(std::filesystem::path(FISSION_SOURCE_DIR) / "Fission.Tests/Fixtures/behaviour"))
        if (entry.path().extension() == ".luau")
            files.push_back(entry.path());
    return files;
}

static std::vector<std::pair<std::string, std::string>> Programs(const std::filesystem::path &file) {
    std::ifstream input(file, std::ios::binary);
    std::vector<std::pair<std::string, std::string>> programs;
    for (std::string line; std::getline(input, line);) {
        if (!line.empty() && line.back() == '\r')
            line.pop_back();
        if (line.starts_with("--@ "))
            programs.emplace_back(line.substr(4), "");
        else if (!programs.empty())
            programs.back().second += line + '\n';
    }
    return programs;
}

TEST_CASE("Behaviour corpus: every program runs as it did", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    const auto file = GENERATE(from_range(Corpora()));
    const auto programs = Programs(file);
    REQUIRE_FALSE(programs.empty());
    const auto prelude = Luau::compile("");
    struct Level {
        int optimization, debug;
        // print the calls the compiler inlined as they are in the bytecode
        bool inlined = false;
        bool optimized = false;
    };
    constexpr std::array<Level, 11> kLevels{
        {{0, 0}, {1, 0}, {1, 1}, {1, 2}, {2, 0}, {2, 1}, {2, 2}, {2, 1, true}, {2, 2, true}, {0, 0, false, true}, {2, 2, false, true}}
    };
    // one decompiler for all of them: a program must not see what an earlier one left
    Decompiler decompiler;
    for (const auto &[name, source] : programs)
        for (const auto &[optimization, debug, inlined, optimized] : kLevels) {
            INFO(
                file.filename().string() << ": " << name << " at O" << optimization << " g" << debug << (inlined ? " inlined" : "")
                                         << (optimized ? " optimized" : "") << "\n" << source
            );
            const Luau::CompileOptions options{optimization, debug};
            const auto common = DecompilerFlags::AutoNameVariables | DecompilerFlags::RerollLoops;
            const auto flags = optimized ? common | DecompilerFlags::OptimizeIR : common;
            const auto result = decompiler.DecompileTestCode(source, inlined ? flags : flags | DecompilerFlags::RecoverInline, options);
            REQUIRE(result.resultCode == DecompileResult::Success);
            INFO("decompiled:\n" << result.decompilationOutput);
            const auto expected = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
            REQUIRE(expected.status != fuzz::SemTrace::Status::LoadFailed);
            REQUIRE(expected.status != fuzz::SemTrace::Status::Timeout);
            const auto actual = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
            CHECK(actual.status == expected.status);
            CHECK(actual.trace == expected.trace);
        }
}

// Routing is what a function falls back on, so few programs reach it by themselves.
TEST_CASE("Behaviour corpus: every program runs as it did with its shared blocks given one way in", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    struct Forced {
        Forced() { Fission::g_routesForced = 3; }
        ~Forced() { Fission::g_routesForced = 0; }
    } forced;
    const auto file = GENERATE(from_range(Corpora()));
    const auto prelude = Luau::compile("");
    Decompiler decompiler;
    for (const auto &[name, source] : Programs(file))
        for (const auto &[optimization, debug] : {std::pair{0, 0}, std::pair{1, 1}}) {
            INFO(file.filename().string() << ": " << name << " at O" << optimization << " g" << debug << "\n" << source);
            const Luau::CompileOptions options{optimization, debug};
            const auto result = decompiler.DecompileTestCode(source, DecompilerFlags::AutoNameVariables, options);
            REQUIRE(result.resultCode == DecompileResult::Success);
            INFO("decompiled:\n" << result.decompilationOutput);
            const auto expected = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
            const auto actual = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
            CHECK(actual.status == expected.status);
            CHECK(actual.trace == expected.trace);
        }
}

// A test that runs a function written in place folds into no condition, so every arm after it is shared by the ways past it.
TEST_CASE("A long chain of arms shared by several tests is lifted once each", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    std::string source = "local seen = 0\nlocal function note() seen += 1 return seen % 3 end\nlocal function run(op, n, x)\n";
    for (int arm = 0; arm < 20; ++arm) {
        const auto k = std::to_string(arm);
        source += std::string(arm == 0 ? "if" : "elseif") + " op == " + k + " or (op == n and (function() x += 1 return note() end)() > " +
                  std::to_string(arm % 3) + ") then\nfor i = 1, " + std::to_string(arm % 4 + 1) + " do\nif x % 2 == 0 then x = x // 2 + i else x = (x * 3 + " + k +
                  ") % 101 end\nif x == " + std::to_string(arm + 50) + " then break end\nprint(i, x)\nend\nprint('arm', " + k + ", x, n)\n";
    }
    source += "end\nreturn x\nend\nfor op = 0, 21 do print(op, run(op, op, op * 7), run(op, 3, 11), seen) end\n";
    const auto prelude = Luau::compile("");
    Decompiler decompiler;
    for (const auto &[optimization, debug] : {std::pair{0, 0}, std::pair{1, 1}, std::pair{2, 1}}) {
        const Luau::CompileOptions options{optimization, debug};
        const auto result = decompiler.DecompileTestCode(source, DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments, options);
        REQUIRE(result.resultCode == DecompileResult::Success);
        INFO("decompiled:\n" << result.decompilationOutput);
        CHECK(result.decompilationOutput.find("could not decompile") == std::string::npos);
        CHECK(std::ranges::count(result.decompilationOutput, '\n') < 2000);
        CHECK(fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude).trace ==
              fuzz::RunLuauTrace(Luau::compile(source, options), prelude).trace);
    }
}

TEST_CASE("A condition holds the values its terms are given by calls", "[Decompiler][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string head = "local function note(v) print(v) return v end\nlocal function pick(v) return v end\nlocal function run(op, n, x)\nif ";
    const std::string tail = " then\nprint('arm', op)\nelseif op == 2 then\nprint('two', x)\nelse\nprint('other', n)\nend\nreturn x\nend\nprint(run(1, 2, 3))";
    const auto [test, expected] = GENERATE(table<std::string, std::string>({
        {"op == 1 or op == n and (if x > 2 then note(x) else n) > 3", "== 1 or arg0 == arg1 and (if arg2 > 2 then note(arg2) else arg1) > 3"},
        {"op == n or (if x > 2 then note(x) else note(n) + 1)", "== arg1 or (if arg2 > 2 then note(arg2) else note(arg1) + 1)"},
        {"op == 1 or op == n and pick(x > 3 and note(x) or x) > 2", "== 1 or arg0 == arg1 and pick(arg2 > 3 and note(arg2) or arg2) > 2"},
        {"op == 1 or op == n and note((if x > 2 then note(x) else op) + 1) > 3",
         "== 1 or arg0 == arg1 and note((if arg2 > 2 then note(arg2) else arg0) + 1) > 3"},
    }));
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(head + test + tail, DecompilerFlags::AutoNameVariables, {1, 1});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find(expected + " then") != std::string::npos);
}

TEST_CASE("A constructor holds its fields and items whatever their values take", "[Decompiler][Tables]") {
    fuzz::EnableLuauFlags();
    const std::string constructor = GENERATE(
        "{ [callback(1)] = 5, callback(2) }", "{ callback(1), if arg1 then callback(2) else false, ... }",
        "{ [callback(1)] = 5, if arg1 then callback(2) else false, ... }", "{ if arg1 then callback(2) else false, [callback(1)] = 5, ... }",
        "{ [if arg1 then \"a\" else \"b\"] = callback(5), callback(1), title = callback(6), ... }",
        "{ callback(1), arg1 and callback(\"F\")({ [callback] = { arg1 and callback(2) } }), callback({ B = callback(3), C = callback(function() return 1 end), D = 2 }) }"
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        "local function f(callback, arg1, ...)\nlocal t = " + constructor + "\nreturn t, t\nend\nreturn f",
        DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments, {1, 1}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    std::string flat;
    for (const char c : result.decompilationOutput)
        if (!std::isspace(static_cast<unsigned char>(c)))
            flat += c;
    std::string expected;
    for (const char c : constructor)
        if (!std::isspace(static_cast<unsigned char>(c)))
            expected += c;
    std::erase(flat, ',');
    std::erase(expected, ',');
    CHECK(flat.find(expected) != std::string::npos);
}

TEST_CASE("A call inlined with constant arguments reads as the call", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    const std::string call = GENERATE(
        "expect(probe(1), 1, \"first\")", "expect(probe(1), nil, \"100%\")", "optional(probe(1))", "optional(probe(1), probe(2))",
        "optional(5, \"here\")", "optional(probe(1), probe(2), probe(3))", "print(probe(1) or label(\"a\", \"b\"))",
        "print(label(probe(1), \"%*\"))", "print(label(\"\", probe(1)))"
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        "local function expect(a, b, what)\nif a ~= b then\nerror(`{what}: {b}, not {a}`, 2)\nend\nprint(what)\nend\n"
        "local function label(kind, id)\nreturn `<{kind}:{id}>`\nend\n"
        "local function optional(id, name, unread)\nif id and name then\nprint(id, name)\nelse\nprint(\"no \" .. tostring(id))\nend\nend\n" +
            call + "\n",
        DecompilerFlags::AutoNameVariables | DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline, {2, 1}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find("\n" + call) != std::string::npos);
}

TEST_CASE("Tests that guard an assignment to an older variable read as one condition", "[Decompiler][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string test = GENERATE("n and x > 2", "x > 2 and n", "x > 2 and x < m.k", "x > 2 and m.k < x and n");
    const std::string head = GENERATE("", "local n = m()\n", "local n = false\n", "local n = 5\n");
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        "local function f(x, m, n)\n" + head + "if x and " + test + " then n = m end\nreturn n, m\nend\nreturn f", DecompilerFlags::AutoNameVariables, {1, 1}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    const auto &output = result.decompilationOutput;
    INFO(output);
    CHECK(output.find("if ") == output.rfind("if "));
}

TEST_CASE("A chunk whose blocks reuse registers keeps to the locals Luau allows", "[Decompiler][Scopes]") {
    fuzz::EnableLuauFlags();
    std::string source = "local out = {}\n";
    for (int at = 0; at < 48; ++at)
        source += std::format("local a{0} = #out + {0}\nlocal function f{0}() a{0} += 1 return a{0} end\n", at);
    for (int block = 0; block < 3; ++block) {
        source += "do\n";
        for (int at = 0; at < 60; ++at)
            source += std::format("local b{0} = f{1}() + {2}\nout[#out + 1] = function() b{0} += 1 return b{0} end\n", at, at % 48, block);
        source += "end\n";
    }
    source += "local s = 0\nfor _, f in out do s += f() + f() end\nprint(s)\n";
    Luau::CompileOptions options;
    options.optimizationLevel = 1;
    options.debugLevel = 1;
    REQUIRE(Luau::compile(source, options).front() != 0);
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(source, DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments, {1, 1});
    REQUIRE(result.resultCode == DecompileResult::Success);
    const auto compiled = Luau::compile(result.decompilationOutput, options);
    INFO((compiled.front() ? std::string{} : compiled));
    REQUIRE(compiled.front() != 0);
    const auto prelude = Luau::compile("");
    CHECK(fuzz::RunLuauTrace(compiled, prelude).trace == fuzz::RunLuauTrace(Luau::compile(source, options), prelude).trace);
    size_t blocks = 0;
    for (size_t at = 0; (at = result.decompilationOutput.find("\ndo\n", at)) != std::string::npos; ++at)
        ++blocks;
    CHECK(blocks == 1);
}

TEST_CASE("Locals still used are declared ahead of the block that takes the finished ones along", "[Decompiler][Scopes]") {
    using Expr = std::shared_ptr<Expression>;
    const auto name = [](const std::string &text) -> Expr { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text)); };
    const auto call = [&](const std::string &callee, std::vector<Expr> arguments, std::vector<Expr> results = {}) {
        auto node = Fission::MakeShared<CallExpressionNode>(name(callee), std::move(arguments), std::move(results), false, false);
        node->bIsLocalDeclaration = !node->rets.empty();
        return Fission::MakeShared<ExpressionStatementNode>(node);
    };
    // each local is read once the next one is there, so no block can end between two
    std::vector<std::shared_ptr<Statement>> statements;
    for (int at = 0; at < 300; ++at) {
        const auto local = std::format("v{}", at);
        if (at % 3 == 0)
            statements.push_back(call("tostring", {Fission::MakeShared<NumberLiteralNode>(at)}, {name(local)}));
        else
            statements.push_back(Fission::MakeShared<VariableDeclarationNode>(name(local), Fission::MakeShared<NumberLiteralNode>(at)));
        if (at > 0)
            statements.push_back(call("print", {name(std::format("v{}", at - 1))}));
    }
    statements.push_back(call("print", {name("v299")}));
    for (int at = 0; at < 300; at += 5)
        statements.push_back(call("print", {name(std::format("v{}", at))}));

    const Fission::ScopeMap names{statements};
    LocalLimiter{names}.Run(statements);
    RootNode root{statements};
    const auto output = SourceGenerator{}.GenerateSource(&root);
    INFO(output);
    const auto compiled = Luau::compile(output);
    INFO((compiled.front() ? std::string{} : compiled));
    REQUIRE(compiled.front() != 0);
    std::string expected;
    const auto printed = [&](int at) { expected += at % 3 == 0 ? std::format("\"{}\"\n", at) : std::format("{}\n", at); };
    for (int at = 0; at < 300; ++at)
        printed(at);
    for (int at = 0; at < 300; at += 5)
        printed(at);
    CHECK(fuzz::RunLuauTrace(compiled, Luau::compile("")).trace == expected);
    CHECK(std::ranges::count_if(statements, [](const auto &statement) { return NodeAs<BlockStatementNode>(statement) != nullptr; }) == 1);
}

TEST_CASE("Scopes that need nothing moved are closed before any local is declared ahead", "[Decompiler][Scopes]") {
    using Expr = std::shared_ptr<Expression>;
    const auto name = [](const std::string &text) -> Expr { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text)); };
    const auto print = [&](const std::string &local) {
        return Fission::MakeShared<ExpressionStatementNode>(
            Fission::MakeShared<CallExpressionNode>(name("print"), std::vector<Expr>{name(local)}, std::vector<Expr>{}, false, false)
        );
    };
    std::vector<std::shared_ptr<Statement>> statements;
    std::string expected;
    // every fourth local is done with right away, the rest are read at the end
    for (int at = 0; at < 240; ++at) {
        const auto local = std::format("v{}", at);
        statements.push_back(Fission::MakeShared<VariableDeclarationNode>(name(local), Fission::MakeShared<NumberLiteralNode>(at)));
        if (at % 4 == 0) {
            statements.push_back(print(local));
            expected += std::format("{}\n", at);
        }
    }
    for (int at = 0; at < 240; ++at)
        if (at % 4 != 0) {
            statements.push_back(print(std::format("v{}", at)));
            expected += std::format("{}\n", at);
        }

    const Fission::ScopeMap names{statements};
    LocalLimiter{names}.Run(statements);
    RootNode root{statements};
    const auto output = SourceGenerator{}.GenerateSource(&root);
    INFO(output);
    const auto compiled = Luau::compile(output);
    REQUIRE(compiled.front() != 0);
    CHECK(fuzz::RunLuauTrace(compiled, Luau::compile("")).trace == expected);
    CHECK(output.contains("\ndo\n"));
    CHECK(std::ranges::none_of(statements, [](const auto &statement) {
        const auto *declaration = NodeAs<VariableDeclarationNode>(statement);
        return declaration && !declaration->value;
    }));
}

// Each jump to a loop's jump back goes back itself, as tools that write bytecode have it.
static size_t JumpBackDirectly(std::string &bytecode) {
    Deserializer deserializer;
    const auto program = deserializer.Deserialize(bytecode);
    REQUIRE(program.has_value());
    size_t changed = 0;
    for (const auto &function : program->functions) {
        const auto &code = function.instructions;
        for (size_t at = 0; at < code.size(); at += static_cast<size_t>(code[at].GetOpCodeSize())) {
            const size_t target = at + 1 + static_cast<size_t>(static_cast<ptrdiff_t>(code[at].GetD()));
            if (code[at].GetOpCode() != LOP_JUMP || target >= code.size() || code[target].GetOpCode() != LOP_JUMPBACK)
                continue;
            const auto back = static_cast<ptrdiff_t>(target) + code[target].GetD() - static_cast<ptrdiff_t>(at);
            const uint32_t jump = static_cast<uint32_t>(LOP_JUMPBACK) | static_cast<uint32_t>(back) << 16;
            std::memcpy(bytecode.data() + function.instructionOffset + at * sizeof(jump), &jump, sizeof(jump));
            ++changed;
        }
    }
    return changed;
}

TEST_CASE("Behaviour corpus: every program runs as it did with a jump back of its own for each `continue`", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    const auto file = GENERATE(from_range(Corpora()));
    const auto prelude = Luau::compile("");
    constexpr std::array<std::pair<int, int>, 3> kLevels{{{0, 0}, {1, 0}, {2, 1}}};
    Decompiler decompiler;
    for (const auto &[name, source] : Programs(file))
        for (const auto &[optimization, debug] : kLevels) {
            const Luau::CompileOptions options{optimization, debug};
            auto bytecode = Luau::compile(source, options);
            if (JumpBackDirectly(bytecode) == 0)
                continue;
            INFO(file.filename().string() << ": " << name << " at O" << optimization << " g" << debug << "\n" << source);
            const auto expected = fuzz::RunLuauTrace(bytecode, prelude);
            REQUIRE(expected.status != fuzz::SemTrace::Status::LoadFailed);
            REQUIRE(expected.status != fuzz::SemTrace::Status::Timeout);
            const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline);
            REQUIRE(result.resultCode == DecompileResult::Success);
            INFO("decompiled:\n" << result.decompilationOutput);
            const auto actual = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
            CHECK(actual.status == expected.status);
            CHECK(actual.trace == expected.trace);
        }
}

TEST_CASE("A decompiler prints a program the same whatever it decompiled before", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    constexpr auto kFlags = DecompilerFlags::AutoNameVariables;
    Decompiler used;
    for (const auto &file : Corpora())
        for (const auto &[name, source] : Programs(file)) {
            INFO(file.filename().string() << ": " << name);
            Decompiler fresh;
            CHECK(used.DecompileTestCode(source, kFlags, {1, 0}).decompilationOutput == fresh.DecompileTestCode(source, kFlags, {1, 0}).decompilationOutput);
        }
}

TEST_CASE("Function bodies shared by the calls inlined around them stand ahead of what calls them", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    std::string head = "local function run(a)\n", tail;
    for (int i = 0; i < 40; ++i) {
        const auto n = std::to_string(i);
        head += "local v" + n + " = a + " + n + "\nlocal function f" + n + "()\n";
        tail = "return a\nend\na = f" + n + "()\n" + tail;
    }
    const auto source = head + "a = v3 + v39\n" + tail + "return a\nend\nprint(run(1))";
    const Luau::CompileOptions options{2, 0};
    const auto compiled = Luau::compile(source, options), prelude = Luau::compile("");
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(source, DecompilerFlags::AutoNameVariables, options);
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(result.decompilationOutput.find("impl_") != std::string::npos);
    CHECK(result.errorMessage.empty());
    CHECK(fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude).trace == fuzz::RunLuauTrace(compiled, prelude).trace);
}

TEST_CASE("Code beside an inlined body or a call reads back as written", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    const std::string code = GENERATE(
        "return a.x == 0 and f() == 5\n", "return (a.x == 0 or f() == 5) and f() ~= 1\n", "return a.x == 0 and not f()\n",
        "for _, v in pairs({ a = x, b = y }) do\n    check(v)\nend\n", "for _, v in ipairs({ x, y }) do\n    check(v)\nend\n",
        "local function send(id, state)\n    if not ready[id] then\n        return false\n    end\n    post(id, state)\n    return true\nend\n"
        "send(a, b or \"state\")\nsend(a, b)\n",
        "local function plain(id)\n    return not secret(id)\nend\n"
        "local function text(id)\n    return plain(id) and type(id) == \"string\"\nend\nif text(a) and text(b) then\n    use(a, b)\nend\n",
        "local function pick(id)\n    local script\n    if id == 1 then\n        script = f(id)\n        if not script then\n            fail(id)\n"
        "            return\n        end\n    else\n        script = g(id)\n    end\n    run(script, id)\n    note(id)\nend\nreturn pick\n",
        "local function inside(x, y)\n    if x < 0 or y < x then\n        return false\n    end\n    return at(x) ~= 0\nend\n"
        "local function step(x, y)\n    if not inside(x + 1, y) or not inside(x, y + 1) then\n        return -1\n    end\n    return x\nend\nreturn step\n",
        "local function make(class, name)\n    const made = new(class)\n    made.Name = name\n    return made\nend\n"
        "local function block(name, class)\n    const part = make(class or \"Part\", name)\n    part.Size = 5\n    return part\nend\n"
        "block(\"a\")\nblock(\"b\", \"Wedge\")\nblock(\"c\", kind)\n",
        "const bxor = bit32.bxor\nconst rshift = bit32.rshift\nlocal function f(x, y)\n    return bxor(x, y)\nend\n"
        "local function mix(func, a, b, s)\n    a = a + func(b, a) + 5\n    return rshift(a, 32 - s) * b\nend\n"
        "local function go(a, b)\n    a = mix(f, a, b, 7)\n    return a\nend\nreturn go\n",
        "const on = game == nil\nconst lib = if on then require(\"lib\") else nil\nconst create = if on then lib.New else fallback\n"
        "local function make(x)\n    return create(x)\nend\nmake(lib)\n",
        "local function show(v: string)\n    if type(v) == \"string\" then\n        return `\"{v}\"`\n    end\n"
        "    return tostring(v) .. describe(v)\nend\nlocal function check(cond: boolean, message: string, want: string, got: string)\n"
        "    if not cond then\n        local text = message\n        if want ~= nil or got ~= nil then\n"
        "            text = `{text}\\n{show(want)}\\n{show(got or value)}`\n        end\n        error(text, 3)\n    end\nend\n"
        "check(value ~= nil, \"exist\", \"some\", \"none\")\ncheck(value == nil, \"none\", \"nil\", value)\ncheck(value == x, \"equal\", x, value)\n",
        "local function scaled(low: number, high: number, by: number)\n    const part = next(by) * 4\n"
        "    return low + (high - low) * (by + part * 2)\nend\nuse(scaled(-1, 1, x))\nuse(scaled(0, 8, y))\n",
        "local function ended(store, t)\n    store.last = t\n    note(store, t)\nend\nlocal function fire(store: any, handler: (...any) -> ...any)\n"
        "    if store.deferred then\n        push(store.queue, handler)\n    else\n        handler()\n    end\nend\n"
        "local function up(store: any, t: any, first: boolean)\n    local function inner()\n        ended(store, t)\n    end\n"
        "    local function outer()\n        note(store.last, t)\n    end\n    if first then\n        fire(store, outer)\n"
        "        fire(store, inner)\n    else\n        fire(store, inner)\n        fire(store, outer)\n    end\nend\nup(a, x)\nup(b, y, true)\n",
        "local function shade(name: string, r: number, g: number, b: number)\n    if theme then\n        const x, y, z = theme.pick(name)\n"
        "        if x then\n            note(x, y, z)\n            return x, y, z\n        end\n        note(name)\n    end\n    return r, g, b\n"
        "end\nuse(shade(\"muted\", 0.5, 0.25, 0.75))\nlocal r\nlocal g\nlocal b\nif good then\n    r, g, b = shade(\"ok\", 1, 2, 3)\n"
        "elseif bad then\n    r, g, b = shade(\"bad\", 3, 2, 1)\nend\nuse(r, g, b)\n",
        "local function total(list: any, count: number)\n    local sum = 0\n    for i = 1, count do\n        sum += list[i] or 0\n    end\n"
        "    return sum\nend\nlocal function mean(list: any, count: number)\n    return total(list, count) / count\nend\n"
        "use(total(a, 3), mean(b, 2))\nuse(mean(a, 4))\n",
        "local function show(name, text)\n    note(name, text)\nend\nlocal function pass(name, value)\n    if value > 2 then\n        show(name .. \"!\", value)\n"
        "    else\n        show(name, value)\n    end\nend\npass(\"a\", x)\npass(\"b\", y)\n",
        "return function(v)\n    if v == 0 then\n        see(\"zero\")\n        return\n    end\n    if v < 0 then\n        see(\"below\")\n"
        "    elseif v < 5 then\n        see(\"few\")\n    else\n        see(\"many\")\n    end\nend\n",
        "return function(given, make)\n    const made = given or make(function()\n        return given\n    end)\n    see(made)\n    return made\nend\n"
    );
    Decompiler decompiler;
    const auto result =
        decompiler.DecompileTestCode(code, DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline, {2, 2});
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(std::regex_replace(result.decompilationOutput, std::regex("\\n+"), "\n") == code);
}

TEST_CASE("Results of a call in registers a loop freed are new locals", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        "local function pair(x)\nreturn x % 9, (x * 3 + 1) % 9\nend\nwhile c(s) do\nlocal a, b = h(f)\ns = g(a, b, b)\nend\nlocal p, q = pair(s)\nt = q or 4\n",
        DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline, {2, 1}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(std::regex_search(result.decompilationOutput, std::regex(R"(\n(local|const) \w+[^\n]*, \w+[^\n]* = pair\(s\))")));
}

TEST_CASE("Loops left early and lists of chosen values read back as written", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    const auto optimization = GENERATE(1, 2);
    const std::string code = GENERATE(
        "local function kind(t)\n    local ok = true\n    local n = 0\n    for k in pairs(t) do\n        n += 1\n"
        "        if type(k) ~= \"number\" or k < 1 then\n            ok = false\n            break\n        end\n    end\n"
        "    if ok then\n        return \"list\", n\n    end\n    return \"map\"\nend\nreturn kind\n",
        "return function(t, limit)\n    local fine = true\n    for i, v in t do\n        if v == nil then\n"
        "            fine = false\n            break\n        end\n        if v > limit then\n            see(i)\n"
        "            fine = false\n            break\n        end\n    end\n    if fine then\n        see(t)\n    else\n"
        "        see(limit)\n    end\nend\n",
        "return function(t, key)\n    local at\n    local found = false\n    for i, v in t do\n        if v == key then\n"
        "            at = i\n            found = true\n            break\n        end\n    end\n    if not found then\n"
        "        at = -1\n    end\n    see(at)\nend\n",
        "return function(t, stop)\n    for i, v in t do\n        see(i)\n        if v == stop and i > 1 then\n"
        "            see(v)\n            note(i, v)\n            break\n        end\n    end\n    see(t)\nend\n",
        "return function(t, ready)\n    while ready() do\n        if t.a or t.b then\n            see(t)\n            break\n"
        "        end\n    end\n    see(ready)\nend\n",
        "return function(t)\n    for i = 1, #t do\n        if t[i] ~= nil and not t[i].x then\n            see(t[i])\n            break\n        end\n"
        "    end\n    see(t)\nend\n",
        "return function(p, wrap, make)\n    const list = {\n        wrap(p.a, 1),\n"
        "        p.Stroke and make(\"s\")({ Mode = p.Mode, Color = wrap(p.Stroke, p.Time) }),\n        wrap(p.b, 2),\n    }\n"
        "    return list, make(\"f\", list)\nend\n",
        "return function(player, tr)\n    const rows = {\n"
        "        ui.button({ glyph = \"prev\", enabled = player.prev ~= false }),\n        ui.button({\n"
        "            glyph = player.on and \"pause\" or \"play\",\n"
        "            tip = player.on and tr(\"pause\") or tr(\"play\"),\n            onClick = function()\n"
        "                send(\"toggle\")\n            end,\n        }),\n        ui.button({ glyph = \"next\" }),\n    }\n"
        "    return ui.row({ gap = 4 }, rows)\nend\n",
        "return function(f, g)\n    const list = { f(), (g()) }\n    const rest = table.pack(f(1))\n"
        "    table.move(rest, 1, rest.n, 3, list)\n    return list\nend\n",
        "const M = { on = nil }\nfunction M.start()\n    M.on = true\nend\nreturn M\n"
    );
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        code, DecompilerFlags::VanillaEnvironment | DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops, {optimization, 2}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(std::regex_replace(result.decompilationOutput, std::regex("\\n+"), "\n") == code);
}

TEST_CASE("Without line info a helper given constants is still a call", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    const auto [body, calls] = GENERATE(table<std::string, std::string>({
        {"if a ~= b then\nerror(`{w}: wanted {b}, not {a}`, 2)\nend", "check(f(1), \"a\", \"x\")\ncheck(f(2), 11, \"y\")\ncheck(f(3), nil, \"z\")\n"},
        {"if a == b then\nreturn\nend\nfail(w, a)", "check(f(1), true, \"x\")\ncheck(f(2), \"b\", g)\ncheck(f(3), g, \"z\")\n"},
    }));
    const std::string code = "local function check(a, b, w)\n" + body + "\nend\n" + calls + "done()\n";
    INFO(code);
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(code, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline, {2, 0});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    const std::regex call(R"(\n(anon_\w+)\(f\(\d\), )");
    CHECK(std::distance(std::sregex_iterator(result.decompilationOutput.begin(), result.decompilationOutput.end(), call), {}) == 3);
}

// how often each local function of the output is called, in the order they are declared
static std::vector<int> CallsOfLocals(const std::string &code) {
    std::vector<int> calls;
    const std::regex declared(R"(local function (\w+)\()");
    for (auto found = std::sregex_iterator(code.begin(), code.end(), declared); found != std::sregex_iterator(); ++found) {
        const std::regex call("\\b" + (*found)[1].str() + "\\(");
        calls.push_back(static_cast<int>(std::distance(std::sregex_iterator(code.begin(), code.end(), call), {})) - 1);
    }
    return calls;
}

TEST_CASE("Without line info a helper is a call whatever its arguments settle", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    const auto [what, code, calls] = GENERATE(table<std::string, std::string, std::vector<int>>({
        {"a constant in the table it builds",
         "local function add(id, extra)\nlocal t = { id = id }\nif extra then\nt.x = extra\nend\nitems[id] = t\nend\nadd(1, s.x)\nadd(2, s.y)\nadd(\"k\", s.z)\n",
         {3}},
        {"constants among the fields of a node",
         "local function node(kind, size)\nlocal n = { size = size, kind = kind }\nn.next = s.head\ns.head = n\nreturn n\nend\nlocal a = node(\"box\", s.w)\n"
         "local b = node(\"ball\", 4)\nuse(a, b)\n",
         {2}},
        {"tables written out by hand", "local function add(id, x)\nitems[id] = { id = id, x = x }\nlog(id)\nend\nitems[1] = { id = 2, x = s.x }\nlog(1)\nitems[3] = { id = 3 }\nlog(3)\n", {0}},
        {"a default left out",
         "local function load(id, parent)\nlocal ok, value = pcall(s.Load, s, id)\nif ok and value then\nvalue.Parent = parent or s.Home\nelse\nprint(\"no \" .. id)\nend\nend\n"
         "return function()\nload(11)\nload(12)\nload(13, s.Other)\nend\n",
         {3}},
        {"flags", "local function say(text, loud)\nif loud then\ns:Beep()\nend\nprint(s.name, text)\nend\nsay(s.a)\nsay(s.b, true)\nsay(s.c, false)\nsay(s.d, s.e)\n", {4}},
        {"a kind", "local function show(text, kind)\nif kind == \"error\" then\nwarn(text)\ns.n += 1\nelse\nprint(text)\nend\ns.last = text\nend\nshow(s.a, \"error\")\nshow(s.b, \"info\")\n"
                   "show(s.c, s.k)\n",
         {3}},
        {"a number compared", "local function put(x, n)\nif n > 3 then\ns.big(x)\nelse\ns.small(x, n)\nend\ns.total += n\nend\nput(s.a, 5)\nput(s.b, 2)\nput(s.c, s.n)\n", {3}},
        {"code that only starts alike", "local function say(text, loud)\nif loud then\ns:Beep()\nend\nprint(s.name, text)\nend\nif s.x then\ns:Beep()\nend\nprint(s.name)\nsay(s.d, s.e)\n", {1}},
        {"an early return, called last",
         "local busy = false\nlocal function ask(c)\nif busy or c.id == 0 then\nreturn\nend\nbusy = true\nsend(c)\nend\nreturn function(c)\nif c.ready then\nask(c)\nend\nend, "
         "function(c)\nif c.ready then\nask(c)\nelse\nwait(c)\nend\nend\n",
         {2}},
        {"helpers in helpers",
         "local function make(class, name, parent)\nlocal c = Instance.new(class)\nc.Name = name\nc.Parent = parent\nreturn c\nend\nlocal function block(parent, name, size, color, class, solid)\n"
         "local p = make(class or \"Part\", name, parent)\np.Size = size\np.Color = s.colors[color]\np.CanCollide = solid == true\np.CanQuery = solid == true\nreturn p\nend\n"
         "local a = block(s, \"a\", s.x, \"red\")\nblock(s, \"b\", s.y, \"blue\")\nblock(a, \"c\", s.z, \"red\", \"Wedge\", true)\nreturn a\n",
         {1, 3}},
        {"a helper also passed on",
         "local function watch(m)\nif not m:IsA(\"Model\") then\nreturn\nend\nm:Changed(\"a\"):Connect(function()\nprint(m)\nend)\nend\ns.Added:Connect(watch)\nfor _, m in s:GetChildren() do\n"
         "watch(m)\nend\n",
         {1}},
        {"half of a helper also passed on",
         "local function stop(h)\nif s.on then\ns.on:Disconnect()\ns.on = nil\nend\nif h then\nh.Stand = false\nh:ChangeState(s.state)\nend\nend\ns.Left:Connect(stop)\nreturn function()\nif s.on "
         "then\ns.on:Disconnect()\ns.on = nil\nend\nend\n",
         {0}},
    }));
    const std::string source = "local s, items = ...\n" + code;
    INFO(what << "\n" << source);
    Decompiler decompiler;
    const auto result =
        decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline | DecompilerFlags::OptimizeIR, {2, 0});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(CallsOfLocals(result.decompilationOutput) == calls);
}

TEST_CASE("A list does not name a table made after it", "[Decompiler][Tables]") {
    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        "local function row(k, p, c)\nreturn { k = k, p = p, c = if c and #c > 0 then c else nil }\nend\nlocal list = {\n"
        "row(\"row\", { row(\"icon\", { key = \"a\", name = if folded then \"x\" else \"y\" }) }),\nrow(\"row\", { key = \"b\" }, {}),\n}\n",
        DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR | DecompilerFlags::FissionDebugNotes, {2, 0}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK_FALSE(result.debugNotes.contains("set aside"));
}

static std::string Output(const std::string &source, int optimization, int debug) {
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        source, DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops, {optimization, debug}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    return result.decompilationOutput;
}

TEST_CASE("A chosen value is one expression wherever it stands", "[Decompiler][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string value = GENERATE(
        "c and f(1) or d and \"w\" or f(2)", "c and p.q or d and \"w\" or a:m()", "c and f(1) or p.v and f(2) or d and \"u\" or f(3)",
        "c == 1 or n > 1 and (d and p.m or {}) or c and f(n) or 5", "d and ((c or n > 2) and (n > 2 and `<{n}>` or \"w\") or f(1))",
        "not c or c == 1 and (p.z and 5 or p.q) or `{n}`", "f(n) and (#t == 0 or \"x\" .. n) or d and (not c and \"w\" or p.q) or a:m()"
    );
    const std::string place = GENERATE("print({ x = @, y = 1 })", "t.x = @", "print(@, 1)", "for i = 1, n do\nt[i] = @\nend", "print({ f({}), @, f(4) })");
    const auto [optimization, debug] = GENERATE(std::pair{2, 0}, std::pair{1, 1});
    const std::string source = "return function(n, c, d, t, a, p, f)\n" + std::string(place).replace(place.find('@'), 1, value) + "\nend\n";
    const auto output = Output(source, optimization, debug);
    INFO(source << "\n" << output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(\b(if|local|const)\b)")));
}

TEST_CASE("Statements choosing a local's value stay statements", "[Decompiler][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(
        "local y\nif c then\ny = f(1)\nend\nif not y then\nif d then\ny = \"k\"\nelse\ny = f(2)\nend\nend\nprint(y, y)",
        "local y = f(1)\nif not y then\nif d then\ny = f(3)\nelse\ny = f(2)\nend\nprint(1)\nend\nprint(y, y)"
    );
    const auto output = Output("return function(c, d, f)\n" + body + "\nend\n", 2, GENERATE(0, 1));
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(if not \w+ then)")));
}

TEST_CASE("What a rebuilt call is given stands in it unless a local held it", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    const auto [code, expected] = GENERATE(table<std::string, std::string>({
        {"return { at(p, V.new(a, 0, b)), at(p, V.new(a, 1, b)), 1 }", R"(return \{\s*\w+\(p, V\.new\(a, 0, b\)\),\s*\w+\(p, V\.new\(a, 1, b\)\),\s*1,?\s*\})"},
        {"f(at(p.q, V.new(a, 0, b)), 1)", R"(\nf\(\w+\(p\.q, V\.new\(a, 0, b\)\), 1\))"},
        {"local x = at(p, g(b))\nreturn { x.y }", R"((const|local) \w+ = \w+\(p, g\(b\)\))"},
        {"local c = g(p)\nlocal x = at(c, g(b))\nreturn { x.y }", R"((const|local) (\w+) = g\(p\)\s+(const|local) \w+ = \w+\(\2, g\(b\)\))"},
        {"local c = g(p)\nlocal d = g(b)\nlocal x = at(c, d)\nreturn { x.y }",
         R"((const|local) (\w+) = g\(p\)\s+(const|local) (\w+) = g\(b\)\s+(const|local) \w+ = \w+\(\2, \4\))"},
    }));
    const auto output = Output("local at = function(p, v)\nreturn p.cf:World(v)\nend\n" + code, 2, 0);
    INFO(output);
    CHECK(std::regex_search(output, std::regex(expected)));
}

TEST_CASE("A list of calls reads as written whatever its items choose", "[Decompiler][Tables]") {
    fuzz::EnableLuauFlags();
    const std::string code = GENERATE(
        "local d = { u.r({ u.g({ c = q and \"p\" or o and \"e\" or \"s\" }), u.l({ t = k.t or tr(\"x\") }) }), u.l({ c = o and oc or \"v\" }) }\nreturn d",
        "g(k.b({ v = ed and 1 or w() }))\nf(1, ed and 2 or w())",
        "local c = {}\ntable.insert(c, k.b({ v = \"p\", t = ed and tr(\"a\") or tr(\"b\") }))\n"
        "return { k.l({ t = ed and tr(\"c\") or tr(\"d\"), w = 1 }), k.r({ g = 1 }, c) }",
        "local c = { k.l({}), k.r({ g = 1 }, { k.t({ x = q, e = not q and m() == \"s\", on = function() f(q) end }), k.l({ t = 1 }) }) }\n"
        "for i, fan in ipairs(fans) do\nlocal n = fan.index or i - 1\ntable.insert(c, h(n, n))\nend\nreturn c"
    );
    const auto output = Output(code, 2, GENERATE(0, 1));
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(table\.pack|table\.move|= nil|\bif\b|\] = )")));
}

TEST_CASE("A counting loop that ends an arm is a counting loop", "[Decompiler][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(
        "if t.on then\nfor i = 1, n do\ng(n)\nend\nelse\ns.last = n\nend", "if t.on then\nfor i = n, 1, -1 do\ng(i)\nend\nelseif t.b then\ng(1)\nend",
        "if t.a then\ng(2)\nelse\nfor i = 1, n do\nif t[i] then\ng(i)\nend\nend\nend"
    );
    const auto output = Output("return function(t, n, g)\n" + body + "\nend\n", GENERATE(1, 2), GENERATE(0, 1));
    INFO(output);
    CHECK(output.contains("for i = "));
    CHECK_FALSE(output.contains("repeat"));
}

TEST_CASE("A store nobody reads goes to the variable that is there", "[Decompiler][Naming]") {
    fuzz::EnableLuauFlags();
    const std::string head = "return function(list, by)\nlocal at = 1\nlocal best = g(list[1], by)\n";
    const int debug = GENERATE(0, 1);
    const auto once = Output(head + "local d = g(list[2], by)\nif d > best then\nbest = d\nat = 2\nend\nreturn list[at]\nend\n", 2, debug);
    INFO(once);
    CHECK_FALSE(std::regex_search(once, std::regex(R"(then\s+(const|local))")));
    const auto unrolled = Output(head + "for i = 2, 3 do\nlocal d = g(list[i], by)\nif d > best then\nbest = d\nat = i\nend\nend\nreturn list[at]\nend\n", 2, 1);
    INFO(unrolled);
    CHECK(unrolled.contains("for i = 2, 3 do"));
}

TEST_CASE("The value an inlined search ends with needs no flag", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(
        "local function free(ids)\nfor _, id in ids do\nif busy[id] then\nreturn false\nend\nend\nreturn true\nend\nfor _, v in items do\nif free(v) then\n"
        "use(v)\nend\nnote(v)\nend\n",
        DecompilerFlags::OmitFissionComments, {2, 0}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK_FALSE(result.decompilationOutput.contains("__fission"));
    CHECK(std::regex_search(result.decompilationOutput, std::regex(R"(local (\w+)(: boolean)? = true\s+for [^\n]+\s+if [^\n]+\s+\1 = false\s+break\s+end\s+end)")));
}

TEST_CASE("A search left early inside guards is no loop around them", "[Decompiler][Behaviour][Loops]") {
    const std::string pairs = R"LUA(local function mark(node, find, out)
    out[1] = "start"
    if node ~= nil and node.parent ~= nil then
        local body = find(node)
        if body ~= nil and body.parent ~= nil then
            for _, kid in body.kids do
                if kid.lit then
                    out[2] = kid.name
                    break
                end
            end
        end
    end
    out[3] = "end"
end
return mark)LUA";
    const std::string counted = R"LUA(local function hole(list, limitOf, out)
    if list and list.on then
        local limit = limitOf(list)
        if limit and limit > 0 then
            local at = 0
            while at < limit do
                at += 1
                if list[at] == nil then
                    out.hole = at
                    break
                end
            end
        end
    end
    out.over = true
end
return hole)LUA";
    for (const std::string &source : {pairs, counted})
        for (const int optimization : {1, 2})
            for (const int debug : {0, 1}) {
                const std::string output = Output(source, optimization, debug);
                INFO(output);
                CHECK(output.find("repeat") == std::string::npos);
            }
}

TEST_CASE("A local is named after its value wherever the value is given", "[Decompiler][Naming]") {
    const std::string source = R"LUA(local TweenService = game:GetService("TweenService")
return function(model, info, kits)
    if model ~= nil then
        local a = model:FindFirstChild("Left Arm") or model:FindFirstChild("Torso")
        local b = model.Leader or model:Ask()
        local c = model and model.Humanoid
        local d = kits.Swords.Blade:Clone()
        local e = Instance.new("Highlight")
        local f = TweenService:Create(d, info, { Size = 1 })
        local g = kits.makeButton():setName("Submit"):setOrder(3)
        local h = kits.createTimer(model, 4)
        local i = Color3.fromRGB(1, 2, 3)
        e.FillColor = i
        e.OutlineColor = kits.mix(i)
        while b.ready do
            local j = kits.findTarget(b, c)
            j.hits = j.hits + 1
            b.last = j.hits
        end
        f:Play(b, c, d, a) f:Wait(b, c, d, a) g:show(h) g:hide(h) h:stop(e) e:stop(h)
    end
end)LUA";
    const int debug = GENERATE(0, 1);
    const std::string output = Output(source, 1, debug);
    INFO(output);
    for (const char *line : {"leader = ", "humanoid = ", "blade = ", "highlight = ", "tween = ", "submit = ", "timer = ", "fillColor = ", "target = "})
        CHECK(output.contains(line));
}

TEST_CASE("Values of several names name no local", "[Decompiler][Naming]") {
    const std::string source = R"LUA(return function(state, other)
    local a
    if state.big then
        a = state.Boss
    else
        a = state.Minion
    end
    a:hit(a.power) a:hit(a.power)
    local b = state.shown or other.forced
    print(b) print(b)
    local c
    if b then
        c = other:GetWinner()
    else
        c = other:GetLoser()
    end
    c:hit(c.power) c:hit(c.power)
end)LUA";
    const std::string output = Output(source, 1, 1);
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(^\s*((local|const) )?(boss|minion|shown|forced|winner|loser)\b)", std::regex::multiline)));
}

TEST_CASE("A rebuilt call stands in the operator that reads it", "[Decompiler][Inlining]") {
    fuzz::EnableLuauFlags();
    const std::string helper = "local function read(v)\nlog.last = v\nreturn v.x\nend\n";
    const std::string output = Output(
        helper + "return function(n, d, t)\ng(n)\nt.b = read(d) or n\nt.c = read(n) + 1\nif d then\nt.d = read(t) and d\nend\nreturn read(n) or d\nend\n", 2, 1
    );
    INFO(output);
    CHECK(std::regex_search(output, std::regex(R"(\.b = read\(\w+\) or \w+)")));
    CHECK(std::regex_search(output, std::regex(R"(\.c = read\(\w+\) \+ 1)")));
    CHECK(std::regex_search(output, std::regex(R"(\.d = read\(\w+\) and \w+)")));
    CHECK(std::regex_search(output, std::regex(R"(return read\(\w+\) or \w+)")));
    // read twice, the result was a local
    const std::string kept = Output(helper + "return function(n, d)\ng(n)\nlocal r = read(d)\nlocal s = r or n\nprint(r, s)\nend\n", 2, 1);
    INFO(kept);
    CHECK(std::regex_search(kept, std::regex(R"(const (\w+) = read\(\w+\)\s+const \w+ = \1 or)")));
}

TEST_CASE("A chosen value is given where its local is declared or set", "[Decompiler][Conditions][Scopes]") {
    const int debug = GENERATE(0, 1);
    const std::string captured = Output(
        "return function(a, b, run)\nlocal flat = a and a.Flat or false\nlocal style = b and b.Style or run(1)\nrun(function()\nreturn flat, style\nend)\nend\n", 1,
        debug
    );
    INFO(captured);
    CHECK(captured.contains("const flat = "));
    CHECK(captured.contains("const style = "));

    const std::string assigned = Output(
        "return function(a, run)\nlocal x = 5\nfor i = 1, 3 do\nx = a and a.v or 1\nrun(x)\nend\nrun(function()\nx += 1\nend)\nx = a and a.w or run(2)\nrun(x)\nend\n",
        1, debug
    );
    INFO(assigned);
    CHECK(std::regex_search(assigned, std::regex(R"(\n\s*(\w+) = \w+ and \w+\.v or 1\n[^=]*\n\s*\1 \+= 1\n[^=]*\n\s*\1 = \w+ and \w+\.w or \w+\(2\)\n)")));

    // captured before its value, the local was declared ahead of it
    const std::string ahead = Output(
        "return function(a, run)\nlocal x\nx = a and a.v or 1\nrun(function()\nreturn x\nend)\nend\n", 1, debug
    );
    INFO(ahead);
    CHECK(std::regex_search(ahead, std::regex(R"(local (\w+)\n\s*\1 = \w+ and \w+\.v or 1\n)")));
}

TEST_CASE("A register an outer local left goes to a loop's own local", "[Decompiler][Naming][Loops]") {
    const int optimization = GENERATE(1, 2);
    const std::string counted = Output(
        "return function(list, t, run)\nlocal n = 0\nfor _, v in list do\nn += 1\nend\nif n <= 0 then\nrun(0)\nreturn\nend\n"
        "for _, v in list do\nlocal key = tostring(v)\nif t[key] then\nrun(t[key], key)\nend\nend\nend\n",
        optimization, 0
    );
    INFO(counted);
    CHECK(std::regex_search(counted, std::regex(R"(const \w+ = tostring\(v\))")));

    const std::string guarded = Output(
        "return function(run, t)\nlocal first = run(1)\nrun(first, first)\nwhile run() do\nif t.big then\nlocal second = run(2)\nrun(second, second)\n"
        "else\nlocal third = run(3)\nrun(third, third, 1)\nend\nend\nend\n",
        optimization, 0
    );
    INFO(guarded);
    CHECK(std::regex_search(guarded, std::regex(R"(const \w+ = \w+\(1\))")));
    CHECK(std::regex_search(guarded, std::regex(R"(const \w+ = \w+\(2\))")));
    CHECK(std::regex_search(guarded, std::regex(R"(const \w+ = \w+\(3\))")));

    // read after the loop, or by its next pass, the variable is the outer one
    const std::string kept = Output(
        "return function(list, f, use)\nlocal last = f(0)\nuse(last)\nfor _, v in list do\nlast = f(v)\nuse(last)\nend\nuse(last, 1)\n"
        "local sum = f(1)\nuse(sum)\nfor _, v in list do\nsum = f(v, sum)\nuse(sum)\nend\nend\n",
        optimization, 0
    );
    INFO(kept);
    CHECK(std::regex_search(kept, std::regex(R"(\n\s*(\w+) = \w+\(v\)\n)")));
    CHECK(std::regex_search(kept, std::regex(R"(\n\s*(\w+) = \w+\(v, \1\)\n)")));
}

TEST_CASE("Ordinary code keeps the loops and tests its author wrote", "[Decompiler][Loops]") {
    const int optimization = GENERATE(0, 1);
    const std::string counted = Output("return function(use)\nlocal seen = 0\nfor i = 1, 3 do\nseen += i\nend\nuse(seen)\nend\n", optimization, 0);
    INFO(counted);
    CHECK(counted.contains("for i = 1, 3 do"));

    const std::string endless = Output(
        "return function(pull, use)\nwhile true do\nlocal event = pull()\nuse(event)\nif event == \"a\" or event == \"b\" then\nreturn\nend\nend\nend\n",
        optimization, 1
    );
    INFO(endless);
    CHECK(endless.contains("while true do"));
    CHECK_FALSE(endless.contains("until"));

    const std::string stored = Output("return function(v, t)\nif v.hidden then\nt.Visible = false\nelse\nt.Visible = true\nend\nreturn t\nend\n", optimization, 1);
    INFO(stored);
    CHECK(std::regex_search(stored, std::regex(R"(if \w+\.hidden then\s+\w+\.Visible = false\s+else\s+\w+\.Visible = true\s+end)")));

    const std::string negated = Output("return function(v, t)\nt.Visible = not v.hidden\nreturn t\nend\n", optimization, 1);
    INFO(negated);
    CHECK(negated.contains(".Visible = not "));
}

TEST_CASE("An if/else ahead of the returned local keeps one return", "[Decompiler][Structure]") {
    const int debug = GENERATE(0, 1);
    const std::string calls = Output(
        "return function(c, f, g)\nlocal r\nif c then\nf()\nr = f(1)\nelse\nr = g()\nend\nreturn r\nend\n", 1, debug
    );
    INFO(calls);
    CHECK(std::regex_search(calls, std::regex(R"(\n\s*else\n)")));
    CHECK(std::regex_search(calls, std::regex(R"(end\s+return \w+\s+end)")));

    const std::string fields = Output(
        "return function(t, k)\nlocal r\nif t[k] then\nr = t[k].x\nt.hits += 1\nelse\nr = t.y\nt.misses += 1\nend\nreturn r\nend\n", 1, debug
    );
    INFO(fields);
    CHECK(std::regex_search(fields, std::regex(R"(\n\s*else\n)")));

    // a value made in each arm was returned there
    const std::string written = Output("return function(c, f)\nif c then\nf()\nreturn f(1)\nend\nf(2)\nreturn f(3)\nend\n", 1, debug);
    INFO(written);
    CHECK_FALSE(std::regex_search(written, std::regex(R"(\n\s*else\n)")));
}

TEST_CASE("Unrolled copies whose locals come from one call fold as they ran", "[Decompiler][Loops][Semantics]") {
    fuzz::EnableLuauFlags();
    const std::string pair = "local function pair(x)\nreturn x % 7, x * 3 + 1\nend\n";
    const std::string trailing = GENERATE("", "local c, d = pair(s)\nprint(d, c)\nc, d = pair(d)\nprint(c, d)\n", "local a = s\nprint(a, a)\nlocal b = a + 1\nprint(b, b)\n");
    const std::string source = pair + "local s = 5\nfor i = 1, 3 do\nlocal a, b = pair(i)\ns += a * b\nend\nprint(s, s)\n" + trailing;
    const std::string output = Output(source, 2, 1);
    INFO(output);
    CHECK(output.contains("for i = 1, 3 do"));
    const auto prelude = Luau::compile("");
    const Luau::CompileOptions options{1, 0};
    CHECK(fuzz::RunLuauTrace(Luau::compile(output, options), prelude).trace == fuzz::RunLuauTrace(Luau::compile(source, options), prelude).trace);
}

TEST_CASE("Calls written one after another stay so when their bodies were inlined", "[Decompiler][Loops][Inlining]") {
    const std::string helper = "local function step(x)\nlog(x)\nend\n";
    const std::string repeated = Output(helper + "setup(5)\nstep(1)\nstep(2)\nstep(3)\nsetup(6)\n", 2, 1);
    INFO(repeated);
    CHECK_FALSE(repeated.contains("for "));
    CHECK(repeated.contains("step(3)"));

    const std::string mixed = Output(helper + "setup(5)\nfor i = 1, 3 do\nstep(i)\nsetup(i)\nend\nstep(1)\nsetup(1)\nstep(2)\nsetup(2)\n", 2, 1);
    INFO(mixed);
    CHECK(std::regex_search(mixed, std::regex(R"(for i = 1, 3 do\n\s*step\(i\)\n\s*setup\(i\)\n\s*end\s+step\(1\)\s+setup\(1\)\s+step\(2\)\s+setup\(2\))")));
}

TEST_CASE("Optimized code gets no scope block for a register used again", "[Decompiler][Scopes]") {
    const int debug = GENERATE(0, 1);
    const std::string output = Output(
        "return function(list, run)\nlocal last = run(1)\nfor _, v in list do\nlocal ok, why = run(v)\nif not ok then\nreturn why\nend\n"
        "local fine, note = run(v, 1)\nif not fine then\nreturn note\nend\nrun(tostring(note))\nend\nrun(last)\nend\n",
        2, debug
    );
    INFO(output);
    CHECK_FALSE(std::regex_search(output, std::regex(R"(\n\s*do\n)")));
}

TEST_CASE("The value a local is declared with names it before a later one does", "[Decompiler][Naming]") {
    const std::string declared = Output(
        "return function(slot, run, k)\nlocal held = slot.Holder\nrun(held, held)\nif k then\nheld = run(k):FindFirstChild(\"Other\")\nend\nrun(held, held)\n"
        "local mark = run(slot)\nrun(mark, mark)\nif k then\nmark = Instance.new(\"Highlight\")\nend\nrun(mark, mark)\nend\n",
        1, 1
    );
    INFO(declared);
    CHECK(std::regex_search(declared, std::regex(R"(local holder = \w+\.Holder)")));
    CHECK_FALSE(declared.contains("local highlight"));

    const std::string arms = Output(
        "return function(a, b, run)\nlocal found\nif a then\nfound = a:FindFirstChild(\"Door\")\nelse\nrun()\nfound = b:FindFirstChild(\"Door\")\nend\nrun(found, found)\nend\n",
        1, 1
    );
    INFO(arms);
    CHECK(std::regex_search(arms, std::regex(R"(door = \w+:FindFirstChild\("Door"\))", std::regex::icase)));

    // spelled-out `and` is one value, and a bound to narrow is none
    const std::string chained = Output(
        "return function(s, run)\nassert(s:IsReady() and run(2) and s.count == 3, \"no\")\nlocal best = math.huge\nfor _, v in s.list do\nif v < best then\n"
        "best = v\nend\nend\nrun(best, best)\nend\n",
        1, 1
    );
    INFO(chained);
    CHECK(std::regex_search(chained, std::regex(R"(assert\(\w+:IsReady\(\) and)")));
    CHECK_FALSE(chained.contains("huge ="));
}

TEST_CASE("A class table is named as one and types nothing", "[Decompiler][Naming][Types]") {
    const std::string classes = Output(
        "local Animal = {}\nAnimal.__index = Animal\nfunction Animal.new(name)\nlocal self = setmetatable({}, Animal)\nself.name = name\nreturn self\nend\n"
        "function Animal:Speak()\nreturn self.name\nend\nlocal Dog = setmetatable({}, { __index = Animal })\nDog.__index = Dog\n"
        "function Dog.new(name)\nlocal self = setmetatable(Animal.new(name), Dog)\nself.kind = 1\nreturn self\nend\nprint(Dog.new(\"rex\"):Speak())\n",
        1, 1
    );
    INFO(classes);
    CHECK(classes.contains("const class = {}"));
    CHECK(classes.contains("const class2 = setmetatable({}, { __index = class })"));
    CHECK(std::regex_search(classes, std::regex(R"(const self = setmetatable\(class\.new\(\w+\), class2\))")));

    const std::string module = Output(
        "local Base = require(script.Base)\nlocal Press = setmetatable({}, Base)\nPress.__index = Press\nfunction Press.new(x)\n"
        "local self = setmetatable(Base.new(x), Press)\nself.active = false\nreturn self\nend\nreturn Press\n",
        1, 1
    );
    INFO(module);
    CHECK(module.contains("const module = setmetatable({}, Base)"));
    CHECK(module.contains("return module"));

    // a table with a metatable is no class of its own
    const std::string weak = Output("local seen = setmetatable({}, { __mode = \"k\" })\nseen[print] = 1\nprint(seen, seen)\n", 1, 1);
    INFO(weak);
    CHECK_FALSE(std::regex_search(weak, std::regex(R"(const (class|module)\b)")));
}

TEST_CASE("A lookup ahead of a call with a chosen argument stays whole", "[Decompiler][Lifting]") {
    const int debug = GENERATE(0, 1);
    const std::string built = Output(
        "return function(list, source, out, recent)\nfor _, p in list do\nlocal n = source.names[p.Id]\n"
        "table.insert(out, { p = p, c = if p.Hub then recent[string.lower(p.Hub)] or 0 else 0, b = n and string.lower(n.name) })\nend\nend\n",
        1, debug
    );
    INFO(built);
    CHECK(std::regex_search(built, std::regex(R"(= \w+\.names\[\w+\.Id\]\n)")));

    const std::string passed = Output(
        "return function(theme, me, use)\nlocal row = theme.stack(me.feed, me.dir, if me.wide then theme.big or 6 else 4)\nuse(row, row)\nend\n", 1, debug
    );
    INFO(passed);
    CHECK(std::regex_search(passed, std::regex(R"(= \w+\.stack\(\w+\.feed, \w+\.dir, )")));

    // read again past the call, the field was a local
    const std::string kept = Output(
        "return function(source, out)\nlocal names = source.names\nout(names.x, names.y)\nout(names.z, 1)\nend\n", 1, debug
    );
    INFO(kept);
    CHECK(std::regex_search(kept, std::regex(R"(const names = \w+\.names\n)")));
}

TEST_CASE("A choice between constants takes the form the program uses elsewhere", "[Decompiler][Naming][Expressions]") {
    const int debug = GENERATE(0, 1);
    // `c and "x" or "y"` and `if c then "x" else "y"` are one bytecode; a middle value that may be falsy tells them apart
    const std::string ifs = Output(
        "return function(c, a, b, use)\nuse(if c then a.x else b.x, if c then 1 else 0)\nuse(if a.k == 1 then \"p\" elseif a.k == 2 then \"q\" else b.q)\n"
        "use(b.v or (if c then 3 else 4))\nif c and 1 or b.w then use(a) end\nend\n",
        1, debug
    );
    INFO(ifs);
    CHECK(std::regex_search(ifs, std::regex(R"(if \w+ then \w+\.x else \w+\.x, if \w+ then 1 else 0\))")));
    CHECK(std::regex_search(ifs, std::regex(R"(\(if \w+\.k == 1 then "p" elseif \w+\.k == 2 then "q" else \w+\.q\))")));
    CHECK(std::regex_search(ifs, std::regex(R"(\w+\.v or \(if \w+ then 3 else 4\)\))")));

    const std::string logicals = Output(
        "return function(c, a, b, use)\nuse(c and a.x or b.x, c and 1 or 0)\nuse(a.k == 1 and \"p\" or a.k == 2 and \"q\" or b.q)\nend\n", 1, debug
    );
    INFO(logicals);
    CHECK(std::regex_search(logicals, std::regex(R"(\w+ and 1 or 0\))")));
    CHECK(std::regex_search(logicals, std::regex(R"(\w+\.k == 1 and "p" or \w+\.k == 2 and "q" or \w+\.q\))")));
    CHECK_FALSE(std::regex_search(logicals, std::regex(R"(\bif\b)")));

    // no choice of either kind: how the program walks its tables tells its age
    const std::string direct = Output("return function(t, use)\nfor k, v in t do\nuse(k, if v == 1 then \"one\" else \"more\")\nend\nend\n", 1, debug);
    INFO(direct);
    CHECK(std::regex_search(direct, std::regex(R"(if \w+ == 1 then "one" else "more")")));
    const std::string pairs = Output("return function(t, use)\nfor k, v in pairs(t) do\nuse(k, v == 1 and \"one\" or \"more\")\nend\nend\n", 1, debug);
    INFO(pairs);
    CHECK(std::regex_search(pairs, std::regex(R"(\w+ == 1 and "one" or "more")")));
}

TEST_CASE("A returned choice and an if statement that returns stay apart", "[Decompiler][ControlFlow]") {
    // a chosen local is copied before it is returned, whatever the debug level
    const int debug = GENERATE(0, 1);
    const std::string copied = Output(
        "local M = {}\nfunction M.a(c, x, y)\nreturn if c then x else y\nend\nfunction M.b(c, x, y)\nreturn if c == 1 then y.z else x\nend\nreturn M\n", 1, debug
    );
    INFO(copied);
    CHECK(std::regex_search(copied, std::regex(R"(return if \w+ then \w+ else \w+\n)")));
    CHECK(std::regex_search(copied, std::regex(R"(return if \w+ == 1 then \w+\.z else \w+\n)")));

    const std::string statements = Output(
        "local M = {}\nfunction M.a(c, x, y)\nif c then\nreturn x\nend\nreturn y\nend\nfunction M.b(c, x, y)\nif c == 1 then return y.z end\nreturn x\nend\n"
        "function M.c(c)\nif c then\nreturn 1\nelse\nreturn 2\nend\nend\nreturn M\n",
        1, debug
    );
    INFO(statements);
    CHECK_FALSE(statements.contains("return if"));
    CHECK_FALSE(statements.contains(" or "));

    // on one line, or on lines leaving no room for `end`, it was one expression
    const std::string lines = Output(
        "local M = {}\nfunction M.a(c, x)\nreturn if c then x.a else x.b\nend\nfunction M.b(c, d)\nreturn if c then \"p\" elseif d then \"q\" else \"r\"\nend\n"
        "function M.c(c, x)\nreturn if c\nthen x.a\nelse x.b\nend\nreturn M\n",
        1, 1
    );
    INFO(lines);
    CHECK(std::regex_search(lines, std::regex(R"(return if \w+ then "p" elseif \w+ then "q" else "r")")));
    CHECK_FALSE(std::regex_search(lines, std::regex(R"(\n\s+if\b)")));
}

TEST_CASE("A choice keeps the order its arms were written in", "[Decompiler][Expressions]") {
    const int debug = GENERATE(0, 1);
    const std::string code = Output(
        "return function(c, a, b, use)\nuse(if not c then a.x else b.x)\nuse(if a.k ~= 1 then a.y else b.y)\nuse(if a.k == 1 then a.z else \"none\")\n"
        "use({ v = if a.k == b then a.w elseif a.k ~= c then b.w else 3 })\nend\n",
        1, debug
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(if not \w+ then \w+\.x else \w+\.x)")));
    CHECK(std::regex_search(code, std::regex(R"(if \w+\.k ~= 1 then \w+\.y else \w+\.y)")));
    CHECK(std::regex_search(code, std::regex(R"(if \w+\.k == 1 then \w+\.z else "none")")));
    CHECK(std::regex_search(code, std::regex(R"(v = if \w+\.k == \w+ then \w+\.w elseif \w+\.k ~= \w+ then \w+\.w else 3\b)")));
}

TEST_CASE("An assignment to several targets stays one", "[Decompiler][Lifting]") {
    const int debug = GENERATE(0, 1);
    const std::string code = Output(
        "local p, q, r, s\nreturn function(a, b, use, c)\np, q, r, s = nil, nil, nil, nil\np, q = a.x, b.y\np, q, r = 1, use(2)\np, q = q, p\n"
        "a.x, a.y = a.y, a.x\na.k.x, b.k.y = b.v, a.v\na[c], b[p] = use(b), use(a)\na.x, a.y, a.z = 1, c, 2\na.p, a.q = { 1, 2 }, { k = use(1) }\n"
        "a.m, a.n = a.m + 1, a.n + 2\na.x, a.y = if c then 1 else 2, use(3)\nend, function() return p, q, r, s end\n",
        1, debug
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(\w+, \w+, \w+, \w+ = nil, nil, nil, nil\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+), (\w+) = \w+\.x, \w+\.y\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\w+, \w+, \w+ = 1, \w+\(2\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+), (\w+) = \2, \1\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\.x, \1\.y = \1\.y, \1\.x\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\.k\.x, (\w+)\.k\.y = \2\.v, \1\.v\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\[\w+\], (\w+)\[\w+\] = \w+\(\2\), \w+\(\1\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\.x, \1\.y, \1\.z = 1, \w+, 2\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\.p, \1\.q = \{ 1, 2 \}, \{ k = \w+\(1\) \}\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\.m, \1\.n = \1\.m \+ 1, \1\.n \+ 2\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+)\.x, \1\.y = [^\n]+, \w+\(3\)\n)")));

    const std::string apart = Output(
        "local p, q\nreturn function(a, use)\na.x = 1\na.y = 2\na.x = use(1)\na.y = use(2)\np = a.x\nq = a.y\nlocal u, v = use(1), use(2)\na.x = u\na.y = v\n"
        "use(u, v)\nend, function() return p, q end\n",
        1, debug
    );
    INFO(apart);
    CHECK(apart.contains(".x = 1\n"));
    CHECK_FALSE(std::regex_search(apart, std::regex(R"(\.x, \w+\.y = )")));
}

TEST_CASE("One line tells an assignment list of locals from statements", "[Decompiler][Lifting]") {
    const std::string lists = Output(
        "return function(a, use, m, n)\nlocal x, y = use(0), use(1)\nwhile use(x, y) do\nx, y = 1, 2\na.x, a.y = m, n\nif a.z then x, y = use(3), use(4) end\nend\nend\n", 1, 1
    );
    INFO(lists);
    CHECK(std::regex_search(lists, std::regex(R"(\w+, \w+ = 1, 2\n)")));
    CHECK(std::regex_search(lists, std::regex(R"((\w+)\.x, \1\.y = \w+, \w+\n)")));
    CHECK(std::regex_search(lists, std::regex(R"(\w+, \w+ = \w+\(3\), \w+\(4\)\n)")));

    // packed lines, a value that needs the store before it, and an unrolled loop are statements of their own
    const std::string apart = Output(
        "return function(a, use, m)\nlocal x, y = use(0), use(1)\nwhile use(x, y) do\nlocal k = use(5); k.Name = \"n\"; k.Parent = m\nx = 1 y = x + a.z\nend\n"
        "for _ = 1, 3 do a.n = m end\nfor i = 1, 3 do a[i] = m end\nend\n",
        2, 1
    );
    INFO(apart);
    CHECK_FALSE(std::regex_search(apart, std::regex(R"(\n\s*[\w.\[\]]+, [^\n]*= )")));
}

TEST_CASE("A loop header keeps the expressions written in it", "[Decompiler][Lifting]") {
    const std::string source = "return function(a, b, use)\n"
                               "for i = #a + 1, #b.rows do use(i) end\n"
                               "for i = a.n - 1, use(#b.n + 1).m, a.x.y do use(i) end\n"
                               "for i = a.n or 1, math.min(b.n, 9) do use(i) end\n"
                               "for k, v in use(a).list do use(k, v) end\n"
                               "for k, v in (a.b or b.c).d do use(k, v) end\n"
                               "end\n";
    for (const int debug : {1, 2}) {
        const std::string whole = Output(source, 1, debug);
        INFO(whole);
        CHECK_FALSE(std::regex_search(whole, std::regex(R"(\b(local|const) )")));
        CHECK(std::regex_search(whole, std::regex(R"(= #\w+ \+ 1, #\w+\.rows do)")));
        CHECK(std::regex_search(whole, std::regex(R"(= \w+\.n - 1, \w+\(#\w+\.n \+ 1\)\.m, \w+\.x\.y do)")));
        CHECK(std::regex_search(whole, std::regex(R"(in \(\w+\.b or \w+\.c\)\.d do)")));
    }

    // a start the program keeps in a local stays there
    const std::string locals = Output(
        "return function(a, b, use)\nlocal n = a.n + 1\nfor i = n, b.n + 1 do use(i) end\nend\n", 1, 1
    );
    INFO(locals);
    CHECK(std::regex_search(locals, std::regex(R"((\w+)(: number)? = \w+\.n \+ 1\n\s*\n?\s*for \w+ = \1, )")));
}

TEST_CASE("Recorded locals keep their statements and names", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "local next = next\nlocal store = { save = function(k) return k end }\nlocal function save(t)\nlocal w = store.save(5)\nw = w.n\nstore.save(w)\n"
        "local _, a = store.save(1)\nlocal _, b = store.save(2)\nlocal y = store.save(4).k\nfor i = 1, y do store.save(i) end\n"
        "for _, v in next, t do store.save(v, a, b) end\nend\nsave({})\nlocal type = type\nif type(save) == \"function\" then print(store.kind) end\nreturn save\n",
        1, 2
    );
    INFO(code);
    for (const char *kept :
         {R"((const|local) next = next\n)", R"(local w = store\.save\(5\)\n\s*w = w\.n\n)", R"(\b_, a = )", R"(\b_, b = )", R"(\by = store\.save\(4\)\.k\n)",
          R"(for i = 1, y do)", R"(function save\(t\))", R"((const|local) type = type\n)"})
        CHECK(std::regex_search(code, std::regex(kept)));

    // the function's own `log` hides the table, as written
    const std::string hidden = Output("local log = {}\nlocal function run(t)\nlocal log = t.log\nlog(t)\nreturn log\nend\nlog.x = run\nreturn log\n", 1, 2);
    INFO(hidden);
    CHECK(hidden.find("log_2") == std::string::npos);
    CHECK(hidden.find("log = t.log") != std::string::npos);
}

TEST_CASE("Functions beside a method take their receiver as self", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "local Base = {}\nBase.__index = Base\nfunction Base.new(name) return setmetatable({ name = name }, Base) end\nfunction Base:Name() return self.name end\n"
        "function Base:Kind() return \"base\" end\nfunction Base:Ping(n) return n + 1 end\nfunction Base:SetOn() self.on = true end\n"
        "function Base.Parse(text) return tonumber(text) end\nfunction Base.Max(a, b) return math.max(a.x, b) end\nprint(Base.Max({ x = 1 }, 2))\n"
        "local store = {}\nfunction store.weigh(t) return t.w * t.h end\nfunction store.none(a) return 1 end\n"
        "local shape = {}\nfunction shape:area() return self.w * self.h end\nfunction shape:reset() self.w = 0 end\nfunction shape.of(from) return { from } end\n"
        "local function total(a, b) return a:area() + b:area() end\nreturn { Base, store, shape, total }\n",
        1, 1
    );
    INFO(code);
    for (const char *method : {":Name()", ":Kind()", ":Ping(", ":SetOn()", ":area()", ":reset()"})
        CHECK(std::regex_search(code, std::regex("function \\w+" + std::regex_replace(std::string{method}, std::regex(R"([()])"), "\\$&"))));
    // called with a dot, given a value, or on a table nothing shows to have methods
    for (const char *function : {".new(", ".Parse(", ".Max(", ".weigh(", ".none(", ".of("})
        CHECK(code.find(function) != std::string::npos);
}

TEST_CASE("A lookup is no second value of the local it reads", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "return function(a, b, f, use)\nlocal ra, rb = f(a).Order, f(b).Order\nuse(ra, rb, ra > rb)\nlocal w = f(\"x\")\nlocal last = w.package.version\n"
        "use(last, last)\nlocal n = b\nwhile use(n) do n = n.Parent end\nlocal s = f(3)\ns = s:gsub(\"a\", \"b\")\nuse(s, s)\nend\n",
        1, 1
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(const (\w+), (\w+) = \w+\(arg0\)\.Order, \w+\(arg1\)\.Order\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\("x"\)\n\s*const \w+ = \1\.package\.version\n)")));
    // stepping through a chain and a call that replaces its object assign
    CHECK(std::regex_search(code, std::regex(R"(\b(\w+) = \1\.Parent\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\b(\w+) = \1:gsub\()")));
}

TEST_CASE("Returning tests of one value are an elseif chain", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "return function(stage, event, use)\nlocal kind = stage.Kind\nif kind == \"Talk\" then\nreturn event.a == 1\nelseif kind == \"Train\" then\nuse(1)\n"
        "return event.b == 2\nelseif kind == Enum.Kind.Three then\nreturn event.c == 3\nend\nuse(kind)\nif use(2) then return 2 end\nif event.on then return 3 end\nuse(3)\nreturn false\nend\n",
        1, 1
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(elseif \w+ == "Train" then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(elseif \w+ == Enum\.Kind\.Three then\n)")));
    // tests of different things stay guards
    CHECK(std::regex_search(code, std::regex(R"(\n    if \w+\(2\) then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\n    if \w+\.on then\n)")));

    // the return after a dispatch follows it
    const std::string dispatch =
        Output("return function(k)\nif k == 1 then return \"a\" elseif k == 2 then return \"b\" elseif k == 3 then return \"c\" end\nreturn \"d\"\nend\n", 1, 1);
    INFO(dispatch);
    CHECK(std::regex_search(dispatch, std::regex(R"(elseif \w+ == 3 then\n\s*return "c"\n\s*end\n\s*return "d"\n)")));
}

TEST_CASE("A chosen operand stays in the operation it was chosen for", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "local S = { a = 1 }\nreturn function(a, b, use)\nlocal w = S[if use(a) == \"number\" then a else 0]\nuse(w, w)\nlocal x = S.q[if b then 1 else 2]\nuse(x, x)\n"
        "local z = S.q + (if b then a else 2)\nuse(z, z)\nlocal k = if b then a else 2\nlocal v = S[k]\nuse(v, v)\nend\n",
        1, 1
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(\w+ = \w+\[if \w+\(\w+\) == "number" then \w+ else 0\]\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\w+ = \w+\.q\[if \w+ then 1 else 2\]\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\w+ = \w+\.q \+ \(if \w+ then \w+ else 2\)\n)")));
    // one the program kept in a local first
    CHECK(std::regex_search(code, std::regex(R"((\w+) = if \w+ then \w+ else 2\n\s*const \w+ = \w+\[\1\]\n)")));
}

TEST_CASE("A choice of true or false and a double negation stay apart", "[Decompiler][Lifting]") {
    const std::string code = Output("return function(a, b, use)\nuse(a and true or false, b)\nuse(not not a, b)\nb.x = a and true or false\nb.y = not not a\nend\n", 1, 1);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(\(\w+ and true or false, \w+\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\(not not \w+, \w+\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\.x = \w+ and true or false\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\.y = not not \w+\n)")));
}

TEST_CASE("A call taking a function stands ahead of the if that tests it", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "return function(f, use, a)\nlocal ok = f(a, function(x)\nuse(x)\nreturn x + 1\nend)\nif not ok then use(\"failed\") end\n"
        "while f(a, function() return 1 end) do use(3) end\nrepeat use(4) until f(function() return 2 end)\nif use(5) then use(6) end\nend\n",
        1, 1
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\(\w+, function\([^)]*\)\n[^~]*\n    end\)\n\s*if not \1 then\n)")));
    CHECK(code.find("while ") != std::string::npos);
    CHECK(std::regex_search(code, std::regex(R"(until \w+\(function\(\))")));
    CHECK(std::regex_search(code, std::regex(R"(if \w+\(5\) then\n)")));
}

TEST_CASE("A call kept in a freed local's register stays in its choice", "[Decompiler][Lifting]") {
    const std::string code = Output(
        "return function(a, f, use)\nlocal d = f(0)\nlocal e = f(1)\nuse(d, d, e)\nlocal x = f(\"x\", a) or f(\"y\", a)\nuse(x, x)\nuse(e)\n"
        "local y = a and a:Find(\"z\")\nuse(y, y)\nlocal z = f(9)\nif not z then z = f(8) end\nuse(z, z)\n"
        "local w = a\nif w then w = f(w) end\nuse(w, w)\nend\n",
        1, 1
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(= \w+\("x", \w+\) or \w+\("y", \w+\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"(= (\w+) and \1:Find\("z"\)\n)")));
    // the program's own guarded stores
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\(9\)\n\s*if not \1 then\n\s*\1 = \w+\(8\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\n\s*if \1 then\n\s*\1 = \w+\(\1\)\n)")));
}

TEST_CASE("A chosen value read as a local stays a local", "[Decompiler][Lifting]") {
    const std::string head = "local S = { at = print }\nreturn function(p, id, f, a, b, use)\n";
    for (const int debug : {0, 1}) {
        const std::string code = Output(
            head + "local eq = p and p.E[id]\nlocal it = f(eq)\nuse(it, it)\nlocal h = if a then a.list[1] else b:Point()\nlocal q = h:Lerp(b, 2)\nuse(q, q)\n"
                   "local hit = a:match(\"x\") ~= nil or a:match(\"y\") ~= nil\nif hit then use(1) end\nlocal free = not f(a, b) and not S.at(a)\nif free then use(2) end\n"
                   "local far = a < b\nif far then use(3) end\nlocal odd = (a + b) % 2 == 0\nlocal col = odd and f(1) or f(2)\nuse(col, col)\nend\n",
            1, debug
        );
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"((\w+) = (\w+) and \2\.E\[\w+\]\n\s*const \w+ = \w+\(\1\)\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+) = if \w+ then \w+\.list\[1\] else \w+:Point\(\)\n\s*const \w+ = \1:Lerp\()")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)(: boolean)? = \w+:match\("x"\) ~= nil or \w+:match\("y"\) ~= nil\n\s*if \1 then\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)(: boolean)? = not \w+\(\w+, \w+\) and not \w+\.at\(\w+\)\n\s*if \1 then\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)(: boolean)? = \w+ < \w+\n\s*if \1 then\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)(: boolean)? = \(\w+ \+ \w+\) % 2 == 0\n\s*const \w+ = \1 and )")));

        // the same values written where they are read
        const std::string direct = Output(
            head + "local it = f(p and p.E[id])\nuse(it, it)\nlocal q = (if a then a.list[1] else b:Point()):Lerp(b, 2)\nuse(q, q)\n"
                   "if a:match(\"x\") ~= nil or a:match(\"y\") ~= nil then use(1) end\nif not f(a, b) and not S.at(a) then use(2) end\nif a < b then use(3) end\n"
                   "if if a then b == 1 else p then use(4) end\nlocal col = (a + b) % 2 == 0 and f(1) or f(2)\nuse(col, col)\nend\n",
            1, debug
        );
        INFO(direct);
        CHECK(std::regex_search(direct, std::regex(R"(= \w+\((\w+) and \1\.E\[\w+\]\)\n)")));
        CHECK(std::regex_search(direct, std::regex(R"(= \(if \w+ then \w+\.list\[1\] else \w+:Point\(\)\):Lerp\()")));
        CHECK(std::regex_search(direct, std::regex(R"(if \w+:match\("x"\) ~= nil or \w+:match\("y"\) ~= nil then\n)")));
        CHECK(std::regex_search(direct, std::regex(R"(if not \w+\(\w+, \w+\) and not \w+\.at\(\w+\) then\n)")));
        CHECK(std::regex_search(direct, std::regex(R"(if \w+ < \w+ then\n)")));
        CHECK(std::regex_search(direct, std::regex(R"(if if \w+ then \w+ == 1 else \w+ then\n)")));
        CHECK(std::regex_search(direct, std::regex(R"(= \(\w+ \+ \w+\) % 2 == 0 and )")));
    }
}

TEST_CASE("A value read by a statement on a later line is a local", "[Decompiler][Lifting]") {
    const std::string head = "local S = { at = print }\nreturn function(a, b, f, use)\n";
    const std::string code = Output(
        head + "local d = f(a)\nif d then use(1) end\nlocal k = a.kind\nif k == \"x\" then use(2) end\nlocal p = f(b)\np.Size = 3\nlocal n = a and b or 4\nS.count = n\n"
               "local info = S.at(a)\nlocal size = info.size\nuse(size, size)\nwhile true do\nlocal more = f(a)\nif not more then break end\nuse(4)\nend\nlocal r = f(a, a)\nreturn r\nend\n",
        1, 1
    );
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\(\w+\)\n\s*if \1 then\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\.kind\n\s*if \1 == "x" then\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\(\w+\)\n\s*\1\.Size = 3\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+ and \w+ or 4\n\s*\w+\.count = \1\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\.at\(\w+\)\n\s*const \w+ = \1\.size\n)")));
    CHECK(std::regex_search(code, std::regex(R"(while true do\n\s*const (\w+) = \w+\(\w+\)\n\s*if not \1 then\n)")));
    CHECK(std::regex_search(code, std::regex(R"((\w+) = \w+\(\w+, \w+\)\n\s*return \1\n)")));

    // one statement each, some over several lines, and a helper the compiler inlined from an earlier line
    const std::string direct = Output(
        "local S = { at = print }\nlocal function near(x)\nreturn x.left - 1\nend\nreturn function(a, b, f, use)\nif f(a) then use(1) end\nif a.kind == \"x\" then use(2) end\n"
        "f(b).Size = 3\nS.count = a and b or 4\nlocal size = f(\na,\nb\n).size\nuse(size, size)\nS.near = near(a)\nif near(b) == 2 then use(3) end\n"
        "S.list = f(\na,\nb\n)\nwhile f(a) do use(4) end\nreturn (f(\na,\na\n))\nend\n",
        1, 1
    );
    INFO(direct);
    CHECK(std::regex_search(direct, std::regex(R"(if \w+\(\w+\) then\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(if \w+\.kind == "x" then\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(\w+\(\w+\)\.Size = 3\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(\w+\.count = \w+ and \w+ or 4\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(= \w+\(\w+, \w+\)\.size\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(\w+\.near = near\(\w+\)\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(if near\(\w+\) == 2 then\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(\w+\.list = \w+\(\w+, \w+\)\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(while \w+\(\w+\) do\n)")));
    CHECK(std::regex_search(direct, std::regex(R"(return \(\w+\(\w+, \w+\)\)\n)")));
}

TEST_CASE("Values assigned, listed or changed keep the variables they were written with", "[Decompiler][Lifting]") {
    const std::string source =
        "return function(a, b, f, use)\nlocal x, y = a.x, a.y\nuse(x, y)\nif b then\nx, y = f(a)\nend\nuse(x, y)\nlocal p, q = f(b)\nuse(p, q)\nend, "
        "function(a, b, f)\nreturn a, b or f(a, b)\nend, function(a, b, f)\nlocal n = b or f(a, b)\nreturn a, n\nend, function(a, b, f)\nlocal n = f(a)\n"
        "n.count *= b\nf(b).size *= a\nend, function(a, f, use)\nfor i: number = #a.list, 1, -1 do\nuse(i)\nend\nlocal last: number = f(a)\nfor i = 1, last do\n"
        "use(i)\nend\nend\n";
    for (const std::string &code : {Output(source, 1, 1), Output("--!native\n" + source, 1, 1)}) {
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(local x, y = \w+\.x, \w+\.y\n)")));
        CHECK(std::regex_search(code, std::regex(R"(then\n\s*x, y = \w+\(\w+\)\n\s*end\n)")));
        CHECK(std::regex_search(code, std::regex(R"(const (\w+), (\w+) = \w+\(\w+\)\n\s*\w+\(\1, \2\)\n)")));
        CHECK(std::regex_search(code, std::regex(R"(return (\w+), (\w+) or \w+\(\1, \2\)\n)")));
        CHECK(std::regex_search(code, std::regex(R"(const (\w+) = \w+ or \w+\(\w+, \w+\)\n\s*return \w+, \1\n)")));
        CHECK(std::regex_search(code, std::regex(R"(const (\w+) = \w+\(\w+\)\n\s*\1\.count \*= \w+\n\s*\w+\(\w+\)\.size \*= \w+\n)")));
        CHECK(std::regex_search(code, std::regex(R"(for \w+ = #\w+\.list, 1, -1 do\n)")));
        CHECK(std::regex_search(code, std::regex(R"(const (\w+)(: number)? = \w+\(\w+\)\n\s*for \w+ = 1, \1 do\n)")));
    }
}

TEST_CASE("Code compiled below O2 repeats a helper's body without calling it", "[Decompiler][Inline]") {
    const std::string head = "local source = Random.new()\nlocal function roll()\nreturn source:NextNumber()\nend\n";
    const std::string direct = "return function(a)\nreturn source:NextNumber() < a.k\nend, function(a, b)\nlocal x = source:NextNumber() * a\nreturn math.floor(x)\nend\n";
    const std::string called = "return function(a)\nreturn roll() < a.k\nend, function(a, b)\nlocal x = roll() * a\nreturn math.floor(x)\nend\n";
    const auto count = [](const std::string &code) {
        size_t found = 0;
        for (size_t at = code.find(":NextNumber()"); at != std::string::npos; at = code.find(":NextNumber()", at + 1))
            ++found;
        return found;
    };
    CHECK(count(Output(head + direct, 1, 0)) == 3);
    CHECK(count(Output(head + called, 1, 0)) == 1);
    CHECK(count(Output(head + called, 2, 0)) == 1);
}

TEST_CASE("A return each arm works towards is written once, a guard's stays", "[Decompiler][ControlFlow]") {
    const std::string source =
        "local make, rows = f, g\nreturn function(i)\nlocal r = rows[i]\nif r then return r end\nr = make(i)\nrows[i] = r\nreturn r\nend, "
        "function(i)\nlocal r = rows[i]\nif not r then\nr = make(i)\nrows[i] = r\nend\nreturn r\nend, "
        "function(i, w)\nlocal r = rows[i]\nif w then\nif i then\nr = 2\nprint(3)\nelse\nprint(4)\nend\nelse\nprint(5)\nend\nreturn r\nend\n";
    for (const int debug : {1, 2}) {
        const std::string code = Output(source, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(if (\w+) then\n\s*return \1\n\s*end\n\n\s*[^\n]*make\(\w+\)|if (\w+) then\n\s*return \2\n\s*end\n\n\s*[^\n]* = \w+\(\w+\)\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if not (\w+) then\n\s*\1 = \w+\(\w+\)\n\s*\w+\[\w+\] = \1\n\s*end\n\n\s*return \1\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+) = 2\n\n\s*print\(3\)\n\s*else\n\s*print\(4\)\n\s*end\n\s*else\n\s*print\(5\)\n\s*end\n\n\s*return \1\n)")));
    }
    const std::string plain = Output("return function(a)\nprint(a)\nreturn 2\nend, function(a)\nlocal n = 2\nprint(a)\nreturn n\nend\n", 1, 1);
    INFO(plain);
    CHECK(std::regex_search(plain, std::regex(R"(print\(\w+\)\n\s*return 2\n)")));
}

static size_t CountOf(const std::string &haystack, const std::string &needle) {
    size_t found = 0;
    for (size_t at = haystack.find(needle); at != std::string::npos; at = haystack.find(needle, at + 1))
        ++found;
    return found;
}

static void CheckSameTrace(const std::string &source, const std::string &code, int optimization, int debug) {
    const Luau::CompileOptions options{optimization, debug};
    const auto prelude = Luau::compile("");
    const auto expected = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
    const auto actual = fuzz::RunLuauTrace(Luau::compile(code, options), prelude);
    CHECK(actual.status == expected.status);
    CHECK(actual.trace == expected.trace);
}

TEST_CASE("A flag set in arms and tested later by two guards stays a variable; the later code is printed once", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string head = "local function f(v) print(\"f\", v) return v > 1 end\nlocal function run(a, b, n)\n";
    const std::string arms = head + "local done = false\nif a == 1 then\ndone = f(n)\nelseif b == 2 then\ndone = f(n + 1)\nend\n"
                                    "if not done then print(\"one\") end\nif not done then print(\"two\") end\nprint(\"end\")\nend\n"
                                    "run(1, 0, 1) run(0, 2, 1) run(0, 0, 3)\n";
    const std::string loop = head + "local found = false\nfor i = 1, n do\nif f(i) then\nfound = true\nbreak\nend\nend\n"
                                    "if not found then print(\"none\") end\nif not found then print(\"again\") end\nprint(\"end\")\nend\n"
                                    "run(0, 0, 0) run(0, 0, 2) run(0, 0, 5)\n";
    const std::string reset = head + "local done = false\nif a == 1 then\ndone = f(n)\nend\nif not done then print(\"one\") end\n"
                                     "done = f(n + 1)\nif not done then print(\"two\") end\nprint(\"end\")\nend\n"
                                     "run(1, 0, 1) run(0, 2, 1) run(0, 0, 3)\n";
    for (const int debug : {1, 2}) {
        const std::string code = Output(arms, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"((\w+)(: boolean)? = false\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if not (\w+) then\n\s*print\("one"\)\n\s*end\n\n\s*if not \1 then\n\s*print\("two"\)\n\s*end\n\n\s*print\("end"\))")));
        CHECK(CountOf(code, "print(\"end\")") == 1);
        CheckSameTrace(arms, code, 1, debug);

        const std::string looped = Output(loop, 1, debug);
        INFO(looped);
        CHECK(std::regex_search(looped, std::regex(R"((\w+)(: boolean)? = false\n\n\s*for \w+ = 1, \w+ do\n)")));
        CHECK(std::regex_search(looped, std::regex(R"(break\n\s*end\n\s*end\n\n\s*if not (\w+) then\n\s*print\("none"\)\n\s*end\n\n\s*if not \1 then\n\s*print\("again"\))")));
        CHECK(CountOf(looped, "print(\"end\")") == 1);
        CheckSameTrace(loop, looped, 1, debug);

        const std::string moved = Output(reset, 1, debug);
        INFO(moved);
        CHECK(std::regex_search(moved, std::regex(R"((\w+) = f\(\w+ \+ 1\)\n\s*if not \1 then\n)")));
        CheckSameTrace(reset, moved, 1, debug);
    }
}

TEST_CASE("A local compared with four strings beside a config table keeps its config tests", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local function run(kind, config, use)\nif kind == \"alpha\" then use(1)\nelseif kind == \"beta\" then use(2)\n"
        "elseif kind == \"gamma\" then use(3)\nelseif kind == \"delta\" then use(4)\nend\nif config.debug then use(5) end\n"
        "if config.cache then use(6) end\nif config.log then use(7) end\nend\n"
        "run(\"alpha\", { debug = true, cache = false, log = true }, print)\nrun(\"gamma\", { debug = false, cache = true, log = false }, print)\n"
        "run(\"x\", { debug = true, cache = true, log = true }, print)\n";
    const std::string other =
        "local function run(config, kind, use)\nif config.debug then use(5) end\nif kind == \"alpha\" then use(1)\nelseif kind == \"beta\" then use(2)\n"
        "elseif kind == \"gamma\" then use(3)\nelseif kind == \"delta\" then use(4)\nend\nif config.cache then use(6) end\n"
        "if config.log then use(7) end\nend\nrun({ debug = true, cache = false, log = true }, \"delta\", print)\n"
        "run({ debug = false, cache = true, log = false }, \"beta\", print)\n";
    for (const auto &[optimization, debug] : {std::pair{1, 0}, std::pair{2, 1}}) {
        const std::string code = Output(source, optimization, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(if \w+ == "alpha" then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+\.debug then\n\s*\w+\(5\)\n\s*end\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+\.cache then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+\.log then\n)")));
        CHECK_FALSE(std::regex_search(code, std::regex(R"(while )")));
        CheckSameTrace(source, code, optimization, debug);

        const std::string shuffled = Output(other, optimization, debug);
        INFO(shuffled);
        CHECK(std::regex_search(shuffled, std::regex(R"(if \w+\.debug then\n)")));
        CHECK(std::regex_search(shuffled, std::regex(R"(if \w+ == "alpha" then\n)")));
        CHECK(std::regex_search(shuffled, std::regex(R"(if \w+\.cache then\n)")));
        CHECK_FALSE(std::regex_search(shuffled, std::regex(R"(while )")));
        CheckSameTrace(other, shuffled, optimization, debug);
    }
}

TEST_CASE("Returns of nil and true written in several arms stay in each arm; a local returned after an if is written once", "[Decompiler][Behaviour][ControlFlow]") {
    fuzz::EnableLuauFlags();
    const std::string arms =
        "local function pick(a)\nif a == 1 then\nprint(1)\nreturn nil\nelseif a == 2 then\nprint(2)\nreturn true\n"
        "elseif a == 3 then\nprint(3)\nreturn nil\nend\nreturn false\nend\nprint(pick(1), pick(2), pick(3), pick(4))\n";
    const std::string local_return =
        "local function pick(a, f)\nlocal x\nif a then x = f(1) else x = f(2) end\nprint(\"after\")\nreturn x\nend\n"
        "print(pick(true, function(v) return v + 1 end), pick(false, function(v) return v * 2 end))\n";
    const std::string each_arm =
        "local function pick(a, f)\nif a then return f(1) else return f(2) end\nend\n"
        "print(pick(true, function(v) return v + 1 end), pick(false, function(v) return v * 2 end))\n";
    for (const int debug : {0, 1}) {
        const std::string code = Output(arms, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(print\(1\)\n\s*return nil\n)")));
        CHECK(std::regex_search(code, std::regex(R"(print\(2\)\n\s*return true\n)")));
        CHECK(std::regex_search(code, std::regex(R"(print\(3\)\n\s*return nil\n)")));
        CHECK(CountOf(code, "return nil") == 2);
        CheckSameTrace(arms, code, 1, debug);

        const std::string once = Output(local_return, 1, debug);
        INFO(once);
        CHECK(std::regex_search(once, std::regex(R"(print\("after"\)\n\s*return \w+\n\s*end)")));
        CHECK(CountOf(once, "return ") == 3);
        CheckSameTrace(local_return, once, 1, debug);

        const std::string kept = Output(each_arm, 1, debug);
        INFO(kept);
        CHECK(std::regex_search(kept, std::regex(R"(if \w+ then\n\s*return \w+\(1\)\n\s*end\n\n\s*return \w+\(2\)\n)")));
        CheckSameTrace(each_arm, kept, 1, debug);
    }
}

TEST_CASE("Guards returning different values in a loop stay separate guards", "[Decompiler][Behaviour][ControlFlow]") {
    fuzz::EnableLuauFlags();
    const std::string loop =
        "local function run(list)\nfor i = 1, #list do\nlocal a, b = list[i].a, list[i].b\nif a then return 1 end\nif b then return 2 end\nend\nreturn 0\nend\n"
        "print(run({ { a = true }, { b = true } }), run({ { b = true } }), run({ {} }))\n";
    const std::string plain =
        "local function run(a, b)\nprint(\"start\")\nif a then return 1 end\nprint(\"middle\")\nif b then return 2 end\nreturn 0\nend\n"
        "print(run(true, true), run(false, true), run(false, false))\n";
    for (const int debug : {0, 1}) {
        const std::string code = Output(loop, 1, debug);
        INFO(code);
        CHECK_FALSE(std::regex_search(code, std::regex(R"( or | and )")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+ then\n\s*return 1\n\s*(end|elseif \w+ then))")));
        CHECK(std::regex_search(code, std::regex(R"(return 2\n)")));
        CheckSameTrace(loop, code, 1, debug);

        const std::string apart = Output(plain, 1, debug);
        INFO(apart);
        CHECK(std::regex_search(apart, std::regex(R"(if \w+ then\n\s*return 1\n\s*end\n)")));
        CHECK(std::regex_search(apart, std::regex(R"(if \w+ then\n\s*return 2\n\s*end\n)")));
        CheckSameTrace(plain, apart, 1, debug);
    }
}

TEST_CASE("Comparisons print the local first unless the program wrote the other side first", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local limit = 4\nlocal function set(v) limit = v end\nlocal function run(x, t, a, u, f)\nif x > t.k then print(1) end\n"
        "if x > #t then print(2) end\nif x >= a + 1 then print(3) end\nif x > limit then print(4) end\n"
        "if t.k < u.k then print(5) end\nif f() < x then print(6) end\nend\nset(4)\n"
        "run(3, { k = 1, 2 }, 1, { k = 5 }, function() return 2 end)\n";
    const std::string other =
        "local function run(n, list, f)\nif n > list.count then print(1) end\nif n > #list then print(2) end\n"
        "if f(n) < n then print(3) end\nend\nrun(2, { count = 1, 4 }, function(v) return v - 1 end)\n";
    for (const int debug : {1, 2}) {
        const std::string code = Output(source, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(if \w+ > \w+\.k then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+ > #\w+ then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+ >= \w+ \+ 1 then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+ > (limit|v\d+) then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+\.k < \w+\.k then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if \w+\(\) < \w+ then\n)")));
        CheckSameTrace(source, code, 1, debug);

        const std::string shaped = Output(other, 1, debug);
        INFO(shaped);
        CHECK(std::regex_search(shaped, std::regex(R"(if \w+ > \w+\.count then\n)")));
        CHECK(std::regex_search(shaped, std::regex(R"(if \w+ > #\w+ then\n)")));
        CHECK(std::regex_search(shaped, std::regex(R"(if \w+\(\w+\) < \w+ then\n)")));
        CheckSameTrace(other, shaped, 1, debug);
    }
}

TEST_CASE("A value or-ed into a local stays a local for a later field store; a field store of or stays folded", "[Decompiler][Behaviour][Lifting]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local M = {}\nlocal function run(a, b, f)\nlocal v = a or b\nf(v)\nM.x = v\nM.y = a or b\nM.z = {\n    p = a,\n    q = b,\n}\n"
        "print(M.x, M.y, M.z.p, M.z.q)\nend\nrun(1, 2, print)\nrun(nil, 3, print)\n";
    const std::string twice =
        "local M = {}\nlocal function run(a, b, f)\nlocal v = a or b\nf(v)\nM.x = v\nM.w = v\nM.y = a or b\n"
        "print(M.x, M.w, M.y)\nend\nrun(1, 2, print)\nrun(false, 3, print)\n";
    const std::string code = Output(source, 1, 1);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(const (\w+) = \w+ or \w+\n\s*\w+\(\1\)\n\s*\w+\.x = \1\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\w+\.y = \w+ or \w+\n)")));
    CHECK(std::regex_search(code, std::regex(R"(\w+\.z = \{ p = \w+, q = \w+ \}\n)")));
    CheckSameTrace(source, code, 1, 1);

    const std::string shared = Output(twice, 1, 1);
    INFO(shared);
    CHECK(std::regex_search(shared, std::regex(R"(const (\w+) = \w+ or \w+\n[\s\S]*\w+\.w = \1\n)")));
    CHECK(std::regex_search(shared, std::regex(R"(\w+\.y = \w+ or \w+\n)")));
    CheckSameTrace(twice, shared, 1, 1);
}

TEST_CASE("A loop that sets x and breaks out returns x once; a loop arm returning another value keeps it", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local function scan(list, f)\nlocal x = 0\nfor i = 1, #list do\nx = list[i]\nif f(i) then break end\nend\nreturn x\nend\n"
        "local function scan2(list, f)\nlocal x = 0\nfor i = 1, #list do\nx = list[i]\nif f(i) then return 9 end\nend\nreturn x\nend\n"
        "local function scan3(list, f)\nlocal x = 0\nlocal i = 1\nwhile i <= #list do\nx = list[i]\nif f(i) then break end\ni += 1\nend\nreturn x\nend\n"
        "local hit = function(i) return i == 2 end\nprint(scan({ 5, 6, 7 }, hit), scan2({ 5, 6, 7 }, hit), scan3({ 5, 6, 7 }, hit))\n";
    const std::string code = Output(source, 1, 1);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(if \w+\(\w+\) then\n\s*break\n\s*end\n\s*end\n\n\s*return \w+\n)")));
    CHECK(std::regex_search(code, std::regex(R"(if \w+\(\w+\) then\n\s*return 9\n\s*end\n\s*end\n\n\s*return \w+\n)")));
    CHECK(std::regex_search(code, std::regex(R"(while \w+ <= #\w+ do\n[\s\S]*break\n[\s\S]*end\n\n\s*return \w+\n)")));
    CHECK(CountOf(code, "return 9") == 1);
    CheckSameTrace(source, code, 1, 1);
}

TEST_CASE("A negated and/or test is spelled as the negated terms; order comparisons and values keep their spelling", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local function run(a, b, x, f)\nlocal c = 0\nif not (a == x and b) then f(1) end\nif not (a or b) then f(2) end\n"
        "while not (c ~= x and not b) and c < 3 do c += 1 end\nlocal v = not (a and b)\nf(v)\nend\n"
        "local function order(p, q, r, f)\nif not (p < q and r) then f(3) end\nend\n"
        "run(1, true, 1, print)\nrun(2, false, 2, print)\norder(1, 2, true, print)\n";
    for (const int debug : {1, 2}) {
        const std::string code = Output(source, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(if \w+ ~= \w+ or not \w+ then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if not \w+ and not \w+ then\n)")));
        CHECK(std::regex_search(code, std::regex(R"(while \(\w+ == \w+ or \w+\) and \w+ < 3 do\n)")));
        CHECK(std::regex_search(code, std::regex(R"(= not \(\w+ and \w+\)\n)")));
        CHECK(std::regex_search(code, std::regex(R"(if not \(\w+ < \w+ and \w+\) then\n)")));
        CheckSameTrace(source, code, 1, debug);
    }
}

TEST_CASE("A parallel assignment of choices is one statement; separate stores of choices stay apart", "[Decompiler][Behaviour][MultipleAssignment]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local function fill(c, r, g, b, fb)\nc[1], c[2], c[3] = r or fb[1], g or fb[2], b or fb[3]\nreturn c\nend\n"
        "local function field(t, p, q)\nt.x, t.y = p or 1, q or 2\nreturn t\nend\n"
        "local function split(c, r, g, fb)\nc[1] = r or fb[1]\nc[2] = g or fb[2]\nreturn c\nend\n"
        "local fb = { 7, 8, 9 }\nprint(fill({}, nil, 2, nil, fb)[2], field({}, nil, 5).x, field({}, 1).y, split({}, nil, false, fb)[1])\n";
    for (const int debug : {1, 2}) {
        const std::string code = Output(source, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"((\w+)\[1\], \1\[2\], \1\[3\] = \w+ or \w+\[1\], \w+ or \w+\[2\], \w+ or \w+\[3\]\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)\.x, \1\.y = \w+ or 1, \w+ or 2\n)")));
        CHECK_FALSE(std::regex_search(code, std::regex(R"(\w+\[1\], \w+\[2\] = )")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)\[1\] = \w+ or \w+\[1\]\n\s*\1\[2\] = \w+ or \w+\[2\]\n)")));
        CheckSameTrace(source, code, 1, debug);
    }
}

TEST_CASE("Declarations and stores written on one line stay one statement", "[Decompiler][Lifting]") {
    const std::string source =
        "local M = {}\nlocal kind, call = type, pcall\nlocal deep = { m = math }\nlocal root, tau = deep.m.sqrt, deep.m.pi\nfunction M.a(o, r, g, fb)\n"
        "local x, y = r or 1, g or 2\nlocal cell = o[g]\ncell[1], cell[2] = r or fb[1], g or fb[2]\ncell.p, cell.q = o.p, o.q\nM.last, M.first = x, y\n"
        "return root(tau), kind(cell), call(o)\nend\nreturn M\n";
    for (const int debug : {1, 2}) {
        const std::string code = Output(source, 1, debug);
        INFO(code);
        CHECK(std::regex_search(code, std::regex(R"(const \w+, \w+ = type, pcall\n)")));
        CHECK(std::regex_search(code, std::regex(R"(const \w+, \w+ = \w+\.m\.sqrt, \w+\.m\.pi\n)")));
        CHECK(std::regex_search(code, std::regex(R"(const \w+, \w+ = \w+ or 1, \w+ or 2\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)\[1\], \1\[2\] = \w+ or (\w+)\[1\], \w+ or \2\[2\]\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)\.p, \1\.q = (\w+)\.p, \2\.q\n)")));
        CHECK(std::regex_search(code, std::regex(R"((\w+)\.last, \1\.first = \w+, \w+\n)")));
    }

    // a line of their own each; a line shared with something else; a value made from the one before; a value read again
    const std::string apart = Output(
        "local M = {}\nlocal function twice(x) return x + x end\nlocal one = require(\"one\")\nlocal two = require(\"two\")\nfunction M.a(o, r, g, fb)\nlocal x = o.x\n"
        "local y = o.y\nlocal cell = o[g]\nlocal v = r or fb[1]\nlocal w = g or fb[2]\ncell[1] = v\ncell[2] = w\ncell.p = x\ncell.q = y\n"
        "local n = o.n fb(n) local m = o.m\nlocal s = o.s local t = s.t\nfb(m, s, t)\nend\nreturn { M, twice, one, two }\n",
        1, 1
    );
    INFO(apart);
    CHECK_FALSE(std::regex_search(apart, std::regex(R"(\n\s*(const|local) \w+, )")));
    CHECK_FALSE(std::regex_search(apart, std::regex(R"(\n\s*\w+(\.\w+|\[\d\]), )")));
    CHECK(std::regex_search(apart, std::regex(R"(const (\w+) = \w+\.s\n\s*const \w+ = \1\.t\n)")));
}

TEST_CASE("A skip point wraps the rest of a loop body unless its test prints as a continue", "[Decompiler][Loops][Behaviour]") {
    fuzz::EnableLuauFlags();
    const auto [head, foot] = GENERATE(table<std::string, std::string>({
        {"for i = 1, 12 do\n", "end\n"},
        {"local i = 0\nwhile i < 12 do\ni = i + 1\n", "end\n"},
        {"for i in ipairs({ 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12 }) do\n", "end\n"},
    }));
    const auto [test, continues] = GENERATE(table<std::string, bool>({
        {"a == 1 and b == 2", false}, {"not x", false}, {"x", false}, {"x or y", false}, {"not (a < b)", false}, {"a < b", true},
        {"a < b or y", true},
    }));
    const auto [optimization, debug] = GENERATE(std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string source = "local acc = {}\n" + head + "local a, b, x, y = i % 3, i % 2, i % 4 == 0, i % 5 == 0\nif " + test +
                               " then continue end\nacc[#acc + 1] = i\nacc[#acc + 2] = i\nacc[#acc + 3] = i\n" + foot +
                               "print(table.concat(acc, \",\"))\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK((CountOf(code, "continue") > 0) == continues);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A skip point before a rest that ends in break or return wraps it", "[Decompiler][Loops][Behaviour]") {
    fuzz::EnableLuauFlags();
    const std::string exit = GENERATE(as<std::string>{}, "break\n", "return acc\n");
    const int debug = GENERATE(1, 2);
    const std::string source = "local function run(n)\nlocal acc = {}\nfor i = 1, n do\nlocal a, b = i % 3, i % 2\nif a == 1 and b == 0 then continue end\n"
                               "acc[#acc + 1] = i\n" + exit + "end\nreturn acc\nend\nprint(table.concat(run(12), \",\"))\n";
    const auto code = Output(source, 1, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "continue") == 0);
    CheckSameTrace(source, code, 1, debug);
}

TEST_CASE("A skip point in a repeat body wraps the rest when the until reads a local declared before it", "[Decompiler][Loops][Behaviour]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local n, seen = 0, {}\nrepeat\nn = n + 1\nlocal z = n * 2\nif n % 3 == 1 then continue end\nseen[#seen + 1] = z\nuntil z > 10\n"
        "print(table.concat(seen, \",\"))\n";
    const int debug = GENERATE(1, 2);
    const auto code = Output(source, 1, debug);
    INFO(code);
    CHECK(CountOf(code, "continue") == 0);
    CheckSameTrace(source, code, 1, debug);
}

TEST_CASE("Skip points in an arm closing a loop body follow the same rule", "[Decompiler][Loops][Behaviour]") {
    fuzz::EnableLuauFlags();
    const auto [test, continues] = GENERATE(table<std::string, bool>({{"b == 1", false}, {"a < b", true}}));
    const int debug = GENERATE(1, 2);
    const std::string source =
        "local acc = {}\nfor i = 1, 12 do\nlocal a, b, x = i % 3, i % 2, i % 4 == 0\nif a == 0 then\nacc[#acc + 1] = -1\nif " + test +
        " then continue end\nacc[#acc + 1] = -2\nelse\nif x then continue end\nacc[#acc + 1] = -3\nend\nend\nprint(table.concat(acc, \",\"))\n";
    const auto code = Output(source, 1, debug);
    INFO(source << "\n" << code);
    CHECK((CountOf(code, "continue") > 0) == continues);
    CheckSameTrace(source, code, 1, debug);
}

TEST_CASE("A negated test with order comparisons is spelled as one negated group in ifs, while and until", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local function run(x, y, a, b, ok, f)\nlocal n = 0\nif not (x and y and a >= 0 and a <= 100) then f(1) end\n"
        "if not (x and a < b) then f(2) end\nwhile not (ok and n > 3) do n += 1 end\n"
        "repeat n += 1 until not (y and n < b)\nlocal v = not (x and a > b)\nf(v, n)\nend\n"
        "run(true, true, 5, 3, true, print)\nrun(false, true, -1, 7, true, print)\nrun(true, false, 200, 2, true, print)\n";
    const int debug = GENERATE(1, 2);
    const auto code = Output(source, 1, debug);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(if not \(\w+ and \w+ and \w+ >= 0 and \w+ <= 100\) then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(if not \(\w+ and \w+ < \w+\) then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(while not \(\w+ and \w+ > 3\) do\n)")));
    CHECK(std::regex_search(code, std::regex(R"(until not \(\w+ and \w+ < \w+\)\n)")));
    CHECK(std::regex_search(code, std::regex(R"(= not \(\w+ and \w+ < \w+\)\n)")));
    CheckSameTrace(source, code, 1, debug);
}

TEST_CASE("Negated comparisons beside other terms of a test or a value keep their spelling", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string source =
        "local function run(v, r, len, e, m, a, b, f)\nif type(v) ~= \"number\" or not (v >= 0 and v <= 1) then f(1) end\n"
        "if type(r) ~= \"number\" or not (r > 0) then f(2) end\nif len < 1 or len > 40 or not (e >= 0 and e <= m) then f(3) end\n"
        "if not a or not b then f(4) end\nlocal w = not (a and b < len)\nf(w)\nend\n"
        "run(0.5, 2, 3, 1, 2, true, 1, print)\nrun(\"x\", -1, 50, 1, 2, false, 5, print)\nrun(1, \"y\", 0, -3, 4, nil, 2, print)\n";
    const int debug = GENERATE(1, 2);
    const auto code = Output(source, 1, debug);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(if type\(\w+\) ~= "number" or not \(\w+ >= 0 and \w+ <= 1\) then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(if type\(\w+\) ~= "number" or not \(\w+ > 0\) then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(if \w+ < 1 or \w+ > 40 or not \(\w+ >= 0 and \w+ <= \w+\) then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(if not \w+ or not \w+ then\n)")));
    CHECK(std::regex_search(code, std::regex(R"(= not \(\w+ and \w+ < \w+\)\n)")));
    CheckSameTrace(source, code, 1, debug);
}

// The words that shape the control flow, in order.
static std::string Skeleton(const std::string &code) {
    static const std::regex words(R"(\b(if|elseif|else|end|for|while|repeat|until|break|continue|return|function)\b)");
    std::string skeleton;
    for (std::sregex_iterator at(code.begin(), code.end(), words), none; at != none; ++at)
        skeleton += at->str() + ' ';
    return skeleton;
}

TEST_CASE("With lines, branches come back the way they were written", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        // nested tests, and one test over several lines
        "if x.a then\nif x.b then\nf(1)\nend\nend\nf(2)\n", "if\nx.a\nand x.b\nthen\nf(1)\nend\nf(2)\n", "if x.a\nand x.b then\nf(1)\nend\nf(2)\n",
        // skip guards on lines of their own, and on one
        "for _, v in x.list do\nif v.a then\ncontinue\nend\nif not v.b then\ncontinue\nend\nf(v.k)\nend\n",
        "for _, v in x.list do\nif v.a or v.b\nor v.c then\ncontinue\nend\nf(v.k)\nf(1)\nend\n",
        "for _, v in x.list do\nif v.a then\nf(v.k)\ncontinue\nend\nlocal n = f(v.k)\nif not n then\ncontinue\nend\nf(n)\nend\n",
        "for _, v in x.list do\nif v.a then\nf(v.k)\nelse\nlocal n = f(v.k)\nif n then\nf(n)\nend\nend\nend\n",
        // a chain and separate guards, with arms that leave
        "if x.a then\nreturn f(1)\nend\nif x.b then\nreturn f(2)\nend\nreturn f(3)\n", "if x.a then\nreturn f(1)\nelseif x.b then\nreturn f(2)\nend\nreturn f(3)\n",
        "if x.a then return f(1) end\nif x.b then return f(2) end\nreturn f(3)\n",
        "if x.a then\nif f(x.k) then\nreturn 1\nend\nreturn 2\nelseif x.b then\nreturn 3\nend\nif x.c then\nf(2)\nend\nreturn 4\n",
        // an order test and its else, and the same negated over three lines
        "for i, v in x.list do\nif i < x.k then\nf(v.k)\nelse\nbreak\nend\nend\nf(2)\n", "if x.k > 3 then\nf(1)\nelse\nreturn f(2)\nend\n",
        "for i, v in x.list do\nif not (i < x.k) then\nbreak\nend\nf(v.k)\nf(i)\nend\nf(2)\n",
        // a guard in an arm that returns, choices in a loop, and a chain with code behind it
        "if x.a then\nlocal n = f(x.k)\nif not n then return f(2) end\nlocal m = f(3)\nreturn n, m\nend\nf(4)\nreturn nil\n",
        "if x.a then\nlocal n = f(x.k)\nif n == 9 then\nreturn f(2)\nend\nlocal m = f(3)\nreturn m, n\nend\nreturn f(4)\n",
        "for _, v in x.list do\nif v.a then\nlocal n = f(v.k)\nif n then\nreturn v.k, n\nend\nelseif f(2) then\nreturn v.k\nend\nend\nreturn nil\n",
        "if x.k < 3 then\nreturn 1, 2\nelseif x.k < 5 then\nfor i = 1, 2 do\nf(i)\nend\nreturn 3\nelseif x.a then\nreturn 4\nelseif x.b then\nif x.c then\nf(1)\nend\nreturn 5\nend\nf(2)\n",
        // a return that is written, and none where an arm only runs on to the end
        "if x.a then\nf(1)\nelse\nif x.b then\nf(2)\nreturn\nend\nf(3)\nend\n", "if x.a then\nf(1)\nelseif x.b then\nf(2)\nelse\nf(3)\nend\n",
        "if x.a then\nif x.b and x.c then\nf(1)\nreturn\nend\nf(2)\nelse\nf(3)\nend\n", "if x.a then\nif x.b then\nf(1)\nelse\nf(2)\nend\nelse\nf(3)\nend\n",
        "local r\nif x.a then\nr = f(1)\nelseif x.b then\nr = f(2)\nend\nreturn r\n",
        // guards that say something first, and a chain, with their arms on one line each
        "if x.a then f(1) return end\nlocal n = f(x.k)\nif not n then f(2) return end\nf(n)\nf(3)\n",
        "f(function(z)\nif x.a then f(1) return end\nif x.b then f(z) return end\nx.k = 2\nf(x.k)\nend)\n",
        "if x.a then f(1)\nelseif x.b then f(2)\nelse f(3) end\n", "if x.a then f(1)\nelseif x.b then f(2)\nelseif x.c then\nx.k = 2\nf(x.k)\nend\n",
        // a break to a return of what the loop found, and a return of something else
        "local r = 0\nfor _, v in x.list do\nif v.a then\nr = v.k\nbreak\nend\nf(v.k)\nend\nreturn r\n", "for _, v in x.list do\nif v.a then\nreturn v.k\nend\nf(v.k)\nend\nreturn x.k\n",
        // the arm that comes first stays first, whatever its test negates
        "if f(x.k) and not (x.a and x.b) and x.c then\nf(1)\nelse\nf(2)\nend\nreturn x.k\n",
        // two arms that do the same are the author's
        "if x.a then\nf(1)\nelse\nf(1)\nend\nreturn x.k\n",
        // a local returned on lines of its own, behind a test of one term and of two, and once behind both arms
        "local n = f(0)\nif x.a and x.b then\nf(1)\nreturn n\nend\nf(2)\nreturn n\n",
        "local n = f(0)\nif x.a and x.b then\nf(1)\nelse\nf(2)\nend\nreturn n\n",
        "local n = f(0)\nif x.a then\nx.k = n\nreturn n\nend\nif x.b then\nif x.k == n then\nx.k = 1\nreturn n\nend\nend\nif x.c then return nil end\n"
    );
    const std::string source = "local function run(x, f)\n" + body +
                               "end\nfor bits = 0, 7 do\nlocal function make(b, k, list) return { a = b % 2 == 1 or nil, b = b // 2 % 2 == 1, c = b // 4 == 1, k = k, list = list } end\n"
                               "print(run(make(bits, 9, { make(bits, 1), make(7 - bits, 2), make(bits // 2, 3) }), function(v)\nif type(v) == \"function\" then\nreturn v(4)\nend\nprint(v)\nreturn v ~= 2 and v\nend))\nend\n";
    const auto code = Output(source, 1, 1);
    INFO(source << "\n" << code);
    CHECK(Skeleton(code) == Skeleton(source));
    for (const auto &[optimization, debug] : {std::pair{0, 0}, {0, 1}, {1, 0}, {1, 1}, {2, 1}})
        CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("A choice whose value is made in its arm is an if-expression", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string choice = GENERATE(as<std::string>{}, "if x.a then { k = 1 } else nil", "if x.a then -n else n", "if x.a then function() return n end else nil",
                                        "x.a and { k = 1 } or nil", "x.a and -n or n");
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const std::string source = "local function run(x, f)\nlocal n = f(x.k) + 1\nf(" + choice + ")\nreturn " + choice +
                               "\nend\nfor bits = 0, 3 do\nprint(type(run({ a = bits % 2 == 1, k = bits }, function(v) print(type(v)) return v end)))\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    const std::string body = code.substr(0, code.find("for "));
    CHECK(CountOf(body, choice.starts_with("if") ? "if " : " and ") == 2);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A script that negates one group as a whole does so with the others", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const auto [first, groups] = GENERATE(table<std::string, int>({
        {"if not (x.a and x.k > 1) then\nreturn 1\nend\n", 2},
        // each term has its own spelling here
        {"if not x.a or x.k <= 1 then\nreturn 1\nend\n", 0},
        {"if not (x.k > 0 and x.k < 3) then\nreturn 1\nend\n", 1},
    }));
    const auto [optimization, debug] = GENERATE(std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const std::string source = "local function run(x, f)\n" + first +
                               "if not (x.b and x.c) then\nf(2)\nend\nif not x.b or x.k == 2 then\nf(3)\nend\nreturn 4\nend\n"
                               "for bits = 0, 15 do\nprint(run({ a = bits % 2 == 1, b = bits // 2 % 2 == 1, c = bits // 4 % 2 == 1, k = bits % 5 }, print))\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "not (") == static_cast<size_t>(groups));
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A value returned with a default is one expression", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const auto [body, whole] = GENERATE(table<std::string, bool>({
        {"return x.a and x.b and (f(x.k) or 0) or 0\n", true},
        {"return if x.a then f(x.k) or x.b else x.b\n", true},
        {"return x.a and (f(x.k) or z) or z\n", true},
        {"return true, if x.a then x.b else f(x.k)\n", true},
        {"local n = f(x.k)\nreturn n, x.a and x.b or n\n", true},
        {"return if f(x.k) then z else w\n", true},
        // tests written as statements stay
        {"if f(x.k) then\nreturn z\nend\nreturn w\n", false},
        {"if x.a then\nlocal n = f(x.k)\nif n then\nreturn n\nend\nend\nreturn 0\n", false},
        {"local n = f(x.k)\nif not n then\nreturn 0\nend\nreturn n\n", false},
        {"if x.a then\nreturn f(x.k) or 0\nend\nreturn 0\n", false},
    }));
    const auto [optimization, debug] = GENERATE(std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2});
    const std::string source = "local z, w = 5, 6\nlocal function run(x, f)\n" + body +
                               "end\nfor bits = 0, 7 do\nprint(run({ a = bits % 2 == 1, b = bits > 3 and 3, k = bits }, function(v) print(v) return v % 3 ~= 0 and v end))\nend\nz, w = w, z\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK((CountOf(code, " then\n") == 0) == whole);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A call that ends an arm beside another comes back whole", "[Decompiler][Behaviour][InlineCalls]") {
    fuzz::EnableLuauFlags();
    const std::string helper = GENERATE(as<std::string>{}, "print(x, db)\ncb()\n", "if db then\nprint(x, type(cb))\nelse\ncb()\nend\n");
    const std::string body = GENERATE(
        as<std::string>{}, "if q then\nreturn\nend\nq = true\n", "if q then\nreturn\nend\nq = true\nhelper(1, print)\n",
        "helper(1, function()\nq = not q\nprint(q, db)\nend)\n", "if q then\nreturn\nend\nhelper(2, function()\nq = not q\nprint(q, db)\nend)\n"
    );
    const std::string rest = GENERATE(as<std::string>{}, "else\narg.x = 1\nend\n", "elseif event == \"b\" then\nif arg.k == 2 then\nouter()\nend\nend\n",
                                      "return\nend\narg.x = 2\n");
    const int debug = GENERATE(1, 2);
    const std::string source = "local q, db = false, nil\nlocal function helper(x, cb)\n" + helper + "end\nlocal function outer()\n" + body +
                               "end\nlocal function run(event, arg)\nif event == \"a\" then\ndb = arg.db\nouter()\n" + rest +
                               "end\nfor bits = 0, 15 do\nlocal arg = { k = bits // 4, db = bits % 4 > 1 }\nrun(bits % 2 == 0 and \"a\" or \"b\", arg)\nprint(arg.x, q, db)\nend\n";
    const auto code = Output(source, 2, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "outer()") == CountOf(source, "outer()"));
    CheckSameTrace(source, code, 2, debug);
}

TEST_CASE("A function that reads a constant table's fields is called again where it was inlined", "[Decompiler][Behaviour][InlineCalls]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(
        as<std::string>{}, "local v = A[x.y] or A.name\nprint(v)\nreturn v", "print(x.y)\nreturn x.y or A.name", "print(x.k)\nreturn (x.k or A.n) + 1",
        "if x.y == A.name then\nprint(x.k)\nend\nreturn x.k", "if x.k > A.n then\nprint(x.k)\nend\nreturn x.name",
        "print(x.k - A.n, A.n - x.k, x.k / A.n)\nreturn x.k", "print(x.name .. A.name .. x.name)\nreturn 5", "print(if x.y then A.n else 7)\nreturn x.y",
        "for i = 1, A.n do\nprint(i, x.k)\nend\nreturn x.k",
        "if x.y then\nreturn A.name\nend\nreturn x.k"
    );
    // a table something else is done with is no constant
    const auto [use, holds] = GENERATE(table<std::string, bool>({{"", true}, {"A.n = 4\n", false}, {"print(#A.name, type(rawget(A, \"n\")))\n", false}}));
    const int debug = GENERATE(1, 2);
    const std::string source = "local A = { name = \"ok\", n = 6 }\n" + use + "local function f(x)\n" + body +
                               "\nend\nlocal function g(k)\nk.r = f(k)\nend\nlocal function h(k, m)\nif m then\nf(k)\nelse\nf(m or k)\nend\nprint(k.r)\nend\n"
                               "for i = 1, 8 do\nlocal k = { k = i, name = `n{i}`, y = if i % 3 == 0 then \"ok\" elseif i % 3 == 1 then \"n\" else nil }\ng(k)\nh(k, i > 3)\nend\n";
    const auto code = Output(source, 2, debug);
    INFO(source << "\n" << code);
    if (holds)
        CHECK(CountOf(code, "f(k)") + CountOf(code, "f(arg0)") >= 2);
    CheckSameTrace(source, code, 2, debug);
}

TEST_CASE("What the caller does with an inlined call's value is no part of the call", "[Decompiler][Behaviour][InlineCalls]") {
    fuzz::EnableLuauFlags();
    const auto [body, call, expected] = GENERATE(table<std::string, std::string, std::string>({
        {"return byte(\"0\") <= c and c <= byte(\"9\")", "w(c)", "return c >= 48 and c <= 57"},
        {"return c == byte(\" \") or c == byte(\"\\t\") or c == 50", "w(c)", "return c == 32 or c == 9 or c == 50"},
        {"return { twice(c), twice(c + 1) }", "#w(c)", "w("},
        {"return { twice(c) }", "w(c)[1]", "w("},
        {"return { a = twice(c) }", "w(c).a", "w("},
        {"if c > 40 then\nreturn { twice(c) }\nend\nreturn { c, c }", "#w(c)", "w("},
    }));
    const int debug = GENERATE(1, 2);
    const std::string source = "local function byte(s)\nreturn string.byte(s)\nend\nlocal function twice(n)\nprint(n)\nreturn n * 2\nend\nlocal function w(c)\n" + body +
                               "\nend\nlocal function run(c)\nprint(" + call + ")\nend\nfor _, c in { 9, 32, 47, 48, 50, 57, 58 } do\nrun(c)\nend\n";
    auto code = Output(source, 2, debug);
    INFO(source << "\n" << code);
    for (const std::string parameter : {"value", "arg0"})
        code = std::regex_replace(code, std::regex("\\b" + parameter + "\\b"), "c");
    CHECK(CountOf(code, expected) >= (expected == "w(" ? 2 : 1));
    CheckSameTrace(source, code, 2, debug);
}

TEST_CASE("An argument folded into a power is worked back from it", "[Decompiler][Behaviour][InlineCalls]") {
    fuzz::EnableLuauFlags();
    const auto [body, call] = GENERATE(table<std::string, std::string>({
        {"local m = 10 ^ (d or 1)\nreturn math.floor(n * m + 0.5) / m", "round(k, 2)"},
        {"local m = 10 ^ d\nreturn math.floor(n * m + 0.5) / m", "round(k, 3)"},
        {"local m = 10\nm = m ^ -d\nreturn math.floor(n / m) * m", "round(k, 2)"},
        {"return n * d ^ 2", "round(k, 7)"},
        {"return n * d * 2", "round(k, 50)"},
    }));
    const int debug = GENERATE(1, 2);
    const std::string source = "local function round(n, d)\n" + body + "\nend\nlocal function run(k)\nk = k / 7\nprint(" + call + ")\nreturn math.floor(k * 100 + 0.5) / 100\nend\n" +
                               "for i = 1, 9 do\nprint(run(i))\nend\n";
    auto code = Output(source, 2, debug);
    INFO(source << "\n" << code);
    const auto argument = call.substr(call.find(','));
    CHECK(CountOf(code, argument) == 1);
    // the same sum written out by hand is no call
    CHECK(CountOf(code, "* 100 + 0.5) / 100") == 1);
    CheckSameTrace(source, code, 2, debug);
}

TEST_CASE("A constant local stays declared where it is read by name", "[Decompiler][Behaviour][Literals]") {
    fuzz::EnableLuauFlags();
    const std::string value = GENERATE(as<std::string>{}, "\"a\\0b c\"", "\"word\"", "7", "2.5", "true");
    const bool text = value[0] == '"';
    const std::string read = text ? "#held" : "held";
    const std::string source = "local held = " + value + "\nlocal function f(n)\nlocal own = " + value + "\nprint(n, " + read + ", own)\nif own == n then\nprint(\"same\")\nend\nreturn own, " +
                               read + "\nend\nprint(f(7))\nprint(f(\"word\"))\n";
    const int debug = GENERATE(1, 2);
    const auto code = Output(source, 0, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "= " + (value == "\"a\\0b c\"" ? std::string{"\"a\\000b c\""} : value) + "\n") == 2);
    if (debug == 2)
        CHECK(CountOf(code, read) >= 2);
    CheckSameTrace(source, code, 0, debug);
}

TEST_CASE("Code no path reaches stays unless clean-up is asked for", "[Decompiler][Behaviour][DeadCode]") {
    fuzz::EnableLuauFlags();
    // where a program can be changed is worth seeing even where it never runs: a constant may be patched
    const std::string cold = GENERATE(
        as<std::string>{}, "if DEBUG then\nprint(\"cold\", v)\nend", "if LEVEL > 5 then\nprint(\"cold\", v)\nelseif LEVEL == 3 then\nprint(\"warm\")\nend",
        "local on = false\nif on then\nprint(\"cold\", v)\nend", "local mode = 1\nwhile mode == 2 do\nprint(\"cold\", v)\nmode = 3\nend",
        "for i = 1, 0 do\nprint(\"cold\", i)\nend", "local flag = nil\nif not flag then\nprint(\"warm\")\nelse\nprint(\"cold\", v)\nend",
        "if false then\nprint(\"cold\")\nend", "while false do\nprint(\"cold\")\nend", "if v > 3 then\nif v < 2 then\nprint(\"cold\", v)\nend\nprint(\"warm\")\nend",
        "if not DEBUG then\nprint(\"warm\")\nelse\nprint(\"cold\", v)\nend", "print(DEBUG and \"cold\" or v)", "repeat\nprint(\"cold\", v)\nuntil true"
    );
    const std::string source = "local DEBUG = false\nlocal LEVEL = 3\nlocal function f(v)\n" + cold + "\nreturn v\nend\nprint(f(1))\nprint(f(4))\n";
    const int debug = GENERATE(1, 2);
    const auto code = Output(source, 0, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "\"cold\"") == 1);
    CHECK((cold.ends_with("until true") == (CountOf(code, "until true") == 1)));
    CheckSameTrace(source, code, 0, debug);

    // a clean-up asked for once is not carried into the next program
    Decompiler decompiler;
    const auto flags = DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops;
    const auto cleaned = decompiler.DecompileTestCode(source, flags | DecompilerFlags::OptimizeIR, {0, debug});
    REQUIRE(cleaned.resultCode == DecompileResult::Success);
    CheckSameTrace(source, cleaned.decompilationOutput, 0, debug);
    CHECK(decompiler.DecompileTestCode(source, flags, {0, debug}).decompilationOutput == code);
}

TEST_CASE("A body the compiler jumps over is shown behind the constant that shuts it off", "[Decompiler][Behaviour][DeadCode]") {
    fuzz::EnableLuauFlags();
    // the brackets keep the compiler from leaving the body out
    const std::string body = GENERATE(
        as<std::string>{}, "if (x and DEBUG) then\nprint(\"cold\", x)\nend", "if (x and DEBUG) then\nprint(\"cold\", x)\nelse\nprint(\"warm\")\nend",
        "if (x and DEBUG) then\nprint(\"cold\", x)\nelseif y then\nprint(\"warm\")\nelse\nprint(\"other\")\nend",
        "if y then\nprint(\"warm\")\nelseif (x and DEBUG) then\nprint(\"cold\", x)\nelse\nprint(\"other\")\nend", "if (x and DEBUG) then\nfor i = 1, x do\nprint(\"cold\", i)\nend\nend",
        "while x and DEBUG do\nprint(\"cold\")\nend", "if (x and DEBUG) then\nreturn \"cold\"\nend",
        "for i = 1, 3 do\nif (x and DEBUG) then\nprint(\"cold\")\nbreak\nend\nprint(i)\nend", "for i = 1, 3 do\nif (x and DEBUG) then\nprint(\"cold\")\ncontinue\nend\nprint(i)\nend",
        "if (x and DEBUG) then\nwhile y do\ny = print(\"cold\", x)\nend\nelse\nprint(\"warm\")\nend", "if (x and LEVEL > 5) then\nprint(\"cold\", x)\nend",
        "if (x and DEBUG and y) then\nprint(\"cold\", x)\nend"
    );
    const std::string source = "local DEBUG = false\nlocal LEVEL = 3\nlocal function f(x, y)\n" + body + "\nreturn y\nend\nprint(f(1, false))\nprint(f(nil, true))\nprint(f(false))\n";
    const int optimization = GENERATE(1, 2);
    const auto code = Output(source, optimization, 1);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "\"cold\"") == 1);
    CHECK(CountOf(code, "false") >= 2);
    CheckSameTrace(source, code, optimization, 1);
}

TEST_CASE("A loop keeps the ways out behind a constant that never lets it run", "[Decompiler][Behaviour][DeadCode]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local DEBUG = false\nlocal function f(x, y)\nwhile x and DEBUG do\nif y then break end\nprint(\"cold\")\nend\nreturn y\nend\nprint(f(1, false))\n";
    const auto code = Output(source, 1, 1);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"(while \w+ and false and not \w+ do)")));
    CheckSameTrace(source, code, 1, 1);
}

TEST_CASE("Clean-up keeps a text whose length is all that is read of it", "[Decompiler][Behaviour][Literals]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local word = \"secret text\"\nlocal function f(n)\nlocal own = \"inner words\"\nif #own == 3 then\nprint(\"never\")\nend\nprint(#word + n, #own)\n"
                               "return -#word\nend\nprint(f(1))\n";
    Decompiler decompiler;
    const auto cleaned = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR, {0, 1});
    REQUIRE(cleaned.resultCode == DecompileResult::Success);
    const auto &code = cleaned.decompilationOutput;
    INFO(code);
    CHECK(CountOf(code, "\"secret text\"") == 1);
    CHECK(CountOf(code, "\"inner words\"") >= 1);
    CHECK(CountOf(code, "never") == 0);
    CheckSameTrace(source, code, 0, 1);
}

TEST_CASE("A literal several ways lead to is the middle of one choice", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string value = GENERATE(
        as<std::string>{}, "(a or b) and \"p\" or \"q\"", "(not a or b) and 1 or 2", "(a and b or c) and \"p\" or f(c)",
        // these tests are the program's own
        "a and (f(b) or 0) or 0", "a and 1 or 2", "a and false or 2", "1 or 2"
    );
    const std::string use = GENERATE(as<std::string>{}, "return @", "print(@)", "return { w = @ }");
    auto line = use;
    line.replace(line.find('@'), 1, value);
    const std::string source = "local function f(v)\nprint(\"f\", v)\nreturn v\nend\nlocal function run(a, b, c)\n" + line +
                               "\nend\nfor i = 0, 7 do\nlocal r = run(i % 2 == 1, i % 4 > 1, i > 3)\nprint(type(r) == \"table\" and r.w or r)\nend\n";
    const auto code = Output(source, 0, 2);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, value) == 1);
    CheckSameTrace(source, code, 0, 2);
}

TEST_CASE("A value read after the loop that writes it is declared ahead of the loop", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string loop = GENERATE(
        as<std::string>{}, "repeat\nseen, last = pull(seen)\nuntil seen > 3", "while seen < 4 do\nseen, last = pull(seen)\nend",
        "for i = 1, 3 do\nseen, last = pull(seen)\nend", "repeat\nlocal own\nseen, own = pull(seen)\nprint(own)\nuntil seen > 3"
    );
    const std::string tail = GENERATE(as<std::string>{}, "print(last)", "last, open = pull(last)");
    const std::string source = "local n = 0\nseen = 0\nlocal function pull(v)\nn += 1\nreturn (v or 0) + n, v and v * 2\nend\n"
                               "local function run(box, open)\nlocal held = box.held\nlocal last\nif not (open or not held) then\n" +
                               loop + "\n" + tail +
                               "\nelseif not open then\nopen = last\nend\nlocal rest = box.more and held or seen\nreturn seen, open\nend\n"
                               "print(run({ held = 1 }))\nprint(run({ held = 1 }, 2))\nprint(run({}))\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 2});
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A state that adds to itself keeps the stores it counts from", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        // clang-format off
        "local function run(n)\nlocal total, log = n % 7, {}\nfor i = 1, 4 do\nlocal step, tries = 10, 0\nwhile step ~= 90 do\n"
        "if step == 10 then\ntotal = total + 5\nif tries > 6 then\nstep = step + 20\nelse\nstep = 90\nend\n"
        "elseif step == 30 then\nstep = 40\nelseif step == 40 then\nif i >= 2 then\nstep = step + 50\nelse\nstep = 90\nend\n"
        "elseif step == 50 then\ntries += 1\nif tries < 4 then\nstep = step - 40\nelse\nstep = 40\nend\nend\nend\n"
        "log[#log + 1] = total\nend\nreturn total, table.concat(log, \" \")\nend\nfor k = 0, 7 do print(run(k)) end\n",
        "local function run(n)\nlocal total, log = n % 7, {}\nfor i = 1, 4 do\nlocal step, tries = 10, 0\nrepeat\n"
        "if step == 10 then\ntotal = total + 5\nif tries > 6 then\nstep = step + 20\nelse\nstep = 90\nend\n"
        "elseif step == 30 then\nstep = 40\nelseif step == 40 then\nif i >= 2 then\nstep = step + 50\nelse\nstep = 90\nend\n"
        "elseif step == 50 then\ntries += 1\nif tries < 4 then\nstep = step - 40\nelse\nstep = 40\nend\nend\nuntil step == 90\n"
        "log[#log + 1] = total\nend\nreturn total, table.concat(log, \" \")\nend\nfor k = 0, 7 do print(run(k)) end\n",
        "local function run(n)\nlocal total, spare, used, log = n % 7, n % 5, 0, {}\nlocal step = 718\nlocal tries = 0\n"
        "while step ~= 625 do\nif step ~= 721 then\nif step == 718 then\nend\ntries = tries * 3 + 1 - tries * 2\n"
        "if tries > 2 then\nstep = step + 330\nelse\nstep = 721\nend\nelse\nstep = 625\nend\nend\n"
        "return total, spare, used, table.concat(log, \" \")\nend\nfor k = 0, 7 do\nprint(run(k))\nend\n"
        // clang-format on
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A state set in a loop and beside it is one variable", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        // clang-format off
        "local function run(n)\nlocal total, spare, used, log = n % 7, n % 5, 0, {}\nfor i = 1, 4 do\nlocal step = 314\n"
        "local tries = 0\nwhile step ~= 614 do\nif step == 878 then\nstep = 614\nelse\nif 95 ~= step then\nif 314 == step then\n"
        "log[#log + 1] = total + 19\nstep = step + 361\nelse\nif 677 == step then\nstep = step + 201\nelse\nif step ~= 467 then\n"
        "if 675 == step then\nlog[#log + 1] = total + 1\nif total % 4 == 0 then\nstep = step + -208\nelse\nstep = 755\nend\n"
        "else\nused += 1\nused += 1\ntries += 1\nif tries < 5 then\nstep = step + -441\nelse\nstep = step + -660\nend\nend\n"
        "else\nspare = (spare + 6) % 12\nstep = 677\nend\nend\nend\nelse\nlog[#log + 1] = total + 11\ntries += 1\nstep = 467\n"
        "end\nend\nend\nend\nreturn total, spare, used, table.concat(log, \" \")\nend\nfor k = 0, 7 do\nprint(run(k))\nend\n",
        "local function run(n)\nlocal total, spare, log = n % 7, 0, {}\nfor i = 1, 4 do\nlocal step = 10\nwhile step ~= 90 do\n"
        "if step == 80 then\nstep = 90\nelseif step ~= 20 then\nif step == 10 then\nlog[#log + 1] = total + 19\n"
        "step = step + 40\nelseif step == 70 then\nstep = step + 10\nelseif step ~= 60 then\nif step == 50 then\n"
        "log[#log + 1] = total + 1\nif total % 4 == 0 then\nstep = step + 10\nelse\nstep = 80\nend\nelse\nspare += 1\n"
        "if spare < 5 then\nstep = step - 50\nelse\nstep = step - 60\nend\nend\nelse\nspare += 3\nstep = 70\nend\nelse\n"
        "log[#log + 1] = total + 11\nstep = 60\nend\nend\nend\nreturn total, spare, table.concat(log, \" \")\nend\n"
        "for k = 0, 7 do print(run(k)) end\n"
        // clang-format on
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A recorded name hides an outer one where its author let it", "[Decompiler][Naming]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local log = { n = 1 }\nlocal function run(t)\ndo\nlocal log = t.log\nlog(t)\nlog(t)\nend\nlog.y = t.n\nreturn log.y\nend\n"
                               "local function own(t)\nlocal log = t.log\nlog(t)\nreturn log(t)\nend\nlocal t = { n = 4, log = function(v) print(v.n) end }\n"
                               "print(run(t), own(t), log.n, log.y)\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 2}, std::pair{1, 2}, std::pair{1, 1});
    const std::string code = Output(source, optimization, debug);
    INFO(code);
    if (debug == 2)
        CHECK(CountOf(code, " log = t.log") >= 1);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A store does not move into its constructor past a call kept in between", "[Decompiler][Behaviour][Tables]") {
    fuzz::EnableLuauFlags();
    const std::string between = GENERATE(as<std::string>{}, "not h(5)", "h(5) or 1", "h(5) and 1", "not (h(5) or h(6))", "h(5)");
    const std::string store = GENERATE(as<std::string>{}, "t[f(2)] = 3", "t.k = f(2)", "t[#t + 1] = f(2)");
    const std::string source = "local function f(v)\nprint(\"f\", v)\nreturn v\nend\nlocal function h(v)\nprint(\"h\", v)\nreturn v > 5\nend\n"
                               "local function run(f, h)\nlocal t = { 1, b = 2 }\nlocal q = " +
                               between + "\n" + store + "\nreturn t, q, q\nend\nlocal t, q = run(f, h)\nprint(t[1], t[2], t.b, t.k, q)\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("Fields stored after a list's constructor stay behind it", "[Decompiler][Tables]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local a = { 1, 2 }\na.x = 5\nprint(a, a)\nlocal b = { 1, 2, k = 3 }\nb.x = 5\nprint(b, b)\n"
                               "local c = { 1, k = 3, l = f(), 4 }\nc.x = 5\nc.y = 6\nprint(c, c)\nprint({ 1, 2, k = 3, [f()] = 4 })\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 2});
    const std::string code = Output(source, optimization, debug);
    INFO(code);
    for (const char *kept : {"{ 1, 2 }", ".x = 5\n", "{ 1, 2, k = 3 }", "{ 1, k = 3, l = f(), 4 }", ".y = 6\n", "print({ 1, 2, k = 3, [f()] = 4 })"})
        CHECK(CountOf(code, kept) >= 1);
}

TEST_CASE("Functions of one name in one register are variables of their own", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const std::string again = GENERATE(as<std::string>{}, "f = -n", "print(n)\nf = nil", "f()", "f = f and n\nprint(f)");
    const std::string source = "local n = 0\nrepeat\nlocal function f(k)\nif k > 0 then f(k - 1) end\nreturn k\nend\nfor a in f, 0 do\nprint(a)\nbreak\nend\n"
                               "print(f(2))\nn += 1\nuntil n > 2\nwhile n > 0 do\nn -= 1\nlocal function f() print(\"other\") end\n" +
                               again + "\nend\nprint(n)\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{0, 2}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 2});
    const std::string code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "local function ") == 2);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A test holding a table reads the value the variable had", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string test = GENERATE(
        as<std::string>{}, "{ [v] = v, ... }", "{ [v] = w }", "{ v, w }", "{ a = { v, w }, b = { k = v } }", "next({ v })", "take({ [v] = v })[2]", "t[v]", "v"
    );
    const std::string arm = GENERATE(as<std::string>{}, "\"value\"", "function(p) return p end");
    const std::string source = "local function take(a)\nprint(a[2])\nreturn a\nend\nlocal function run(t, w, ...)\nlocal v = #t\nv = if " + test + " then " + arm +
                               " else ...\nprint(type(v), v ~= nil)\nv = nil\nreturn v\nend\nprint(run({ 1, 2 }, 5, 6))\nprint(run({ 1, 2 }, 5))\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A value taken out of an endless loop is there past it", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string result = GENERATE(as<std::string>{}, "return v", "local w = v + 1\nw = w * 2\nreturn w", "return if v > 3 then v else -v", "return function() return v end");
    const std::string loop = GENERATE(
        as<std::string>{}, "while true do\nlocal v = f()\nif v then\n@\nend\nend", "while true do\nlocal v = f()\nif not v then continue end\n@\nend",
        "repeat\nlocal v = f()\nif v then\n@\nend\nprint(\"again\")\nuntil false"
    );
    const std::string use = GENERATE(
        as<std::string>{}, "local r = pick(q)\nshow(r)", "local t = {}\nt.x = pick(q)\nshow(t.x)", "for i = 1, 3 do\nlocal r = pick(q)\nshow(r)\nend",
        "local r = pick(q)\nlocal function g() return r end\nshow(g())\nr = 7\nshow(g())"
    );
    const std::string source = "local n = 0\nlocal function q() n += 1 return if n % 3 == 0 then n else nil end\n"
                               "local function show(x) print(if type(x) == \"function\" then x() else x) end\nlocal function pick(f)\n" +
                               std::string(loop).replace(loop.find('@'), 1, result) + "\nend\nlocal function run()\n" + use + "\nend\nrun()\nrun()\n";
    const auto [optimization, debug] = GENERATE(std::pair{1, 1}, std::pair{2, 0}, std::pair{2, 1}, std::pair{2, 2});
    const bool recover = GENERATE(false, true);
    Decompiler decompiler;
    const auto flags = recover ? DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline : DecompilerFlags::OmitFissionComments;
    const auto output = decompiler.DecompileTestCode(source, flags, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("An inlined body's captured parameter goes by the caller's name", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(
        as<std::string>{}, "print(7, pick(t.sum, 1))\nreturn keep(n, 2)", "n += pick(7, 9)\nkeep(n)\nreturn n", "local m = pick(n, 1)\nkeep(m)\nreturn keep(n), m",
        "if 1 <= n then\nn -= 1\nfor i = 3, 1, -1 do\ni, n = n, i\nend\nkeep(n)\nelse\nkeep(n)\nend\nreturn n"
    );
    const std::string source = "local later, t = {}, { sum = 40 }\nlocal function keep(a)\nlater[#later + 1] = function(p) return a + p end\nreturn a\nend\n"
                               "local function pick(a, b)\na = 6 % 97\nreturn b\nend\nlocal function run(n)\n" + body + "\nend\n"
                               "for k = 0, 3 do print(run(k)) end\nfor _, g in later do print(g(1)) end\n";
    const auto [optimization, debug] = GENERATE(std::pair{1, 2}, std::pair{2, 0}, std::pair{2, 1}, std::pair{2, 2});
    const bool recover = GENERATE(false, true);
    Decompiler decompiler;
    const auto flags = recover ? DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline : DecompilerFlags::OmitFissionComments;
    const auto output = decompiler.DecompileTestCode(source, flags, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("A chosen value a closure keeps is a new variable on every pass", "[Decompiler][Behaviour][Closures][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string value = GENERATE(as<std::string>{}, "if n > 1 then 5 else n", "n > 1 and 5 or n", "n");
    const std::string before = GENERATE(as<std::string>{}, "", "keep(1)\nkeep(2)\n", "local b = 9\nprint(b)\n");
    const std::string source = "local later = {}\nlocal function keep(b)\nlater[#later + 1] = function(p) b += p return b end\nend\nlocal n = 0\n" + before +
                               "while n < 3 do\nn += 1\nkeep(" + value + ")\nend\nkeep(" + value + ")\nfor _, g in later do print(g(1), g(1)) end\n";
    const auto [optimization, debug] = GENERATE(std::pair{1, 2}, std::pair{2, 0}, std::pair{2, 1}, std::pair{2, 2});
    const bool recover = GENERATE(false, true);
    Decompiler decompiler;
    const auto flags = recover ? DecompilerFlags::OmitFissionComments | DecompilerFlags::RecoverInline : DecompilerFlags::OmitFissionComments;
    const auto output = decompiler.DecompileTestCode(source, flags, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("A loop variable written in an inner loop keeps one cell", "[Decompiler][Behaviour][Closures][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string head = GENERATE(as<std::string>{}, "for k, v in ipairs({ 5, 8 }) do", "for k, v in { 5, 8 } do", "for v = 1, 2 do");
    const std::string inner = GENERATE(
        as<std::string>{}, "while true do\nv, n = n, (n * 3) % 7\nif n == 2 or v == n then break end\n@\nend",
        "repeat\nv = n\nn += 1\n@\nuntil n % 3 == 0", "while n % 5 ~= 0 do\nlocal v = n\nn += 1\n@\nend\nn += 1"
    );
    const std::string source = "local later = {}\nlocal function run(n)\n" + head + "\n" +
                               std::string(inner).replace(inner.find('@'), 1, "later[#later + 1] = function(p) v += p return v end") +
                               "\nend\nend\nrun(1)\nrun(3)\nfor _, g in later do print(g(1)) end\nfor _, g in later do print(g(2)) end\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A tail two ways share runs on both", "[Decompiler][Behaviour][Loops][Dispatch]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local t = { 5, 8, 2 }\nlocal function run(n, fuel)\nn += t[1 + n % 3]\nlocal step = 30\nrepeat\nif step == 96 then\nfuel -= 1\n"
                               "step = 158\nelseif step == 185 then\nn += t[1 + n % 3]\nfuel -= 1\nelseif step == 158 then\nstep += -53\nelse\n"
                               "while true do\nfuel -= 1\nif fuel < 0 then\nprint(\"out\", n)\nbreak\nend\nend\nif n > 4 then\nstep += 66\nelse\n"
                               "step = 158\nend\nend\nuntil step == 105\nlocal v = print(3 * n)\nv = if (v or 0) ~= n and (v or 0) <= n then n else nil\n"
                               "print(\"end\", v)\nreturn fuel or 3\nend\nfor k = 0, 3 do print(run(k, 4)) end\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const bool cleaned = GENERATE(false, true);
    Decompiler decompiler;
    const auto flags = cleaned ? DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR : DecompilerFlags::OmitFissionComments;
    const auto output = decompiler.DecompileTestCode(source, flags, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("A captured loop variable stays one cell however its inner loop ends", "[Decompiler][Behaviour][Closures][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        // nothing but a return leaves the inner loop
        "local later, t, fuel = {}, { 5, 8 }, 5\n"
        "local function run(n)\n"
        "for k, e in ipairs(t) do\n"
        "while true do\n"
        "fuel -= 1\n"
        "e, n = n, 1\n"
        "if fuel < 0 then\n"
        "return 1\n"
        "end\n"
        "local function g(p)\n"
        "return e + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "end\n"
        "end\n"
        "end\n"
        "print(run(3))\n"
        "for _, g in later do\n"
        "print(g(1))\n"
        "end\n",
        "local later, fuel = {}, 4\n"
        "local function run(n)\n"
        "for i = 5, 1, -2 do\n"
        "repeat\n"
        "fuel -= 1\n"
        "i, n = n, 1\n"
        "if fuel < 0 then\n"
        "break\n"
        "end\n"
        "local function g(p)\n"
        "return i + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "until false\n"
        "end\n"
        "end\n"
        "print(run(3))\n"
        "for _, g in later do\n"
        "print(g(1))\n"
        "end\n",
        // the write is on the way out
        "local later = {}\n"
        "local function run(list, stop)\n"
        "for k, e in ipairs(list) do\n"
        "local function g(p)\n"
        "return e + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "if k == stop then\n"
        "e = 100\n"
        "later[#later + 1] = function() return e end\n"
        "break\n"
        "end\n"
        "end\n"
        "for i = 1, 4 do\n"
        "local function g(p)\n"
        "return i + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "if i == stop then\n"
        "i = 200\n"
        "later[#later + 1] = function() return i end\n"
        "return i\n"
        "end\n"
        "end\n"
        "end\n"
        "print(run({4, 5, 6}, 2))\n"
        "for _, g in later do\n"
        "print(g(1))\n"
        "end\n",
        // the arm that leaves is laid out inside the inner loop
        "local later, log, fuel = {}, {}, 4\n"
        "local function run(n)\n"
        "for i = 5, 1, -2 do\n"
        "repeat\n"
        "fuel -= 1\n"
        "i, n = n, 1\n"
        "if fuel < 0 or #log > 3 then\n"
        "print(\"out\")\n"
        "break\n"
        "end\n"
        "local function g(p)\n"
        "return i + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "until false\n"
        "end\n"
        "for k, e in ipairs(log) do\n"
        "break\n"
        "end\n"
        "end\n"
        "print(run(3))\n"
        "for _, g in later do\n"
        "print(g(1))\n"
        "end\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const auto extra = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::RecoverInline, DecompilerFlags::OptimizeIR);
    Decompiler decompiler;
    const auto output = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | extra, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("A state stepped inside a counted loop leaves it one end", "[Decompiler][Behaviour][Loops][Dispatch]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        "local function run()\n"
        "local total = 0\n"
        "for k3, e3 in list do\n"
        "if #log ~= 10 then\n"
        "local s4 = 85\n"
        "while s4 ~= 4 do\n"
        "if s4 == 212 then\n"
        "if 8 > 4 then\n"
        "end\n"
        "else\n"
        "if s4 == 85 then\n"
        "s4 = 4\n"
        "end\n"
        "end\n"
        "end\n"
        "if n < 5 then\n"
        "local n = if 3 >= 1 then if #log >= #list then 10 else 1 else n\n"
        "continue\n"
        "end\n"
        "break\n"
        "end\n"
        "end\n"
        "return if n < n then 8 else 0\n"
        "end\n"
        "list, log, n = { 1, 2, 3 }, { 1, 2 }, 3\n"
        "print(run())\n"
        "n = 9\n"
        "print(run())\n",
        "local function run()\n"
        "\n"
        "for k3, e3 in list do\n"
        "if #log ~= 10 then\n"
        "local s4 = 85\n"
        "while s4 ~= 4 do\n"
        "if s4 == 212 then\n"
        "if 8 > 4 then\n"
        "end\n"
        "else\n"
        "if s4 == 85 then\n"
        "s4 = 4\n"
        "end\n"
        "end\n"
        "end\n"
        "if n < 5 then\n"
        "local m = if #log >= #list then 10 else 1\n"
        "continue\n"
        "end\n"
        "break\n"
        "end\n"
        "end\n"
        "return if n < n then 8 else 0\n"
        "end\n"
        "list, log, n = { 1, 2, 3 }, { 1, 2 }, 3\n"
        "print(run())\n"
        "n = 9\n"
        "print(run())\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const auto extra = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::RecoverInline, DecompilerFlags::OptimizeIR);
    Decompiler decompiler;
    const auto output = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | extra, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("An inner loop can leave the loop around it too", "[Decompiler][Behaviour][Loops][Dispatch]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        "local function run(n, log, fuel)\n"
        "local s9 = 29\n"
        "while s9 ~= 228 do\n"
        "if s9 == 244 then\n"
        "if fuel > 0 and n >= #log then\n"
        "s9 = 29\n"
        "else\n"
        "s9 += -16\n"
        "end\n"
        "elseif s9 == 38 then\n"
        "if fuel > 0 and (#log >= n or 11 <= #log) then\n"
        "s9 = 60\n"
        "else\n"
        "s9 += 157\n"
        "end\n"
        "elseif s9 == 29 then\n"
        "fuel -= 1\n"
        "s9 = 60\n"
        "elseif s9 == 195 then\n"
        "s9 += 33\n"
        "else\n"
        "print(n, fuel, #log)\n"
        "fuel -= 1\n"
        "if n > 2 then\n"
        "s9 = 244\n"
        "else\n"
        "s9 = 38\n"
        "end\n"
        "end\n"
        "end\n"
        "return fuel\n"
        "end\n"
        "for n = 0, 4 do print(run(n, {1, 2, 3}, 6)) end\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const auto extra = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::RecoverInline, DecompilerFlags::OptimizeIR);
    Decompiler decompiler;
    const auto output = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | extra, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("A variable an inlined closure took by value goes on being written", "[Decompiler][Behaviour][Closures][Inline]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        "local later, seen = {}, nil\n"
        "local function keep(a)\n"
        "local function g(p)\n"
        "return a + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "end\n"
        "local function run(n)\n"
        "while n > 0 do\n"
        "n -= 1\n"
        "seen = if n > 2 then (keep(n) or 2) else nil\n"
        "end\n"
        "end\n"
        "print(run(5), seen)\n"
        "for _, g in later do\n"
        "print(g(1))\n"
        "end\n",
        "local later = {}\n"
        "local function keep(a)\n"
        "local function g(p)\n"
        "return a + p\n"
        "end\n"
        "later[#later + 1] = g\n"
        "end\n"
        "local function run(n)\n"
        "keep(n)\n"
        "n += 1\n"
        "keep(n)\n"
        "if n > 2 then n = 0 keep(n) end\n"
        "keep(n)\n"
        "end\n"
        "run(5)\n"
        "run(1)\n"
        "for _, g in later do\n"
        "print(g(1))\n"
        "end\n",
        "local t, log, fuel = { 5, 8, 2 }, {}, 25\n"
        "local function h1(a, b)\n"
        "if 0 >= a then\n"
        "local function g2(p2)\n"
        "return a + p2\n"
        "end\n"
        "elseif (if #log ~= 7 then 5 else b) < 10 then\n"
        "end\n"
        "return (a - b)\n"
        "end\n"
        "local function run(n)\n"
        "while true do\n"
        "fuel -= 1\n"
        "if fuel < 0 then\n"
        "return n\n"
        "end\n"
        "n = (if n ~= n then t[1 + n % 3] else n) % 997\n"
        "log[#log + 1] = h1(n, n) % 997\n"
        "n += n\n"
        "end\n"
        "end\n"
        "for k = 0, 3 do\n"
        "fuel = 25\n"
        "print(run(k))\n"
        "end\n"
        "print(#log)\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{1, 1}, std::pair{2, 0}, std::pair{2, 1}, std::pair{2, 2});
    const auto extra = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::RecoverInline, DecompilerFlags::OptimizeIR);
    Decompiler decompiler;
    const auto output = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | extra, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("Local functions of one name in scopes one after the other stay two", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        "local count = 0\n"
        "local function run()\n"
        "while true do\n"
        "local function f(p)\n"
        "count += 1\n"
        "if count % 4 ~= 0 then\n"
        "f(p)\n"
        "end\n"
        "end\n"
        "f(nil)\n"
        "if count > 9 then\n"
        "error(\"done\", 0)\n"
        "end\n"
        "end\n"
        "local function f()\n"
        "end\n"
        "if {} then\n"
        "f %= 5\n"
        "end\n"
        "return function() f() end\n"
        "end\n"
        "print(pcall(run))\n"
        "print(count)\n",
        "local count = 0\n"
        "local function run(n)\n"
        "while n > 0 do\n"
        "n -= 1\n"
        "local function f(p)\n"
        "count += 1\n"
        "if count % 4 ~= 0 then\n"
        "f(p)\n"
        "end\n"
        "end\n"
        "f(nil)\n"
        "end\n"
        "local function f()\n"
        "return 7\n"
        "end\n"
        "if n == 0 then\n"
        "f = function() return 8 end\n"
        "end\n"
        "return function() return f() end\n"
        "end\n"
        "print(run(3)(), count)\n",
        // one scope, which stays one function
        "local count = 0\n"
        "while true do\n"
        "local function f(p)\n"
        "count += 1\n"
        "if p > 0 then\n"
        "f(p - 1)\n"
        "end\n"
        "end\n"
        "f(2)\n"
        "if count > 5 then break end\n"
        "end\n"
        "print(count)\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{0, 2}, std::pair{1, 0}, std::pair{1, 2}, std::pair{2, 1});
    const auto extra = GENERATE(DecompilerFlags::OmitFissionComments, DecompilerFlags::RecoverInline, DecompilerFlags::OptimizeIR);
    Decompiler decompiler;
    const auto output = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | extra, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("A loop that only breaks leaves the recorded names alone", "[Decompiler][Behaviour][Loops][Naming]") {
    fuzz::EnableLuauFlags();
    const std::string loop = GENERATE(as<std::string>{}, "for _, value in pairs(list) do\nbreak\nend", "for index = 1, stop do\nbreak\nend", "for _, value in pairs(list) do\ncount += value\nend");
    const std::string source = "local function first(list, stop)\nlocal found, count = nil, 0\nfor i = 5, 1, -2 do\nlocal half = i / 2\ncount += half\n"
                               "if half == stop then\nfound = half\nend\nend\n" + loop + "\nreturn found, count\nend\nprint(first({ 1, 2 }, 1.5))\n";
    const int optimization = GENERATE(0, 1);
    const std::string code = Output(source, optimization, 2);
    INFO(code);
    CHECK(code.contains("function first(list, stop"));
    CHECK(code.contains("found = half"));
    CheckSameTrace(source, code, optimization, 2);
}

TEST_CASE("Clean-up keeps what a program does", "[Decompiler][Behaviour][Optimize]") {
    fuzz::EnableLuauFlags();
    const std::string source = GENERATE(
        as<std::string>{},
        // a copy outlives a later local of its source's name
        "local function run(n)\nlocal a = if n == 0 then n + 3 else nil\nlocal b = a\na = nil\nprint(a)\nreturn if b then 1 else 7\nend\n"
        "for k = 0, 2 do print(run(k)) end\n",
        "local function run(n)\nlocal a = n > 1\nlocal b = a\na = false\nprint(a)\nlocal c = if b then 1 else 7\nprint(if b then 2 else 8)\nreturn c\nend\n"
        "for k = 0, 2 do print(run(k)) end\n",
        // both ways of a decided state's last test leave
        "local list = {}\nlocal function run(n, fuel)\nn = 5 % 97\nlocal step = 288\nrepeat\nif step == 21 then\n"
        "if fuel > 0 and (n % 4 == 0 and 11 < #list) then\nfuel -= 1\nelse\nstep += 191\nend\nelseif step == 212 then\nif n < #list then\nstep = 12\n"
        "else\nstep = 12\nend\nelseif step == 116 then\nstep = 21\nelseif step == 288 then\nstep += -172\nend\nuntil step == 12\nreturn 7\nend\nprint(run(1, 5))\n",
        // building the table fails
        "print((pcall(function()\nif #{ x = -(-false) } then print(\"in\") end\nend)))\n",
        "print((pcall(function()\nwhile #{ x = 1 + {} } do\nprint(\"in\")\nbreak\nend\nend)))\n",
        "print((pcall(function()\nrepeat\nuntil #{ [nil] = 0, y = 0 }\nend)))\n", "print((pcall(function()\nrepeat\nuntil #{ [0 / 0] = 0, y = 0 }\nend)))\n",
        // arithmetic nothing reads still fails
        "print((pcall(function()\nlocal flag = 458\nlocal unread = if flag then 790 - \"x\" elseif true then true else nil\nend)))\n",
        "print((pcall(function()\nlocal flag = 458\nlocal unread = if flag then 790 - \"12\" elseif true then true else nil\nend)))\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    Decompiler decompiler;
    const auto output = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments | DecompilerFlags::OptimizeIR, {optimization, debug});
    REQUIRE(output.resultCode == DecompileResult::Success);
    INFO(source << "\n" << output.decompilationOutput);
    CheckSameTrace(source, output.decompilationOutput, optimization, debug);
}

TEST_CASE("Varargs behind an unread nil stay a list", "[Decompiler][Behaviour][VarArgs]") {
    fuzz::EnableLuauFlags();
    const std::string dead = GENERATE(as<std::string>{}, "while nil do\nwhile print.field do end\nend", "while nil do\nrepeat\nuntil print.field\nend", "local a");
    const std::string last = GENERATE(as<std::string>{}, "return ...", "return print(...)", "print(...)");
    const std::string source = "local function run(...)\n" + dead + "\n" + last + "\nend\nprint(run(1, 2))\nprint(run())\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{0, 1}, std::pair{0, 2}, std::pair{1, 1});
    const std::string code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A state stepped in a loop and read past it is one variable", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local function run(n)\nlocal total, spare, log = n % 7, n % 5, {}\nlocal step = 13\nlocal tries = 0\n"
                               "while step ~= 406 do\nif step == 248 then\nstep = step + 158\nelse\nif step ~= 700 then\n"
                               "if step == 696 then\nstep = 248\nelse\nif step ~= 13 then\nif 879 ~= step then\nif step ~= 649 then\n"
                               "total = (total * 6 + spare) % 997\nspare = (spare + 9) % 16\nstep = step + 477\nelse\n"
                               "tries = tries * 3 + 1 - tries * 2\ntries += 1\nstep = step + 51\nend\nelse\nstep = 248\nend\nelse\n"
                               "log[#log + 1] = total + 41\nstep = 172\nend\nend\nelse\nlog[#log + 1] = total + 19\n"
                               "tries = tries * 3 + 1 - tries * 2\ntries += 1\nif tries < 3 then\nstep = step + -687\nelse\n"
                               "step = step + 179\nend\nend\nend\nend\nreturn total, spare, table.concat(log, \" \")\nend\n"
                               "for k = 0, 7 do\nprint(run(k))\nend\n";
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A local no code past its loop reads stays in the loop", "[Decompiler][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string source = "local function run(f)\nwhile true do\nlocal v = f()\nif v then\nprint(v, v)\nbreak\nend\nend\nlocal w = f()\nprint(w, w)\nend\n"
                               "run(function() return 1 end)\n";
    const auto [optimization, debug] = GENERATE(std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1}, std::pair{1, 2});
    const auto code = Output(source, optimization, debug);
    INFO(code);
    CHECK(std::regex_search(code, std::regex(R"((while true do|repeat)\s+(const|local) \w+(: \w+)? = \w+\(\))")));
    CHECK_FALSE(std::regex_search(code, std::regex(R"(local \w+\n)")));
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("The literals of a choice are no sign of junk", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string arms = GENERATE(as<std::string>{}, "1 or 2", "\"p\" or \"q\"", "1 or f(2)");
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{0, 1}, std::pair{0, 2}, std::pair{1, 1});
    const std::string source = "local function run(x, f)\nlocal done = false\nif x.k ~= 9 then\nif x.a and x.b then\nif x.c then\nx.at = f(1) and " + arms +
                               "\nelse\nx.at = x.k == 2 and " + arms +
                               "\nend\nelse\nf(3)\nend\nlocal a, b = x.k, x.s\nif b == \"s\" then\nif f(4) then\nif f(5) then\nif f(x.a and 6 or 7) then\nend\nend\n"
                               "if f(x.c and 8 or (b == \"t\" and 9 or 10)) then\ndone = true\nelse\nif b == \"u\" then f(11) end\nend\nend\nend\n"
                               "if not done then\nlocal u, v = a == 3, b == \"v\"\nif u or v then\nf(12)\nend\nend\nend\nreturn x.at\nend\n"
                               "for bits = 0, 31 do\nprint(run({ a = bits % 2 == 1, b = bits % 4 > 1, c = bits % 8 > 3, k = bits // 8 + 1, s = bits % 3 == 0 and \"v\" or "
                               "\"s\" }, function(v)\nprint(v)\nreturn (v + bits) % 3 ~= 0\nend))\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "(12)") == 1);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A function declared on a global or nested table keeps its declaration", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string source = "M = { sub = { deep = {} } }\nlocal T = { sub = {} }\nfunction M.first(a) return a + 1 end\nfunction M.sub.deep.second(a) return a + 2 end\n"
                               "function T.sub.third(a) return a + 3 end\nM.fourth = function(a) return a + 4 end\n"
                               "local function fifth(a) return a + 5 end\nprint(fifth(1))\nM.fifth = fifth\n"
                               "print(M.first(1), M.sub.deep.second(1), T.sub.third(1), M.fourth(1), M.fifth(1))\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "function M.first(") == 1);
    CHECK(CountOf(code, "function M.sub.deep.second(") == 1);
    CHECK(CountOf(code, ".sub.third(") == 2);
    CHECK(CountOf(code, "M.fifth = ") == 1);
    if (debug > 0)
        CHECK(CountOf(code, "M.fourth = function(") == 1);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("An early return in an arm leaves the join of a closing if where it is", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string test = GENERATE(as<std::string>{}, "x.b", "x.b and x.c", "x.b or x.c", "x.b and x.k == 9 and not x.c");
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{0, 1}, std::pair{1, 1}, std::pair{2, 1});
    const std::string source = "local function run(x)\nif x.a then\nif " + test + " then\nprint(1)\nreturn\nend\nprint(2)\nelse\nprint(3)\nend\nend\n"
                               "for bits = 0, 7 do\nrun({ a = bits % 2 == 1, b = bits // 2 % 2 == 1, c = bits // 4 == 1, k = 9 })\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(Skeleton(code) == Skeleton(source));
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("Locals sharing a register show whether the rest of a loop body was nested", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        "for _, v in x.list do\nlocal n = f(v.k)\nif not n or n == 1 then continue end\nlocal m = v.b\nf(m)\nf(m)\nend\n",
        "for _, v in x.list do\nlocal n = f(v.k)\nif n and n ~= 1 then\nlocal m = v.b\nf(m)\nf(m)\nend\nend\n",
        // held by a loop's flag, taken two tests further in
        "for _, v in x.list do\nlocal hit = false\nfor i = 1, v.k do\nif f(i) then\nhit = true\nbreak\nend\nend\nif not hit then continue end\nf(v.k)\nlocal m = f(3)\nf(m)\nf(m)\nend\n",
        "while x.k > 0 do\nx.k -= 3\nlocal n = f(x.k)\nif not n then continue end\nif not x.a then continue end\nf(n)\nlocal m = f(1)\nf(m)\nf(m)\nend\n",
        "while x.k > 0 do\nx.k -= 3\nlocal n = f(x.k)\nif n then\nif x.a then\nf(n)\nlocal m = f(1)\nf(m)\nf(m)\nend\nend\nend\n"
    );
    const std::string source = "local function run(x, f)\n" + body +
                               "end\nfor bits = 0, 7 do\nlocal function make(b, k, list) return { a = b % 2 == 1 or nil, b = b // 2 % 2 == 1, c = b // 4 == 1, k = k, list = list } end\n"
                               "print(run(make(bits, 9, { make(bits, 1), make(7 - bits, 2), make(bits // 2, 3) }), function(v) print(v) return v ~= 2 and v end))\nend\n";
    const int debug = GENERATE(0, 1);
    const auto code = Output(source, 1, debug);
    INFO(source << "\n" << code);
    CHECK((CountOf(code, "continue") > 0) == (CountOf(source, "continue") > 0));
    CheckSameTrace(source, code, 1, debug);
}

TEST_CASE("A guard with several tests closing a function comes back as a guard", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        "if not x or x == 2 then return end\nf(x, y)\n", "if not x or x == 2 then\nreturn\nend\nf(x)\nf(y)\n",
        "if x ~= y or f(x) ~= 1 or f({ k = y }) then return end\nfor i = 1, 2 do\nf(i)\nend\n",
        "if f(x) then\nf(1)\nelse\nif not y or y == x then return end\nf(y)\nf(x)\nend\n",
        "f(function(z)\nif x == z or y == 2 then return end\nf(z)\nf(x)\nend)\n",
        "if not (x and y and f(1) and f(2)) then return end\nf(3)\n",
        // written around the rest
        "if x and x ~= 2 then\nf(x, y)\nend\n", "if x == y and f(x) == 1 and not f({ k = y }) then\nfor i = 1, 2 do\nf(i)\nend\nend\n",
        "f(function(z)\nif x ~= z and y ~= 2 then\nf(z)\nf(x)\nend\nend)\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2});
    const std::string source = "local function run(x, y, f)\n" + body +
                               "end\nfor bits = 0, 15 do\nlocal x, y = bits % 4, bits // 4\n"
                               "run(x > 0 and x, y > 0 and y, function(v, w)\nprint(type(v), v == x, w == y)\nif type(v) == \"function\" then v(1) v(3) end\n"
                               "return type(v) == \"number\" and v ~= 2 and v\nend)\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK((CountOf(code, "return\n") > 0) == (CountOf(body, "return") > 0));
    CHECK(CountOf(code, "not (") == CountOf(body, "not ("));
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("Checks in a row that each store what they test stay apart", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    // a later local of the block takes the register, and with it the name, of the tested one
    const std::string rest = GENERATE(as<std::string>{},
        "local base = x.d or \"p\"\nprint(base)\nlocal u = base == \"p\" and list[x.e or 1] or list[2]\nfor k, c in pairs(u or {}) do print(k, c) end\n",
        "local base = x.d or \"p\"\nlocal u = base == \"p\" and x or list\nprint(u.a)\nfor k, c in ipairs(list or {}) do print(c) end\n",
        "local z = x.a\nprint(z, z)\nlocal y = x.b\nprint(z, y)\nlocal w = x.c\nprint(w, y)\n", "print(why)\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const std::string source = "local list = {}\nlocal function first(i, s) return s.a, \"a\" end\n"
                               "local function second(i, t) print(\"b\", t) return i.b, \"b\" end\nlocal function third(i) print(\"c\") return i.c, \"c\" end\n"
                               "local function run(id, x)\nlocal ok, why = first(id, x)\nif ok then ok, why = second(x, list[id]) end\n"
                               "if ok then ok, why = third(x) end\nif not ok then return false, why end\n" +
                               rest + "return true\nend\nfor i = 0, 7 do\nprint(run(i, { a = i % 2 == 1, b = i // 2 % 2 == 1, c = i // 4 == 1 }))\nend\n";
    CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("A function whose own name looks like a generated one is not hidden by a local", "[Decompiler][Behaviour][Naming]") {
    fuzz::EnableLuauFlags();
    const std::string name = "v" + std::to_string(GENERATE(range(0, 10)));
    const int debug = GENERATE(1, 2);
    const std::string source = "local function run(x, f)\nlocal a, b = f, x\nlocal function " + name + "(p) return p end\nfor _, w in { x, b } do\nlocal n = f(w)\nprint(type(" + name +
                               "), n, " + name + "(w))\nend\nreturn a == f and " + name + "\nend\nprint(type(run(1, function(v) return v + 1 end)))\n";
    CheckSameTrace(source, Output(source, 1, debug), 1, debug);
}

TEST_CASE("Results stored into a captured local the call reads keep what it read", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        "local v = f and x.a or f\nif not (v and not y) then\nv, y = f(3, v)\nlocal function g(p) v, p = p, v end\ng(1)\nend\n",
        "local v = x.a or f\nif y then\nv, x.b = f(3, v)\nf(function() v = 2 end)\nend\n",
        "for i = 1, 2 do\nlocal v = x.a or i\nif y then\nv, y = f(i, v)\nf(function() return v end)\nend\nend\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string source = "local function run(x, y, f)\n" + body +
                               "return y\nend\nfor n = 0, 3 do\nlocal x = { a = n > 1 and n or nil }\n"
                               "print(run(x, n % 2 == 1, function(k, v) print(type(k), type(v) == \"function\" or v) return n, k end))\nprint(x.b)\nend\n";
    CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("A loop variable stored to in an inner loop keeps the store behind it", "[Decompiler][Behaviour][Loops]") {
    fuzz::EnableLuauFlags();
    const std::string inner = GENERATE(as<std::string>{}, "repeat\nv = x.a\nuntil x\n", "local n = 0\nrepeat\nn += 1\nv = f(n)\nuntil n > 2\n",
                                       "while true do\nv, k = x.a, v\nif f(k) then break end\nend\n", "while true do\nk = f(v)\nif k ~= v then break end\nv = 9\nend\n",
                                       // locals of the inner loop, whatever register they get
                                       "repeat\nlocal z = f(v)\nprint(z)\nuntil z ~= 1\n", "for _, w in { v, k } do\nlocal z = f(w)\nprint(z)\nend\n");
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string source = "local function run(t, x, f)\nfor k, v in t do\n" + inner +
                               "print(k, v)\nend\nend\nlocal calls = 0\nrun({ 1, 2, 5 }, { a = 7 }, function(v) calls += 1 return v ~= 2 and calls end)\n";
    CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("A local captured in two arms is one local", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        "local c = f(2)\nif c == 1 then\nc = f(3, c)\nf(function() return c end)\nreturn 1\nelseif x.c then\nc = f(9)\nf(function() return c end)\nend\nreturn c\n",
        "local b, c = f(1), f(2)\nif c == 1 then\nc, b = f(3, c)\nlocal function g() return c end\nreturn f(g)\nelseif x.c then\nb, c = c, b\nf(function() c = 4 return c end)\nend\n"
        "if not (b and c) then return f(5) end\nreturn b, c\n",
        "local c = f(2)\nif x.c then\nc = f(9)\nf(function() return c end)\nend\nif x.a then\nc = f(c)\nf(function() c = 3 return c end)\nend\nreturn c\n",
        "for i = 1, 3 do\nlocal c = f(i)\nif x.a then\nc = f(9)\nf(function() c = i return c end)\nelseif x.c then\nc = f(8, c)\nf(function() return c end)\nend\nprint(c)\nend\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string source = "local function run(x, f)\n" + body +
                               "end\nfor bits = 0, 7 do\nlocal kept = {}\nlocal function call(v, w)\n"
                               "if type(v) == \"function\" then table.insert(kept, v) return v(), 6 end\nprint(v, w)\nreturn (v * 3 + bits) % 4, v\nend\n"
                               "print(run({ a = bits % 2 == 1, c = bits > 3 }, call))\nfor _, v in kept do print(v()) end\nend\n";
    CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("A captured local is one local in the arms that leave its loop, and per pass where it is made in one", "[Decompiler][Behaviour][Closures]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        // written, then left by a return or a break
        "local c, d = x.a, x.c\nif c then\nlocal n = 0\nrepeat\nif d ~= 4 then\nv5, d = f(4, v5)\nelseif f(5, n) then\nc, v3 = f(6, c)\nreturn 1\nend\nf(function() return c end)\nuntil n > 2\nend\n",
        "local c = x.a\nfor n = 1, 4 do\nif f(n) == 2 then\nc = f(6, c)\nbreak\nend\nf(function() c = n return c end)\nend\nreturn c\n",
        // the register behind the closure's arm holds something else
        "if x then\nfor i, v in { x, x } do\nif not x.a then\nlocal b, c = f(4, i)\nif x.c then\nf(function() c, b = b, c return b end)\nend\nelseif v then\nfor _ = 1, 1 do\nreturn f(16)\nend\nend\nreturn\nend\nend\n",
        // a temporary held the register earlier in the pass, and a global has its generated name
        "local n = 0\nrepeat\nn += 1\nlocal c = v3\nfor _ = 1, 2 do\nc, v4 = f(3, c)\nf(function() v3, c = c, v3 return c end)\nend\nuntil n > 2 or x.a\n",
        "local k, n = 1, 0\nwhile n < 3 do\nn += 1\nlocal c = v4\nfor _, w in { v3, k } do\nc = f(w, c)\nf(function() v4, c = c, v4 return c end)\nend\nend\nreturn n\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const std::string source = "local function run(x, f)\n" + body +
                               "end\nfor bits = 0, 3 do\nv3, v4 = 1, 2\nlocal kept = {}\nlocal function call(v, w)\n"
                               "if type(v) == \"function\" then table.insert(kept, v) return v(), 6 end\nprint(v, w)\nreturn ((v or 0) * 3 + (w or 1) + bits) % 7, v\nend\n"
                               "print(run({ a = bits % 2 == 1 and 2, c = bits > 1 }, call))\nfor _, v in kept do print(v()) end\nprint(v3, v4)\nend\n";
    CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("A choice settled by an earlier test still gives one value", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string use = GENERATE(as<std::string>{}, "return if v then 1 else f(v)\n", "return f(1, if v then 1 else f(v))\n", "return { if v then 1 else f(v) }\n",
                                     "local a, b = if v then 1 else f(v)\nreturn a, b\n");
    const auto [optimization, debug] = GENERATE(std::pair{0, 0}, std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1});
    const std::string source = "local function run(x, f)\nlocal v = f(x)\nif f(7) and not v then\n" + use +
                               "end\nend\nlocal function count(...) local t = ... print(select(\"#\", ...), type(t) == \"table\" and #t) end\n"
                               "for x = 1, 2 do\ncount(run(x, function(...) print(...) if ... == 1 then return end return ..., 5 end))\nend\n";
    CheckSameTrace(source, Output(source, optimization, debug), optimization, debug);
}

TEST_CASE("Code behind a switch in a table of settings is kept", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string body = GENERATE(as<std::string>{},
        "if settings.on then\nprint(\"on\", x)\nend\n", "if not settings.on then return end\nprint(\"on\", x)\n",
        "local buffered = if settings.on then { x } else nil\nif buffered then\nprint(\"on\", #buffered)\nend\n",
        "if #settings.list == 0 or settings.level > 2 then\nprint(\"on\", x)\nend\n"
    );
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{2, 1});
    const std::string source = "local settings = { on = false, level = 1, list = { 1, 2 } }\nlocal function run(x)\nfor _, v in settings.list do print(v) end\n" + body +
                               "end\nrun(1)\nrun(2)\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, "\"on\"") > 0);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("A chain of comparisons used as a value is one expression", "[Decompiler][Behaviour][Conditions]") {
    fuzz::EnableLuauFlags();
    const std::string value = GENERATE(as<std::string>{},
        "(m == \"a\" or m == \"b\" or m == \"c\") and g(2) < 2", "(m == \"a\" or m == \"b\" or m == \"c\") and g(2)",
        "m == \"a\" and g(1) == 2 or m == \"b\" and g(2) == 1 or m == \"c\"", "g(1) and g(2) and g(3) ~= 1 or false",
        "(g(1) or g(2)) and g(3) == 2 or false", "m ~= \"a\" and (g(1) ~= 2 or m == \"b\") and g(3) == 1",
        "m == \"a\" or g(1) and g(2) ~= 1 or g(3) and g(4) == 2", "g(1) and (m == \"a\" or m == \"b\") or g(2) == 1 and m ~= \"c\" or g(3) == 2"
    );
    const std::string use = GENERATE(as<std::string>{}, "return {}\n", "local r = {}\ng(r)\nreturn r\n", "local t = {{ 1, k = {} }}\nreturn t.k\n");
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2}, std::pair{2, 1});
    const std::string source = "local function run(m, g)\n" + std::vformat(use, std::make_format_args(value)) +
                               "end\nfor bits = 0, 80 do\nfor _, m in { \"a\", \"b\", \"c\", \"d\" } do\n"
                               "print(run(m, function(i) print(i) local v = type(i) == \"number\" and bits // 3 ^ (i - 1) % 3 return v ~= 0 and v end))\nend\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    // inlined, the values are taken apart by what is known of `m`
    CHECK((optimization == 2 || CountOf(code, "if ") + CountOf(code, "not ") == 0));
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("Fields beside a list belong to its constructor as far as the table was sized for them", "[Decompiler][Behaviour][Tables]") {
    fuzz::EnableLuauFlags();
    const auto [body, stores] = GENERATE(table<std::string, size_t>({
        {"return { 1, k = f(3) and f(4) == 2, l = x == 2 or f(1) }\n", 0},
        {"local t = { \"a\", \"b\", on = x == 3 and f(4) == 1 }\nf(t)\nreturn t\n", 0},
        {"return { { x, f = function() return x end }, { 2, keys = { { 3, n = f(x) or 1 }, { 4, n = 2 } }, o = f(x) } }\n", 0},
        // sized for a list alone, and for one field of the two
        {"local t = { 1 }\nt.k = f(3) and f(4) == 2\nf(t)\nreturn t\n", 1},
        {"local t = { 1, k = f(3) and f(4) == 2 }\nt.l = x == 2 or f(1)\nf(t)\nreturn t\n", 1},
    }));
    const auto [optimization, debug] = GENERATE(std::pair{0, 1}, std::pair{1, 0}, std::pair{1, 1}, std::pair{1, 2});
    const std::string source = "local function run(x, f)\n" + body +
                               "end\nlocal function show(v)\nif type(v) ~= \"table\" then return type(v) == \"function\" and show(v()) or tostring(v) end\nlocal parts = {}\n"
                               "for k, each in v do table.insert(parts, tostring(k) .. show(each)) end\ntable.sort(parts)\nreturn table.concat(parts, \" \")\nend\n"
                               "for x = 1, 4 do\nprint(show(run(x, function(v) print(show(v)) return v ~= x and 2 end)))\nend\n";
    const auto code = Output(source, optimization, debug);
    INFO(source << "\n" << code);
    CHECK(CountOf(code, ".k = ") + CountOf(code, ".l = ") + CountOf(code, ".on = ") + CountOf(code, ".f = ") + CountOf(code, ".keys = ") == stores);
    CheckSameTrace(source, code, optimization, debug);
}

TEST_CASE("Without lines, two functions written alike are not one calling the other", "[Decompiler][Behaviour][Inline]") {
    fuzz::EnableLuauFlags();
    const std::string twins = "local function a(x, f)\nif x then\nf(1)\nend\nf(2)\nend\nlocal function b(x, f)\nif x then\nf(1)\nend\nf(2)\nend\n";
    const int optimization = GENERATE(1, 2);
    const auto code = Output(twins + "return { a, b }\n", optimization, 0);
    INFO(code);
    CHECK(CountOf(code, "(1)") == 2);
    CHECK(CountOf(code, "(2)") == 2);
}

TEST_CASE("Without lines, a call given constants or giving one back is rebuilt", "[Decompiler][Behaviour][Inline]") {
    fuzz::EnableLuauFlags();
    const auto [source, calls, body] = GENERATE(
        // a constant argument that ends up in a builtin's own operand
        std::tuple{"local t = {}\nlocal function f(k)\ntable.insert(t, k)\nreturn #t\nend\nprint(f(\"b\"))\nreturn f\n", 1uz, "table.insert("},
        std::tuple{"local t = {}\nlocal function f(k)\nprint(math.max(#t, k))\nprint(#t)\nend\nf(3)\nf(4)\nreturn f\n", 2uz, "math.max("},
        std::tuple{"local t = {}\nlocal function f(k)\ntable.insert(t, k)\nnote(t)\nreturn false\nend\n"
                   "return function(a)\nlocal b = if a then g(a) else f(\"b\")\nlocal c = if t.a then g(b) else f(\"c\")\nreturn b, c\nend, f\n", 2uz, "table.insert("},
        // a helper that is set again is no constant: what stands in its place is the caller's own
        std::tuple{"local t = {}\nlocal f = function(k)\nnote(t, k)\nprint(k, #t)\nend\nif mode then\nf = other\nend\nnote(t, 1)\nprint(1, #t)\nreturn f\n", 0uz,
                   "note("}
    );
    const auto code = Output(source, 2, 0);
    INFO(code);
    CHECK(CountOf(code, body) == (calls ? 1 : 2));
    CHECK(CountOf(code, "anon_") == (calls ? calls + 2 : 0));
}

TEST_CASE("A parameter kept in one field is named after it", "[Decompiler][Naming]") {
    fuzz::EnableLuauFlags();
    const auto [source, head] = GENERATE(
        std::pair{"local M = {}\nfunction M.new(store, now)\nlocal o = make()\no.store = store\no.clock = now or 5\nreturn o\nend\nreturn M\n", "module.new(store, clock)"},
        std::pair{"return function(id, size)\nreturn { id = id, Size = size, 5 }\nend\n", "function(id, size)"},
        // what a call makes is named by what follows the verb, `newest` is no verb
        std::pair{"return function(f)\nlocal a, b, c = make_door(1), newCart(2), newest(3)\nlocal d = a.x + b.x + c.x\nf(a, b, c, d)\nf(c, b, a, d)\nend\n", "const door, cart, v1 ="},
        std::pair{"return function(a, b)\nb.ROOT_DIR = a\nb.HTTPPort = b\nend\n", "function(rootDir, httpPort)"},
        // two fields, a metamethod's or an indexed store tell nothing
        std::pair{"return function(a, b, c)\nx.first = a\nx.second = a\nx.__index = b\nx[b] = c\nend\n", "function(arg0, arg1, arg2)"},
        // a name the function already uses is not taken over
        std::pair{"return function(a)\nx.print = a\nprint(a)\nend\n", "function(arg0)"}
    );
    Decompiler decompiler;
    const auto code = decompiler.DecompileTestCode(source, DecompilerFlags::AutoNameVariables, {1, 1}).decompilationOutput;
    INFO(code);
    CHECK(code.find(head) != std::string::npos);
}

TEST_CASE("A captured local without a name reads like the other locals", "[Decompiler][Behaviour]") {
    fuzz::EnableLuauFlags();
    const auto code = Output("local a = f(g(1), 2)\nf(function() return a end, a)\nreturn function(x)\nlocal b = f(x, 1)\nf(function() return b end)\nreturn b\nend\n", 1, 0);
    INFO(code);
    CHECK(code.find("captured") == std::string::npos);
    CHECK(CountOf(code, "return v") == 3);
}

TEST_CASE("Without lines, many helpers of one shape are told apart quickly", "[Decompiler][Behaviour][Inline][Performance]") {
    fuzz::EnableLuauFlags();
    const auto [ahead, fresh] = GENERATE(std::pair{true, false}, std::pair{false, false}, std::pair{false, true});
    std::string source;
    constexpr int kHelpers = 120, kSteps = 18;
    if (ahead)
        for (int each = 0; each < kHelpers; ++each)
            source += std::format("local h{}\n", each);
    for (int each = 0; each < kHelpers; ++each) {
        source += std::format("{} h{}(x, depth)\nif depth <= 0 then\nreturn x\nend\n", ahead ? "function" : "local function", each);
        std::string last = "x";
        for (int step = 0; step < kSteps; ++step) {
            const std::string next = fresh ? std::format("y{}", step) : "x";
            source += std::format("{}{} = ({} * {} + {}) % 65521\n", fresh ? "local " : "", next, last, (each * 7 + step * 5) % 7 + 3, (each * 31 + step * 17) % 990 + 10);
            last = next;
        }
        if (each > 0)
            source += std::format("return h{}({}, depth - 1)\nend\n", each * 13 % each, last);
        else
            source += std::format("return {}\nend\n", last);
    }
    source += std::format("print(h{}(7, 3))\n", kHelpers - 1);
    Decompiler decompiler{};
    decompiler.SetDecompileBudget(std::chrono::seconds(12));
    const auto result = decompiler.DecompileTestCode(
        source, DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops, Luau::CompileOptions{1, 0}
    );
    REQUIRE(result.resultCode == DecompileResult::Success);
}

// What the program prints, and what the decompiled one does at each level that can compile the program.
static void RunsAlike(const std::string &source) {
    fuzz::EnableLuauFlags();
    const auto prelude = Luau::compile("");
    const int optimization = GENERATE(0, 1, 2);
    const int debug = GENERATE(0, 2);
    Luau::CompileOptions options;
    options.optimizationLevel = optimization;
    options.debugLevel = debug;
    const auto original = Luau::compile(source, options);
    if (original.front() == 0)
        return;
    Decompiler decompiler;
    const auto result = decompiler.DecompileTestCode(source, DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments, {optimization, debug});
    REQUIRE(result.resultCode == DecompileResult::Success);
    options.optimizationLevel = 1;
    const auto compiled = Luau::compile(result.decompilationOutput, options);
    INFO(optimization << debug << (compiled.front() ? std::string{} : compiled));
    REQUIRE(compiled.front() != 0);
    CHECK(fuzz::RunLuauTrace(compiled, prelude).trace == fuzz::RunLuauTrace(original, prelude).trace);
}

TEST_CASE("A long sum passed to a call fits the registers beside many locals", "[Decompiler][Behaviour]") {
    std::string source = "local function same(value) return value end\nlocal function run(input)\n", steps, fields;
    for (int at = 0; at < 130; ++at) {
        source += std::format("    local k{0} = input + {0}\n", at);
        steps += std::format("    total = total + k{}\n", at);
    }
    source += "    local total = 0\n" + steps + "    print(same(total))\n    if total > 5 then print(\"above\", total) end\nend\nfor turn = 1, 2 do run(turn) end\n";
    RunsAlike(source);
}

TEST_CASE("Tests nested past the locals Luau allows take over the variables of those done with", "[Decompiler][Behaviour]") {
    std::string any, all;
    for (int at = 1; at <= 210; ++at) {
        any += std::format("{}(probe(list[{}]) == 1)", at > 1 ? " or " : "", at);
        all += std::format("{}(probe(list[{}]) ~= 1)", at > 1 ? " and " : "", at);
    }
    RunsAlike(std::format(R"LUA(
local seen = 0
local function probe(value)
    seen = seen + 1
    return value
end
local function look(list)
    if {} then print("some") end
    if {} then print("none") end
    print(seen)
end
for turn = 0, 3 do
    local list = {{}}
    for at = 1, 210 do list[at] = at == turn * 70 and 1 or 0 end
    look(list)
end
)LUA", any, all));
}

TEST_CASE("A variable another takes over is not read again", "[Decompiler][Scopes]") {
    using Expr = std::shared_ptr<Expression>;
    const auto name = [](const std::string &text) -> Expr { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text)); };
    const auto print = [&](const std::string &local) {
        return Fission::MakeShared<ExpressionStatementNode>(
            Fission::MakeShared<CallExpressionNode>(name("print"), std::vector<Expr>{name(local)}, std::vector<Expr>{}, false, false)
        );
    };
    // every third local is read again inside all the others, the last one is only declared
    std::vector<std::shared_ptr<Statement>> statements;
    auto *body = &statements;
    std::string expected;
    constexpr int kDepth = 260;
    for (int at = 0; at < kDepth; ++at) {
        const auto local = std::format("v{}", at);
        body->push_back(Fission::MakeShared<VariableDeclarationNode>(name(local), Fission::MakeShared<NumberLiteralNode>(at)));
        static_cast<VariableDeclarationNode *>(body->back().get())->bConst = true;
        body->push_back(print(local));
        expected += std::format("{}\n", at);
        auto inner = Fission::MakeShared<IfStatementNode>();
        inner->condition = name(local);
        inner->thenBranch = Fission::MakeShared<BlockStatementNode>();
        body->push_back(inner);
        body = &inner->thenBranch->body;
    }
    body->push_back(Fission::MakeShared<VariableDeclarationNode>(name("last"), nullptr));
    body->push_back(print("last"));
    expected += "nil\n";
    for (int at = 0; at < kDepth; at += 3) {
        body->push_back(print(std::format("v{}", at)));
        expected += std::format("{}\n", at);
    }
    const Fission::ScopeMap names{statements};
    LocalLimiter{names}.Run(statements);
    RootNode root{statements};
    const auto output = SourceGenerator{}.GenerateSource(&root);
    INFO(output);
    const auto compiled = Luau::compile(output);
    INFO((compiled.front() ? std::string{} : compiled));
    REQUIRE(compiled.front() != 0);
    CHECK(fuzz::RunLuauTrace(compiled, Luau::compile("")).trace == expected);
}
