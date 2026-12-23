//
// Created by Dottik on 22/12/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Decompiler.hpp"
#include "Deserializer.hpp"
#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/generators/catch_generators_range.hpp>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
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
    constexpr std::array<std::pair<int, int>, 5> kLevels{{{0, 0}, {1, 0}, {1, 1}, {2, 0}, {2, 1}}};
    // one decompiler for all of them: a program must not see what an earlier one left
    Decompiler decompiler;
    for (const auto &[name, source] : programs)
        for (const auto &[optimization, debug] : kLevels) {
            INFO(file.filename().string() << ": " << name << " at O" << optimization << " g" << debug << "\n" << source);
            const Luau::CompileOptions options{optimization, debug};
            const auto result = decompiler.DecompileTestCode(
                source, DecompilerFlags::AutoNameVariables | DecompilerFlags::RecoverInline | DecompilerFlags::RerollLoops, options
            );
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
