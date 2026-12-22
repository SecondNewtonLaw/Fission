//
// Created by Dottik on 22/12/2026.
//

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators_range.hpp>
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
