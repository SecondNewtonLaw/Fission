//
// Created by Dottik on 5/10/2026.
//
#pragma once

#include "../../Fission.Fuzzing/include/FuzzOracle.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include <catch2/catch_test_macros.hpp>
#include <initializer_list>
#include <string>

namespace integration_test {
    inline void CheckOutput(
        const std::string &originalBytecode, const std::string &output, const Luau::CompileOptions &options, const std::string &environment = "",
        const std::string &driver = ""
    ) {
        INFO("decompiled:\n" << output);
        const auto reconstructedBytecode = Luau::compile(output, options);
        REQUIRE_FALSE(reconstructedBytecode.empty());
        REQUIRE(reconstructedBytecode.front() != '\0');
        const auto prelude = Luau::compile(environment, options);
        REQUIRE_FALSE(prelude.empty());
        REQUIRE(prelude.front() != '\0');
        const auto driverBytecode = driver.empty() ? std::string{} : Luau::compile(driver, options);
        if (!driver.empty()) {
            REQUIRE_FALSE(driverBytecode.empty());
            REQUIRE(driverBytecode.front() != '\0');
        }
        const auto expected = fuzz::RunLuauTrace(originalBytecode, prelude, std::chrono::milliseconds(1000), driverBytecode);
        REQUIRE(expected.status == fuzz::SemTrace::Status::Ok);
        REQUIRE(expected.comparable);
        REQUIRE_FALSE(expected.trace.empty());
        const auto actual = fuzz::RunLuauTrace(reconstructedBytecode, prelude, std::chrono::milliseconds(1000), driverBytecode);
        INFO("actual error: " << actual.error.value_or("<none>"));
        CHECK(actual.status == expected.status);
        CHECK(actual.comparable);
        CHECK(actual.trace == expected.trace);
    }

    inline void CheckSource(
        const std::string &source, const std::string &output, const Luau::CompileOptions &options, const std::string &driver = "",
        const std::string &environment = "math.randomseed(0)"
    ) {
        const auto originalBytecode = Luau::compile(source, options);
        REQUIRE_FALSE(originalBytecode.empty());
        REQUIRE(originalBytecode.front() != '\0');
        CheckOutput(originalBytecode, output, options, environment, driver);
    }

    inline void Check(std::initializer_list<std::string> sources, const std::string &driver = "", const std::string &environment = "math.randomseed(0)") {
        fuzz::EnableLuauFlags();
        for (int optimization : {0, 1, 2}) {
            for (int debug : {0, 2}) {
                Decompiler decompiler;
                for (const auto &source : sources) {
                    INFO("O" << optimization << " D" << debug << "\n" << source);
                    const Luau::CompileOptions options{optimization, debug};
                    const auto originalBytecode = Luau::compile(source, options);
                    REQUIRE_FALSE(originalBytecode.empty());
                    REQUIRE(originalBytecode.front() != '\0');
                    const auto result = decompiler.DecompileVanillaBytecode(originalBytecode, DecompilerFlags::OptimizeIR | DecompilerFlags::AutoNameVariables);
                    REQUIRE(result.resultCode == DecompileResult::Success);
                    CheckOutput(originalBytecode, result.decompilationOutput, options, environment, driver);
                }
            }
        }
    }
    inline void Check(const std::string &source, const std::string &driver = "", const std::string &environment = "math.randomseed(0)") {
        Check(std::initializer_list<std::string>{source}, driver, environment);
    }

    // Same oracle, but with an explicit production flag set and profile matrix. The public bench and
    // the CLI run vanilla bytecode with no inferred names/IR optimization, so regressions that only
    // appear there must be exercised with the same flags. rosetta's quick/full profiles are O0-O2 at
    // debug 1 (no local names) and debug 2 (local names).
    inline void CheckWithFlags(
        std::initializer_list<std::string> sources, DecompilerFlags flags, std::initializer_list<int> optimizations, std::initializer_list<int> debugs,
        const std::string &driver = "", const std::string &environment = "math.randomseed(0)"
    ) {
        fuzz::EnableLuauFlags();
        for (int optimization : optimizations) {
            for (int debug : debugs) {
                Decompiler decompiler;
                for (const auto &source : sources) {
                    INFO("O" << optimization << " D" << debug << "\n" << source);
                    const Luau::CompileOptions options{optimization, debug};
                    const auto originalBytecode = Luau::compile(source, options);
                    REQUIRE_FALSE(originalBytecode.empty());
                    REQUIRE(originalBytecode.front() != '\0');
                    const auto result = decompiler.DecompileVanillaBytecode(originalBytecode, flags);
                    REQUIRE(result.resultCode == DecompileResult::Success);
                    CheckOutput(originalBytecode, result.decompilationOutput, options, environment, driver);
                }
            }
        }
    }
    inline void CheckWithFlags(
        const std::string &source, DecompilerFlags flags, std::initializer_list<int> optimizations, std::initializer_list<int> debugs,
        const std::string &driver = "", const std::string &environment = "math.randomseed(0)"
    ) {
        CheckWithFlags(std::initializer_list<std::string>{source}, flags, optimizations, debugs, driver, environment);
    }
} // namespace integration_test
