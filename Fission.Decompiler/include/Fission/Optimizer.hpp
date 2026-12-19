#pragma once

#include "Fission/Decompiler.hpp"
#include "Fission/Types.hpp"

#include <chrono>
#include <string>
#include <vector>

namespace Fission {

struct OptimizationOptions {
    bool simplifyCFG = true;
    bool constantPropagation = true;
    bool deadCodeElimination = true;
    bool foldConditions = true;
    bool foldLoops = true;
    bool recoverInlinedCalls = true;
    bool inferTypes = true;
    unsigned maxPasses = 16;
    RewriterOptions rewriters;
};

struct OptimizationStats {
    unsigned passesRun = 0;
    std::size_t instructionsBefore = 0;
    std::size_t instructionsAfter = 0;
    std::chrono::milliseconds elapsed{};
};

struct OptimizationResult {
    std::string ir;
    std::string source;
    std::string timing;
    OptimizationStats stats;
    std::vector<Diagnostic> diagnostics;
};

Result<OptimizationResult> OptimizeIR(
    std::span<const std::byte> bytecode,
    const OptimizationOptions& options = {},
    BytecodeFormat format = BytecodeFormat::Vanilla);

Result<OptimizationResult> OptimizeSource(
    std::string_view source,
    const OptimizationOptions& options = {},
    const CompileOptions& compile = {});

}
