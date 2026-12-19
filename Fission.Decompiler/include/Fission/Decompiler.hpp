#pragma once

#include "Fission/Renamer.hpp"
#include "Fission/Rewriter.hpp"
#include "Fission/Types.hpp"

#include <chrono>
#include <string>
#include <vector>

namespace Fission {

struct DecompileOptions {
    BytecodeFormat format = BytecodeFormat::Vanilla;
    bool inferTypes = false;
    bool inferRobloxTypes = false;
    bool autoNameVariables = false;
    bool recoverInlinedCalls = false;
    bool rerollLoops = false;
    bool optimizeIR = false;
    bool omitComments = false;
    bool captureCFG = false;
    bool captureAST = false;
    bool debugNotes = false;
    std::chrono::milliseconds budget{120000};
    RewriterOptions rewriters;
    RenameOptions rename;
};

struct DecompileStats {
    std::chrono::milliseconds total{};
    std::chrono::milliseconds analysis{};
    std::chrono::milliseconds optimize{};
    std::chrono::milliseconds rewrite{};
    std::chrono::milliseconds generate{};
};

struct DecompiledModule {
    std::string source;
    std::string ir;
    std::string cfgDot;
    std::string astJson;
    std::string debugNotes;
    std::string timing;
    std::vector<Diagnostic> diagnostics;
    DecompileStats stats;
};

Result<DecompiledModule> Decompile(std::span<const std::byte> bytecode, const DecompileOptions& options = {});

Result<DecompiledModule> DecompileSource(
    std::string_view source,
    const DecompileOptions& options = {},
    const CompileOptions& compile = {});

}
