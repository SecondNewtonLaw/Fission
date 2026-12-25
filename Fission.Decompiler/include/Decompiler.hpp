#pragma once
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Deserializer.hpp"
#include "FissionDebugNotes.hpp"
#include <chrono>
#include <optional>
#include <set>
#include <string>
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
#if defined(_MSC_VER)
#pragma warning(push)
#pragma warning(disable : 4100)
#endif
#include "Luau/Compiler.h"
#if defined(_MSC_VER)
#pragma warning(pop)
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#include "ASTLifter.hpp"
#include "SSABuilder.hpp"
#include "SourceGenerator/Generator.hpp"

namespace Fission {
struct RewriterOptions;
}

enum class DecompileResult : uint8_t {
    Success,
    FailedToReadFile,
    // Malformed/hostile input is rejected at the boundary: the bytecode is invalid, not the
    // decompiler. Hosts map this to a client error (HTTP 422) rather than an internal failure.
    FailedToDeserialize,
    FailedToDecompile, // internal failure caught by the safety boundary
};

enum class DecompilerFlags : uint32_t {
    PrintIR = 1 << 0,
    WriteIRToFile = 1 << 1,
    GenerateIRGraph = 1 << 2,
    GenerateSSAIRGraph = 1 << 3,
    PrintTimingBreakdown = 1 << 4,
    InferTypes = 1 << 5,
    OptimizeIR = 1 << 6,
    InferRobloxTypes = 1 << 7,
    AutoNameVariables = 1 << 8,
    // Omit informational comments while preserving warnings and the banner.
    OmitFissionComments = 1 << 9,
    // Capture CFG as in-memory Graphviz DOT.
    CaptureCFGGraph = 1 << 10,
    // Capture lifted AST as JSON.
    CaptureAST = 1 << 11,
    // Emit bounded reasoning notes for pipeline, CFA, SSA, and AST decisions.
    FissionDebugNotes = 1 << 12,
    // Replace function bodies the compiler inlined (O2, needs line info) with a call when the arguments can be recovered.
    RecoverInline = 1 << 13,
    OmitIR = 1 << 14,
    // The host environment is plain Luau, not Roblox: do not derive Roblox API names
    // (GetService/FindFirstChild/attributes/properties/require paths).
    VanillaEnvironment = 1 << 15,
    // Fold the copies O2 left of a constant `for` it unrolled back into the loop.
    RerollLoops = 1 << 16
};

constexpr DecompilerFlags operator|(DecompilerFlags lhs, DecompilerFlags rhs) {
    return static_cast<DecompilerFlags>(static_cast<uint32_t>(lhs) | static_cast<uint32_t>(rhs));
}

constexpr DecompilerFlags operator&(DecompilerFlags lhs, DecompilerFlags rhs) {
    return static_cast<DecompilerFlags>(static_cast<uint32_t>(lhs) & static_cast<uint32_t>(rhs));
}

constexpr DecompilerFlags operator~(DecompilerFlags flag) { return static_cast<DecompilerFlags>(~static_cast<uint32_t>(flag)); }

inline DecompilerFlags &operator|=(DecompilerFlags &lhs, DecompilerFlags rhs) {
    lhs = lhs | rhs;
    return lhs;
}

inline DecompilerFlags &operator&=(DecompilerFlags &lhs, DecompilerFlags rhs) {
    lhs = lhs & rhs;
    return lhs;
}

struct DecompilerSettings {
    DecompilerFlags flags = static_cast<DecompilerFlags>(0);
    // Rewriter names as passed to timeRewriter in Decompiler.cpp; required ones (IsRequiredRewriter) still run.
    std::set<std::string, std::less<>> disabledRewriters{};
    // Unset keeps the derivation from a flattened CFG or OptimizeIR.
    std::optional<bool> deepDeadArms{};
    int inlineRecoveryRounds = 10;
    int constantPropagationRounds = 16;

    DecompilerSettings() = default;
    DecompilerSettings(DecompilerFlags f) : flags(f) {}

    // Output is wrong or unparsable without these; the order constraints are noted at their call sites.
    static bool IsRequiredRewriter(std::string_view name) {
        constexpr std::string_view required[] = {
            "Guarded Arm Opener", "Declaration Hoister 1", "Declaration Hoister 2", "Declaration Hoister 3", "Shadow Renamer", "Shadow Renamer (late)",
            "Local Declaration Splitter (late)", "Deep Chain Splitter", "Long If-Chain Splitter",
        };
        for (const auto r : required)
            if (r == name)
                return true;
        return false;
    }
    bool RewriterDisabled(std::string_view name) const { return !IsRequiredRewriter(name) && disabledRewriters.find(name) != disabledRewriters.end(); }
};

struct DecompilationResult {
    std::string decompilationOutput;
    std::string irOutput;
    std::string timingStatistics;
    DecompileResult resultCode;
    // Capture fields remain empty unless requested and trail existing aggregate fields for compatibility.
    std::string cfgGraph{};
    std::string astJson{};
    // With Success: what is known to be wrong with the output.
    std::string errorMessage{};
    std::string debugNotes{};
};
class Decompiler {
    Deserializer deserializer{};
    ControlFlowAnalyzer controlFlowAnalyzer{};
    SSABuilder ssaBuilder{};
    ASTLifter astLifter{};
    SourceGenerator sourceGenerator{};
    GraphVisualizer visualizer{};
    FissionDebugNotes m_debugNotes{};

    // Wall-clock limit for hostile or runaway CFG and lifting work.
    std::chrono::steady_clock::duration m_decompileBudget = std::chrono::seconds(120);

    // One run of the pipeline.
    struct Attempt {
        DecompilerSettings settings{};
        // leave the graph as it was compiled and undo no optimization
        bool plain = false;
        // take the tests constants decide out of the graph, the code behind them with them
        bool settleTests = false;
        // leave loops that dispatch on a state as they are
        bool keepDispatchers = false;
        // give each place that creates a function its own copy, and put no call back into one places still share
        bool recoverApart = false;
        // set by the run: its source does not say what its tree does
        bool faulty = false;
    };

    DecompilationResult
    CommonDecompilerEntry(const std::string &bytecode, Fission::InstructionDecoder *decoder, const DecompilerSettings &settings, uint32_t targetBytecodeId = UINT32_MAX,
                          const Fission::RewriterOptions *rewriterOptions = nullptr);
    // CommonDecompilerEntry converts pipeline exceptions into FailedToDecompile, or runs the pipeline again.
    DecompilationResult
    CommonDecompilerEntryImpl(const std::string &bytecode, Fission::InstructionDecoder *decoder, Attempt &attempt, uint32_t targetBytecodeId,
                              const Fission::RewriterOptions *rewriterOptions);
    // CommonDecompilerEntry runs every rewriter over an AST nested one node per source level. Deeply
    // nested input overflows a default stack in those recursive walks, so the pipeline runs on a
    // dedicated thread with a larger stack.
    DecompilationResult CommonDecompilerEntryOnLargeStack(
        const std::string &bytecode, Fission::InstructionDecoder *decoder, const DecompilerSettings &settings, uint32_t targetBytecodeId = UINT32_MAX,
        const Fission::RewriterOptions *rewriterOptions = nullptr
    );

  public:
    DecompilationResult
    DecompileTestCode(const std::string &testCode, const DecompilerSettings &settings = {}, const Luau::CompileOptions &compileOpts = {1, 2});
    DecompilationResult DecompileTestCodeFromFile(
        const std::string &fileName, const DecompilerSettings &settings = {}, const Luau::CompileOptions &compileOpts = {1, 2}
    );
    DecompilationResult DecompileRobloxBytecode(const std::string &bytecode, const DecompilerSettings &settings = {});
    DecompilationResult DecompileRobloxBytecode(const std::string &bytecode, const DecompilerSettings &settings, const Fission::RewriterOptions &rewriterOptions);
    DecompilationResult DecompileRobloxBytecodeFromFile(const std::string &fileName, const DecompilerSettings &settings = {});
    // Decompile non-Roblox Luau bytecode with the identity decoder.
    DecompilationResult DecompileVanillaBytecode(const std::string &bytecode, const DecompilerSettings &settings = {});
    // Additive overload: apply custom rewriters without changing DecompilerSettings layout.
    DecompilationResult DecompileVanillaBytecode(const std::string &bytecode, const DecompilerSettings &settings, const Fission::RewriterOptions &rewriterOptions);
    // Decompile a single proto as the root function. Used by per-function views.
    DecompilationResult DecompileVanillaFunction(const std::string &bytecode, uint32_t bytecodeId, const DecompilerSettings &settings = {});

    // Callers handling untrusted input can reduce the default 120-second budget.
    void SetDecompileBudget(std::chrono::steady_clock::duration budget) { m_decompileBudget = budget; }
};
