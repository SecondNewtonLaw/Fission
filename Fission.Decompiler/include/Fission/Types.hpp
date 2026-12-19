#pragma once

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <string>
#include <string_view>
#include <span>
#include <utility>
#include <vector>

namespace Fission {

enum class BytecodeFormat {
    Vanilla,
    Roblox,
};

enum class ErrorCode {
    InvalidArgument,
    InvalidBytecode,
    InvalidSource,
    CompileFailed,
    DecompileFailed,
    BudgetExceeded,
    Internal,
};

struct Diagnostic {
    enum class Severity { Info, Warning, Error };

    Severity severity = Severity::Info;
    std::string message;
    std::size_t line = 0;
    std::size_t column = 0;
};

struct Error {
    ErrorCode code = ErrorCode::Internal;
    std::string message;
    std::vector<Diagnostic> diagnostics;
};

template <class T> using Result = std::expected<T, Error>;

inline Error MakeError(ErrorCode code, std::string message, std::vector<Diagnostic> diagnostics = {}) {
    return Error{code, std::move(message), std::move(diagnostics)};
}

inline Error Unexpected(ErrorCode code, std::string message, std::vector<Diagnostic> diagnostics = {}) {
    return MakeError(code, std::move(message), std::move(diagnostics));
}

inline Diagnostic MakeDiagnostic(Diagnostic::Severity severity, std::string message, std::size_t line = 0, std::size_t column = 0) {
    return Diagnostic{severity, std::move(message), line, column};
}

struct CompileOptions {
    int optimizationLevel = 1;
    int debugLevel = 2;
};

struct Compilation {
    std::vector<std::byte> bytecode;
    std::vector<Diagnostic> diagnostics;
};

Result<Compilation> CompileSource(std::string_view source, const CompileOptions& options = {});

}
