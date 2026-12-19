#pragma once

#include <chrono>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <span>
#include <utility>
#include <variant>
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

template <class T> class Result {
  public:
    Result(T value) : m_storage(std::move(value)) {}
    Result(Error error) : m_storage(std::move(error)) {}

    bool has_value() const noexcept { return std::holds_alternative<T>(m_storage); }
    explicit operator bool() const noexcept { return has_value(); }

    T &operator*() & { return std::get<T>(m_storage); }
    const T &operator*() const & { return std::get<T>(m_storage); }
    T &&operator*() && { return std::get<T>(std::move(m_storage)); }
    const T &&operator*() const && { return std::get<T>(std::move(m_storage)); }
    T *operator->() { return &std::get<T>(m_storage); }
    const T *operator->() const { return &std::get<T>(m_storage); }

    T &value() & {
        if (!has_value())
            throw std::runtime_error(std::get<Error>(m_storage).message);
        return std::get<T>(m_storage);
    }
    const T &value() const & {
        if (!has_value())
            throw std::runtime_error(std::get<Error>(m_storage).message);
        return std::get<T>(m_storage);
    }

    Error &error() & { return std::get<Error>(m_storage); }
    const Error &error() const & { return std::get<Error>(m_storage); }
    Error &&error() && { return std::get<Error>(std::move(m_storage)); }

  private:
    std::variant<T, Error> m_storage;
};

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
