//
// Created by Dottik on 2/6/2026.
//

#pragma once
#include <libassert/assert.hpp>

#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <mutex>
#include <optional>
#include <stdexcept>
#include <string>

namespace Fission {
    // thrown by the scoped handler so the decompiler boundary recovers instead of abort()ing.
    struct DecompilerError : std::runtime_error {
        using std::runtime_error::runtime_error;
    };
    struct TimeBudgetError : DecompilerError {
        using DecompilerError::DecompilerError;
    };

    // wall-clock budget for one decompilation. hot loops call CheckDecompileDeadline(); a hostile input
    // (unbounded CFG growth or runaway lifting that balloons RAM) then throws at the boundary instead of
    // hanging or exhausting memory. thread-local since the pipeline runs one decompile at a time.
    class ScopedDecompileBudget {
        static inline thread_local std::optional<std::chrono::steady_clock::time_point> s_deadline;
        std::optional<std::chrono::steady_clock::time_point> m_previous;

      public:
        explicit ScopedDecompileBudget(std::chrono::steady_clock::duration budget) : m_previous(s_deadline) {
            s_deadline = std::chrono::steady_clock::now() + budget;
        }
        ~ScopedDecompileBudget() { s_deadline = m_previous; }

        ScopedDecompileBudget(const ScopedDecompileBudget &) = delete;
        ScopedDecompileBudget &operator=(const ScopedDecompileBudget &) = delete;

        static void Check() {
            // reading the clock costs more than most checked iterations; sample it
            static thread_local uint32_t s_calls = 0;
            if ((++s_calls & 255) != 0)
                return;
            if (s_deadline && std::chrono::steady_clock::now() > *s_deadline) {
                throw TimeBudgetError("decompilation exceeded its time budget");
            }
        }
    };

    inline void CheckDecompileDeadline() { ScopedDecompileBudget::Check(); }

    // RAII: libassert failures on this thread throw for the lifetime of the scope, so bad bytecode
    // unwinds to the top-level catch instead of taking the whole process down. The process-global
    // handler is installed once; outside every scope it defers to the handler it replaced.
    class ScopedThrowingAssertHandler {
        static inline thread_local uint32_t t_depth = 0;
        static inline std::atomic<libassert::handler_ptr> s_previousHandler{nullptr};
        static inline std::once_flag s_installed;

        static void Handler(const libassert::assertion_info &info) {
            if (t_depth > 0)
                ThrowingHandler(info);
            if (const auto previous = s_previousHandler.load())
                previous(info);
        }

        [[noreturn]] static void ThrowingHandler(const libassert::assertion_info &info) {
#ifndef PRODUCTION_BUILD
            libassert::enable_virtual_terminal_processing_if_needed();
            const std::string message = info.to_string(0, libassert::color_scheme::blank);
            std::fprintf(stderr, "\n*** assertion failed (recovered) ***\n%s\n", message.c_str());
            throw DecompilerError(message);
#else
            (void)info; // don't leak internal layout in prod.
            throw DecompilerError("internal decompiler error");
#endif
        }

      public:
        ScopedThrowingAssertHandler() {
            std::call_once(s_installed, [] {
                s_previousHandler.store(libassert::get_failure_handler());
                libassert::set_failure_handler(&Handler);
            });
            ++t_depth;
        }
        ~ScopedThrowingAssertHandler() { --t_depth; }

        ScopedThrowingAssertHandler(const ScopedThrowingAssertHandler &) = delete;
        ScopedThrowingAssertHandler &operator=(const ScopedThrowingAssertHandler &) = delete;
        ScopedThrowingAssertHandler(ScopedThrowingAssertHandler &&) = delete;
        ScopedThrowingAssertHandler &operator=(ScopedThrowingAssertHandler &&) = delete;
    };
} // namespace Fission
