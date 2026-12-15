#pragma once

#include <cpptrace/cpptrace.hpp>

#include <cstdio>
#include <cstdlib>
#include <exception>
#include <string>

#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <Windows.h>
#include <crtdbg.h>
#endif

namespace Fission {
    // Prints a symbolized backtrace for fatal paths that cannot be caught as C++ exceptions:
    // std::terminate, CRT/STL assertion reports, and hard faults such as __fastfail.
    inline void PrintCrashTrace(const char *reason) {
        static thread_local bool busy = false;
        if (busy)
            return;
        busy = true;
        std::fprintf(stderr, "\n*** %s ***\n", reason);
        try {
            const auto trace = cpptrace::generate_trace(0, 48);
            const std::string text = trace.to_string(false);
            std::fprintf(stderr, "%s\n", text.c_str());
        } catch (...) {
            std::fprintf(stderr, "(backtrace unavailable)\n");
        }
        std::fflush(stderr);
        busy = false;
    }

#ifdef _WIN32
    inline int __cdecl CrtAssertReportHook(int reportType, char *message, int *returnValue) {
        if (reportType == _CRT_ASSERT || reportType == _CRT_ERROR) {
            std::fprintf(stderr, "\n*** CRT report: %s ***\n", message ? message : "");
            PrintCrashTrace("CRT assertion backtrace");
        }
        if (returnValue)
            *returnValue = 0;
        return FALSE;
    }

    inline LONG WINAPI CrashUnhandledExceptionFilter(EXCEPTION_POINTERS *) {
        PrintCrashTrace("unhandled exception backtrace");
        return EXCEPTION_CONTINUE_SEARCH;
    }
#endif

    inline void InstallCrashTraceHandler() {
        std::set_terminate([] {
            PrintCrashTrace("std::terminate backtrace");
            std::abort();
        });
#ifdef _WIN32
        _CrtSetReportHook2(_CRT_RPTHOOK_INSTALL, CrtAssertReportHook);
        SetUnhandledExceptionFilter(CrashUnhandledExceptionFilter);
#endif
    }
} // namespace Fission
