cmake_minimum_required(VERSION 3.31)
project(Fission)

# Product version reported by the server and release binaries. Empty derives from the
# checked-out tag so local builds and release workflows share one source of truth.
set(FISSION_VERSION "" CACHE STRING "Product version reported by Fission (default: git describe)")
# An explicit cache value is an override. An empty value is re-derived at build time so incremental
# builds pick up a new checkout or a dirty working tree.
set(FISSION_VERSION_OVERRIDE "${FISSION_VERSION}")
if (FISSION_VERSION STREQUAL "")
    find_package(Git QUIET)
    if (Git_FOUND)
        # git describe walks up to a parent repository. Only use it when the discovered worktree
        # is this source tree, so an export unpacked inside another checkout keeps the fallback.
        execute_process(
                COMMAND "${GIT_EXECUTABLE}" rev-parse --show-toplevel
                WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}"
                OUTPUT_VARIABLE FISSION_GIT_TOPLEVEL
                OUTPUT_STRIP_TRAILING_WHITESPACE
                RESULT_VARIABLE FISSION_GIT_TOPLEVEL_RESULT
                ERROR_QUIET
        )
        if (FISSION_GIT_TOPLEVEL_RESULT EQUAL 0 AND FISSION_GIT_TOPLEVEL)
            file(REAL_PATH "${CMAKE_CURRENT_SOURCE_DIR}" FISSION_SOURCE_REAL)
            file(REAL_PATH "${FISSION_GIT_TOPLEVEL}" FISSION_GIT_TOPLEVEL_REAL)
            if (FISSION_SOURCE_REAL STREQUAL FISSION_GIT_TOPLEVEL_REAL)
                execute_process(
                        COMMAND "${GIT_EXECUTABLE}" describe --tags --always --dirty
                        WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}"
                        OUTPUT_VARIABLE FISSION_GIT_DESCRIBE
                        OUTPUT_STRIP_TRAILING_WHITESPACE
                        RESULT_VARIABLE FISSION_GIT_DESCRIBE_RESULT
                        ERROR_QUIET
                )
                if (FISSION_GIT_DESCRIBE_RESULT EQUAL 0 AND NOT "${FISSION_GIT_DESCRIBE}" STREQUAL "")
                    set(FISSION_VERSION "${FISSION_GIT_DESCRIBE}")
                endif ()
            endif ()
        endif ()
    endif ()
    if (FISSION_VERSION STREQUAL "")
        set(FISSION_VERSION "0.0.0-dev")
    endif ()
endif ()
message(STATUS "Fission version: ${FISSION_VERSION}")
# Preserve the complete value as a C++ string literal, including any semicolons or quotes.
string(REPLACE "\\" "\\\\" FISSION_VERSION_ESCAPED "${FISSION_VERSION}")
string(REPLACE "\"" "\\\"" FISSION_VERSION_ESCAPED "${FISSION_VERSION_ESCAPED}")
configure_file(
        "${CMAKE_CURRENT_SOURCE_DIR}/cmake/FissionVersion.hpp.in"
        "${CMAKE_CURRENT_BINARY_DIR}/generated/FissionVersion.hpp"
        @ONLY
)
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/generated/FissionVersionOverride.txt" "${FISSION_VERSION_OVERRIDE}")
add_custom_target(FissionVersionHeader
        COMMAND "${CMAKE_COMMAND}"
        "-DFISSION_SOURCE_DIR=${CMAKE_CURRENT_SOURCE_DIR}"
        "-DFISSION_VERSION_OVERRIDE_FILE=${CMAKE_CURRENT_BINARY_DIR}/generated/FissionVersionOverride.txt"
        "-DFISSION_OUTPUT=${CMAKE_CURRENT_BINARY_DIR}/generated/FissionVersion.hpp"
        "-DFISSION_GIT_EXECUTABLE=${GIT_EXECUTABLE}"
        -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/WriteFissionVersion.cmake"
        BYPRODUCTS "${CMAKE_CURRENT_BINARY_DIR}/generated/FissionVersion.hpp"
        VERBATIM
)

include(CTest)
include(CMakeDependentOption)
find_package(Threads REQUIRED)

option(BUILD_BINARY_NINJA_PLUGIN "Build the Fission Binary Ninja architecture/view plugin" OFF)
if (BUILD_BINARY_NINJA_PLUGIN)
    # The plugin links the Fission static libraries into a shared library, so
    # their objects must be relocatable on platforms that build the plugin as
    # a real .so (Linux/macOS). Windows ignores PIC.
    set(CMAKE_POSITION_INDEPENDENT_CODE ON)
endif ()


set(CMAKE_CXX_STANDARD 23)
option(USE_CCACHE "Use ccache as the compiler launcher when available." ON)

option(ALLOW_NON_STANDARD_MATH "Enable non-standard fast-math optimizations." OFF)
option(DEBUG_INFORMATION_EXTENSIVE "Emit extensive debug information." ON)
option(DEBUG_NO_INLINING "Disable function inlining for Debug builds." ON)
option(USE_LTO "Enable link-time optimization." OFF)

option(PRODUCTION_BUILD "Remove selected internal information from production builds." OFF)

option(ENABLE_PGO_CLANG_INSTRUMENT "Enable Clang PGO instrumentation." OFF)
option(ENABLE_PGO_CLANG_USE "Enable Clang PGO usage." OFF)

option(ENABLE_ASAN "Enable AddressSanitizer." OFF)
option(ENABLE_UBSAN "Enable UndefinedBehaviorSanitizer." OFF)
option(BUILD_LIBFUZZER "Build Fission.FuzzTarget, the coverage-guided libFuzzer bytecode target (clang, GNU front-end)." OFF)
cmake_dependent_option(USE_MIMALLOC "Use mimalloc for Fission-owned allocations." OFF "NOT ENABLE_ASAN" OFF)

if (CMAKE_C_COMPILER_FRONTEND_VARIANT STREQUAL "GNU")
    # Third-party C sources still use legacy declarations and pointer conversions.
    add_compile_options($<$<COMPILE_LANGUAGE:C>:-Wno-error=incompatible-pointer-types>)
    add_compile_options($<$<COMPILE_LANGUAGE:C>:-Wno-implicit-function-declaration>)
    add_compile_options($<$<COMPILE_LANGUAGE:C>:-Wno-deprecated-declarations>)
    add_compile_options($<$<COMPILE_LANGUAGE:C>:-Wno-unused-parameter>)
    if (CMAKE_C_COMPILER_ID MATCHES "Clang|AppleClang")
        add_compile_options($<$<COMPILE_LANGUAGE:C>:-Wno-c2y-extensions>)
    endif ()
endif ()


if (CMAKE_CXX_COMPILER_FRONTEND_VARIANT STREQUAL "GNU")
    if (USE_LTO AND (ENABLE_ASAN OR ENABLE_UBSAN))
        message(FATAL_ERROR "You must disable Link Time Optimization to use sanitisers.")
    endif ()

    if (ENABLE_ASAN AND ENABLE_UBSAN)
        add_compile_options(
                -fsanitize=address,undefined
        )
        add_link_options(
                -fsanitize=address,undefined
        )
    elseif (ENABLE_ASAN)
        add_compile_options(
                -fsanitize=address
        )
        add_link_options(
                -fsanitize=address
        )
    elseif (ENABLE_UBSAN)
        add_compile_options(
                -fsanitize=undefined
        )
        add_link_options(
                -fsanitize=undefined
        )
    endif ()

    if (BUILD_LIBFUZZER)
        # fuzzer-no-link without indirect-calls: clang 22 drops std::function destructor calls under that instrumentation
        add_compile_options(-fsanitize-coverage=inline-8bit-counters,pc-table,trace-cmp)
        add_link_options(-fsanitize=fuzzer-no-link)
        # The prebuilt libFuzzer runtime links the static MSVC STL without ASan container annotations.
        if (WIN32)
            set(CMAKE_MSVC_RUNTIME_LIBRARY MultiThreaded)
            add_compile_definitions(_DISABLE_STRING_ANNOTATION _DISABLE_VECTOR_ANNOTATION)
        endif ()
    endif ()
elseif (CMAKE_CXX_COMPILER_FRONTEND_VARIANT STREQUAL "MSVC")
    if (BUILD_LIBFUZZER)
        message(FATAL_ERROR "BUILD_LIBFUZZER needs clang with the GNU front-end.")
    endif ()

    if (ENABLE_UBSAN)
        message(FATAL_ERROR "The Undefined Behaviour Sanitiser is not available on MSVC front-end compilers!")
    endif ()

    if (ENABLE_ASAN)
        add_compile_options(/fsanitize=address)
    endif ()
endif ()

if (USE_CCACHE)
    include(cmake/ccache.cmake)
endif ()

include(cmake/identify_compiler.cmake)
include(cmake/CPM.cmake)
include(CheckCXXCompilerFlag)

function(append_supported_cxx_compile_options out_var)
    foreach (flag IN LISTS ARGN)
        string(MAKE_C_IDENTIFIER "FISSION_CXX_SUPPORTS_${flag}" flag_supported_var)
        check_cxx_compiler_flag("${flag}" "${flag_supported_var}")
        if (${flag_supported_var})
            list(APPEND ${out_var} "${flag}")
        endif ()
    endforeach ()

    set(${out_var} "${${out_var}}" PARENT_SCOPE)
endfunction()

if (CXX_COMPILER_KIND STREQUAL "clang-cl")
#While clang - cl provides better diagnostics, it's still scuffed on some aspects
#and could cause previously compatible with MSVC code to not work anymore.
    MESSAGE(FATAL_ERROR "Clang (with MSVC front-end) is not supported! Please use clang with a GNU front-end, or the Visual C/C++ compiler instead.")
endif ()

CPMAddPackage(
        NAME libassert
        GITHUB_REPOSITORY jeremy-rifkin/libassert
        GIT_TAG v2.2.0
        # libassert v2.2.0 needs <algorithm> in src/paths.cpp on newer toolchains.
        PATCH_COMMAND ${CMAKE_COMMAND}
            -D "SOURCE_DIR=<SOURCE_DIR>"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/patches/libassert-add-algorithm-include.cmake"
        OPTIONS
        "LIBASSERT_USE_MAGIC_ENUM ON"
)

CPMAddPackage(
        NAME Luau
        GITHUB_REPOSITORY luau-lang/luau
        GIT_TAG 0.748
)

if (USE_MIMALLOC)
    CPMAddPackage(
            NAME mimalloc
            GITHUB_REPOSITORY microsoft/mimalloc
            GIT_TAG f8401befa675adb13b98decababd7fdc59572477
            OPTIONS "MI_BUILD_SHARED OFF" "MI_BUILD_STATIC ON" "MI_BUILD_OBJECT OFF"
            "MI_BUILD_TESTS OFF" "MI_OVERRIDE OFF" "MI_STATS OFF"
    )
endif ()

# Override stale Boost component lists cached before these dependencies were added.
set(BOOST_INCLUDE_LIBRARIES beast json container CACHE STRING "Boost libraries required by Fission" FORCE)

CPMAddPackage(
        NAME Boost
        VERSION 1.86.0 # Versions less than 1.85.0 may need patches for installation targets.
        URL https://github.com/boostorg/boost/releases/download/boost-1.86.0/boost-1.86.0-cmake.tar.xz
        URL_HASH SHA256=2c5ec5edcdff47ff55e27ed9560b0a0b94b07bd07ed9928b476150e16b0efc57
        OPTIONS "BOOST_ENABLE_CMAKE ON" "BOOST_SKIP_INSTALL_RULES ON" # Set `OFF` for installation
        "BUILD_SHARED_LIBS OFF"
)

if (TARGET boost_asio)
    target_compile_definitions(boost_asio INTERFACE BOOST_ASIO_DISABLE_BOOST_COROUTINE)
    get_target_property(BOOST_ASIO_LINK_LIBRARIES boost_asio INTERFACE_LINK_LIBRARIES)
    if (BOOST_ASIO_LINK_LIBRARIES)
        list(REMOVE_ITEM BOOST_ASIO_LINK_LIBRARIES Boost::context Boost::coroutine)
        set_target_properties(boost_asio PROPERTIES INTERFACE_LINK_LIBRARIES "${BOOST_ASIO_LINK_LIBRARIES}")
    endif ()
endif ()

set_target_properties(
        Luau.VM
        Luau.VM.Internals
        Luau.Compiler
        Luau.CodeGen
        Luau.Ast
        Luau.Bytecode
        PROPERTIES
        SYSTEM ON
)

if (ENABLE_UBSAN AND CMAKE_CXX_COMPILER_FRONTEND_VARIANT STREQUAL "GNU")
    # Luau converts NaN/inf numbers to int by raw cast (luai_num2int), which the VM tolerates by design
    target_compile_options(Luau.VM PRIVATE -fno-sanitize=float-cast-overflow)
endif ()

if (CMAKE_CXX_COMPILER_FRONTEND_VARIANT STREQUAL "GNU")
    set(CXX_COMPILE_OPTIONS -Werror -Wall -Wextra -Wpedantic -pedantic -funroll-loops -fstack-protector-strong -fstack-protector-all)
    set(CXX_LINK_OPTIONS)
    append_supported_cxx_compile_options(CXX_COMPILE_OPTIONS -ftree-vectorize)

    if (CXX_COMPILER_KIND STREQUAL "clang")
        append_supported_cxx_compile_options(CXX_COMPILE_OPTIONS -Wmicrosoft -fslp-vectorize -fvectorize)
    endif ()

    if (CMAKE_SYSTEM_PROCESSOR MATCHES "x86_64|AMD64")
        list(APPEND CXX_COMPILE_OPTIONS -mavx)
    endif ()

    if (WIN32 AND CXX_TOOLCHAIN STREQUAL "mingw")
        list(APPEND CXX_COMPILE_OPTIONS -static)
        list(APPEND CXX_LINK_OPTIONS -static)
    elseif (CMAKE_SYSTEM_NAME STREQUAL "Linux")
        list(APPEND CXX_LINK_OPTIONS -static-libgcc -static-libstdc++)
    endif ()

    if (CMAKE_BUILD_TYPE STREQUAL "Debug")
        list(APPEND CXX_COMPILE_OPTIONS -Og)
        if (DEBUG_NO_INLINING)
            list(APPEND CXX_COMPILE_OPTIONS -fno-inline-functions)
        endif ()
    endif ()

    if (USE_LTO)
        if (CXX_COMPILER_KIND STREQUAL "clang")
            list(APPEND CXX_COMPILE_OPTIONS -flto=full -fwhole-program-vtables)
            list(APPEND CXX_LINK_OPTIONS -flto=full -fwhole-program-vtables)
        else ()
            list(APPEND CXX_COMPILE_OPTIONS -flto)
            list(APPEND CXX_LINK_OPTIONS -flto)
        endif ()
    endif ()

    if (ALLOW_NON_STANDARD_MATH)
        list(APPEND CXX_COMPILE_OPTIONS -ffast-math)
    endif ()

    if (DEBUG_INFORMATION_EXTENSIVE)
        list(APPEND CXX_COMPILE_OPTIONS -g3)
        list(APPEND CXX_LINK_OPTIONS -g3)
    endif ()

    if (ENABLE_PGO_CLANG_INSTRUMENT AND ENABLE_PGO_CLANG_USE)
        message(WARNING "PGO_INSTRUMENT and PGO_USE both are as ON, nothing will happen.")
    endif ()

    if (ENABLE_PGO_CLANG_INSTRUMENT AND NOT ENABLE_PGO_CLANG_USE)
        list(APPEND CXX_COMPILE_OPTIONS -fprofile-generate)
        list(APPEND CXX_LINK_OPTIONS -fprofile-generate)
    endif ()

    if (NOT ENABLE_PGO_CLANG_INSTRUMENT AND ENABLE_PGO_CLANG_USE)
        list(APPEND CXX_COMPILE_OPTIONS -fprofile-use=./rbxcli.profdata)
        list(APPEND CXX_LINK_OPTIONS -fprofile-use=./rbxcli.profdata)
    endif ()

elseif (CMAKE_CXX_COMPILER_FRONTEND_VARIANT STREQUAL "MSVC")
    set(CXX_COMPILE_OPTIONS /arch:AVX2 /WX /W4 /permissive- /Zc:preprocessor /Ob3 /O2 /Ot
            /wd4127 #[==[ conditional expression is constant ]==]
            /wd4068 #[==[ unknown pragma '...' ]==]
            /wd4324 #[==[ THIS IS A REALLY STUPID WARNING, MSVC WHY? ]==]
            /wd4820 #[==[ THIS IS A REALLY STUPID WARNING, MSVC WHY? ]==]
            /wd5045 #[==[ Compiler will insert Spectre mitigation for memory load if /Qspectre switch specified -- Why the fuck would you warn for this? ]==]
            /wd4365 #[==[ 'argument': conversion from '...' to '...', signed/unsigned mismatch ]==]
            /wd4244 #[==[ conversion from '...' to '...', possible loss of data ]==]
            /wd4267 #[==[ conversion from 'size_t' to '...', possible loss of data ]==]
            /wd5219 #[==[ implicit conversion from '...' to '...', possible loss of data ]==]
            /wd5039 #[==[ pointer or reference to potentially throwing function passed to 'extern "C"' function under -EHc. Undefined behavior may occur if this function throws an exception. ]==]
            /wd4625 #[==[ blah blah copy implcitly deleted blah blah ]==]
            /wd5026 #[==[ blah blah copy implcitly deleted blah blah ]==]
            /wd4626 #[==[ blah blah copy implcitly deleted blah blah ]==]
            /wd5027 #[==[ blah blah copy implcitly deleted blah blah ]==]
            /wd5267 #[==[ definition of implicit copy constructor for '...' is deprecated because it has a user-provided destructor ]==]
            /wd4702 #[==[ unreachable code (it is not.) ]==]
            /wd4668 #[==[ '...' is not defined as a preprocessor macro, replacing with '0' for '#if/#elif' ]==]
            /wd4464 #[==[ relative include path contains '..' ]==]
    )

    if (USE_LTO)
        list(APPEND CXX_LINK_OPTIONS /LTCG /GL)
    endif ()

    if (DEBUG_INFORMATION_EXTENSIVE)
        list(APPEND CXX_COMPILE_OPTIONS /Z7)
        list(APPEND CXX_LINK_OPTIONS /Z7)
    endif ()

endif ()

add_library(Fission.Common STATIC
        Fission.Common/src/InstructionDecoder.cpp

        Fission.Common/include/InstructionDecoder.hpp
        Fission.Common/include/BinaryReader.hpp
)
target_include_directories(Fission.Common PUBLIC Fission.Common/include)
if (USE_MIMALLOC)
    target_link_libraries(Fission.Common PUBLIC mimalloc-static)
    target_compile_definitions(Fission.Common PUBLIC FISSION_USE_MIMALLOC)
endif ()
target_compile_options(Fission.Common PRIVATE ${CXX_COMPILE_OPTIONS})
target_link_options(Fission.Common PRIVATE ${CXX_LINK_OPTIONS})

add_library(Fission.Decompiler STATIC
        Fission.Decompiler/src/Deserializer.cpp
        Fission.Decompiler/include/Deserializer.hpp
        Fission.Decompiler/src/BytecodeLifter.cpp
        Fission.Decompiler/include/ControlFlowAnalyzer.hpp
        Fission.Decompiler/src/ControlFlowAnalyzer.cpp
        Fission.Decompiler/include/DenominatorAnalysis.hpp
        Fission.Decompiler/src/DenominatorAnalysis.cpp
        Fission.Decompiler/include/SSABuilder.hpp
        Fission.Decompiler/src/SSABuilder.cpp
        Fission.Decompiler/include/Analysis/RobloxTypeInferer.hpp
        Fission.Decompiler/src/Analysis/RobloxTypeInferer.cpp
        Fission.Decompiler/include/Analysis/TypeInferer.hpp
        Fission.Decompiler/src/Analysis/TypeInferer.cpp
        Fission.Decompiler/include/Analysis/ConstantPropagation.hpp
        Fission.Decompiler/src/Analysis/ConstantPropagation.cpp
        Fission.Decompiler/include/Analysis/CorrelatedReads.hpp
        Fission.Decompiler/src/Analysis/CorrelatedReads.cpp
        Fission.Decompiler/src/Decompiler.cpp
        Fission.Decompiler/src/PublicApi.cpp
        Fission.Decompiler/include/Fission/Decompiler.hpp
        Fission.Decompiler/include/Fission/Fission.hpp
        Fission.Decompiler/include/Fission/Optimizer.hpp
        Fission.Decompiler/include/Fission/Renamer.hpp
        Fission.Decompiler/include/Fission/Rewriter.hpp
        Fission.Decompiler/include/Fission/Types.hpp
        Fission.Decompiler/include/SafetyGuard.hpp
        Fission.Decompiler/include/FloatingPointClassify.hpp
        Fission.Decompiler/include/SourceGenerator/Generator.hpp
        Fission.Decompiler/include/Rewriters/ASTRewriter.hpp
        Fission.Decompiler/include/Rewriters/AttributeRenamer.hpp
        Fission.Decompiler/include/Rewriters/ClassMethodRewriter.hpp
        Fission.Decompiler/include/Rewriters/GetterRenamer.hpp
        Fission.Decompiler/include/Rewriters/ExitFlagFolder.hpp
        Fission.Decompiler/include/Rewriters/GuardedArmOpener.hpp
        Fission.Decompiler/include/Rewriters/StateMachineReducer.hpp
        Fission.Decompiler/include/Rewriters/IfChainSimplifier.hpp
        Fission.Decompiler/include/Rewriters/PatternRenamer.hpp
        Fission.Decompiler/include/Rewriters/PropertyRenamer.hpp
        Fission.Decompiler/include/Rewriters/RequireRenamer.hpp
        Fission.Decompiler/include/Rewriters/ReverseFieldRenamer.hpp
        Fission.Decompiler/include/Rewriters/ScopeAwareRenamer.hpp
        Fission.Decompiler/include/Rewriters/ScopeBlockIntroducer.hpp
        Fission.Decompiler/include/Rewriters/SelfAssignmentEliminator.hpp
        Fission.Decompiler/include/Rewriters/ShortCircuitFolder.hpp
        Fission.Decompiler/include/AbstractSyntaxTree/ASTNode.hpp
        Fission.Decompiler/include/AbstractSyntaxTree/Nodes/RootNode.hpp
        Fission.Decompiler/include/AbstractSyntaxTree/Visitor.hpp
        Fission.Decompiler/include/AbstractSyntaxTree/Nodes/CommentNode.hpp
        Fission.Decompiler/src/ASTLifter.cpp
        Fission.Decompiler/src/ASTLifterInlining.cpp
        Fission.Decompiler/src/ASTLifterInlineRegions.cpp
        Fission.Decompiler/src/InlineCallRecovery.cpp
        Fission.Decompiler/src/ASTLifterExpressions.cpp
        Fission.Decompiler/src/ASTLifterConditions.cpp
)

target_include_directories(Fission.Decompiler PUBLIC Fission.Decompiler/include)
add_library(Fission::Decompiler ALIAS Fission.Decompiler)
target_compile_options(Fission.Decompiler PRIVATE ${CXX_COMPILE_OPTIONS})
target_link_options(Fission.Decompiler PRIVATE ${CXX_LINK_OPTIONS})
target_link_libraries(Fission.Decompiler PUBLIC Fission.Common libassert::assert Luau.Ast Luau.Compiler Luau.VM Luau.VM.Internals Boost::container Boost::unordered Threads::Threads)

if (BUILD_BINARY_NINJA_PLUGIN)
    add_subdirectory(Fission.BinaryNinja)
endif ()

add_executable(Fission.CLI
        Fission.CLI/src/main.cpp
        Fission.Decompiler/include/BytecodeLifter.hpp
        Fission.Decompiler/include/Decompiler.hpp
        Fission.Decompiler/include/ASTLifter.hpp
)
target_link_libraries(Fission.CLI PUBLIC Fission.Decompiler)
if (WIN32)
    target_link_libraries(Fission.CLI PRIVATE crypt32)
endif ()
target_compile_options(Fission.CLI PRIVATE ${CXX_COMPILE_OPTIONS})
target_link_options(Fission.CLI PRIVATE ${CXX_LINK_OPTIONS})

foreach (batch_target Fission.Batch Fission.Batch.Worker)
    add_executable(${batch_target} Fission.Batch/src/main.cpp)
    target_link_libraries(${batch_target} PRIVATE Fission.Decompiler Boost::json)
    target_compile_options(${batch_target} PRIVATE ${CXX_COMPILE_OPTIONS})
    if (CMAKE_CXX_COMPILER_ID MATCHES "Clang" AND WIN32)
        target_compile_options(${batch_target} PRIVATE -Wno-error=language-extension-token -Wno-error=gnu-anonymous-struct -Wno-error=nested-anon-types)
    endif ()
    if (CMAKE_CXX_COMPILER_ID MATCHES "Clang" AND ALLOW_NON_STANDARD_MATH)
        # boost.json's parser names infinity, which -ffast-math flags
        target_compile_options(${batch_target} PRIVATE -Wno-nan-infinity-disabled)
    endif ()
    target_link_options(${batch_target} PRIVATE ${CXX_LINK_OPTIONS})
endforeach ()

add_library(Fission.Server STATIC
    Fission.Server/src/Server.cpp
    Fission.Server/include/Server.hpp
    Fission.Server/include/ServerTransport.hpp
)
target_include_directories(Fission.Server PUBLIC
        Fission.Server/include
        "${CMAKE_CURRENT_BINARY_DIR}/generated"
)
add_dependencies(Fission.Server FissionVersionHeader)
# Consumers of Fission.Server also compile Boost.Asio headers.
target_link_libraries(Fission.Server PUBLIC Fission.Decompiler Boost::beast Boost::json Threads::Threads)
if (WIN32)
    # psapi: GetProcessMemoryInfo feeds the resident-set admission limit.
    target_link_libraries(Fission.Server PUBLIC ws2_32 psapi)
    target_compile_definitions(Fission.Server PUBLIC _WIN32_WINNT=0x0601)
endif ()
target_compile_options(Fission.Server PRIVATE ${CXX_COMPILE_OPTIONS})
if (CMAKE_CXX_COMPILER_ID MATCHES "Clang")
    target_compile_options(Fission.Server PRIVATE -Wno-error=deprecated-literal-operator)
    if (WIN32)
        target_compile_options(Fission.Server PRIVATE
                -Wno-error=language-extension-token
                -Wno-error=gnu-anonymous-struct
                -Wno-error=nested-anon-types
                -Wno-error=microsoft-cpp-macro
        )
    endif ()
elseif (CMAKE_CXX_COMPILER_ID STREQUAL "MSVC")
    target_compile_options(Fission.Server PRIVATE /wd5311)
endif ()
target_link_options(Fission.Server PRIVATE ${CXX_LINK_OPTIONS})

add_executable(Fission.Server.CLI
    Fission.Server/CLI/main.cpp
)
set_target_properties(Fission.Server.CLI PROPERTIES OUTPUT_NAME Fission.Server)
add_dependencies(Fission.Server.CLI FissionVersionHeader)
target_link_libraries(Fission.Server.CLI PUBLIC Fission.Server)
target_compile_options(Fission.Server.CLI PRIVATE ${CXX_COMPILE_OPTIONS})
target_link_options(Fission.Server.CLI PRIVATE ${CXX_LINK_OPTIONS})

# Random-source and bytecode mutation harness.
option(BUILD_FUZZING "Build the Fission.Fuzzing harness" ON)
if (BUILD_FUZZING)
    add_executable(Fission.Fuzzing
            Fission.Fuzzing/src/main.cpp
            Fission.Fuzzing/src/LuauAstGenerator.cpp
            Fission.Fuzzing/src/FissionAstGenerator.cpp
            Fission.Fuzzing/include/LuauAstGenerator.hpp
            Fission.Fuzzing/include/FissionAstGenerator.hpp
            Fission.Fuzzing/include/FuzzOracle.hpp
            Fission.Fuzzing/include/BytecodeProof.hpp
            Fission.Fuzzing/include/PatternEnumerator.hpp
            Fission.Fuzzing/include/ProgramShape.hpp
            Fission.Fuzzing/include/ProofCampaign.hpp
            Fission.Fuzzing/include/SemanticOracle.hpp
    )
    target_include_directories(Fission.Fuzzing PRIVATE Fission.Fuzzing/include)
    # This Luau version has no transpiler; the harness prints generated AST nodes directly.
    target_link_libraries(Fission.Fuzzing PRIVATE Fission.Decompiler)
    target_compile_options(Fission.Fuzzing PRIVATE ${CXX_COMPILE_OPTIONS})
    target_link_options(Fission.Fuzzing PRIVATE ${CXX_LINK_OPTIONS})
    target_compile_definitions(Fission.Fuzzing PRIVATE FISSION_FUZZING_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}/Fission.Fuzzing")

    if (BUILD_LIBFUZZER)
        add_executable(Fission.FuzzTarget Fission.Fuzzing/src/LibFuzzerTarget.cpp)
        target_link_libraries(Fission.FuzzTarget PRIVATE Fission.Decompiler)
        target_compile_options(Fission.FuzzTarget PRIVATE ${CXX_COMPILE_OPTIONS})
        target_link_options(Fission.FuzzTarget PRIVATE ${CXX_LINK_OPTIONS} -fsanitize=fuzzer)
    endif ()
endif()

if (BUILD_TESTING)
    CPMAddPackage(
            NAME Catch2
            GITHUB_REPOSITORY catchorg/Catch2
            GIT_TAG v3.14.0
    )

    add_executable(Fission.Tests
            Fission.Tests/TestLibassertHandler.cpp
            Fission.Tests/API/PublicApiTests.cpp
            Fission.Tests/Decoding/BytecodeV6Decoding.cpp
            Fission.Tests/Decoding/BytecodeV10V12Decoding.cpp
            Fission.Tests/Decoding/LegacyTypeEncodingRegression.cpp
            Fission.Tests/CFG/CFGCoherence.cpp
            Fission.Tests/Decompiler/DecompilationRoundtrip.cpp
            Fission.Tests/Decompiler/DebugNotesRegressions.cpp
            Fission.Tests/Decompiler/BindingLifetimeRegressions.cpp
            Fission.Tests/Decompiler/EmptyLoopConditionRegressions.cpp
            Fission.Tests/Decompiler/ExpressionLifetimeBatch4Regressions.cpp
            Fission.Tests/Decompiler/ForwardDeclarationRegressions.cpp
            Fission.Tests/Decompiler/LoopOperandRegressions.cpp
            Fission.Tests/Decompiler/RepeatExitRegressions.cpp
            Fission.Tests/Decompiler/LiftingSemantics.cpp
            Fission.Tests/Decompiler/LiftingSemanticsPart2.cpp
            Fission.Tests/Decompiler/LiftingSemanticsPart3.cpp
            Fission.Tests/Decompiler/RewriterReviewRegressions.cpp
            Fission.Tests/Decompiler/DeepPrunerRegressions.cpp
            Fission.Tests/Decompiler/SafetyGuardTests.cpp
            Fission.Tests/Decompiler/ControlFlowRegressions.cpp
            Fission.Tests/Decompiler/ControlFlowRegressionRewriters.cpp
            Fission.Tests/Decompiler/ControlFlowRegressionClosures.cpp
            Fission.Tests/Decompiler/ControlFlowRewriterRegressions.cpp
            Fission.Tests/Decompiler/ControlFlowRewriterRegressionsPart2.cpp
            Fission.Tests/Decompiler/ControlFlowRewriterRegressionsPart3.cpp
            Fission.Tests/Decompiler/ConditionFolderRegressions.cpp
            Fission.Tests/Decompiler/ConditionFolderVariationMatrix.cpp
            Fission.Tests/Decompiler/ComplexControlFlow.cpp
            Fission.Tests/Decompiler/TypeInference.cpp
            Fission.Tests/Decompiler/IREquivalence.cpp
            Fission.Tests/Decompiler/ClassDeclarations.cpp
            Fission.Tests/Decompiler/CheckPendingRegressions.cpp
            Fission.Tests/Decompiler/BehaviourCorpus.cpp
            Fission.Tests/Decompiler/BytecodeProofTests.cpp
            Fission.Tests/Decompiler/PersistentMapTests.cpp
            Fission.Tests/Decompiler/StateMachines.cpp
            Fission.Tests/Decompiler/ScopeCaptureRegressions.cpp
            Fission.Tests/Decompiler/RosettaIntegrationRegressions.cpp
            Fission.Tests/Decompiler/MethodReceiverInliningRegressions.cpp
            Fission.Tests/Decompiler/RecycledRegisterDeclarations.cpp
            Fission.Tests/Decompiler/FuzzCampaignRegressions.cpp
            Fission.Tests/Decompiler/FuzzRecompileRegressions.cpp
            Fission.Tests/Decompiler/FuzzRecompileLoopSyntaxRegressions.cpp
            Fission.Tests/Decompiler/FuzzRun35678124075Regressions.cpp
            Fission.Tests/Decompiler/FuzzRun35687267534Regressions.cpp
            Fission.Tests/Decompiler/ReplayDivergenceRegressions.cpp
            Fission.Tests/Decompiler/ReplayDivergenceLoopAudit.cpp
            Fission.Tests/Decompiler/ReplayDivergenceCompilerAudit.cpp
            Fission.Tests/Decompiler/LoopShapeMatrix.cpp
            Fission.Tests/Decompiler/PlacementMatrix.cpp
            Fission.Tests/Decompiler/SemanticOracleRegressions.cpp
            Fission.Tests/Decompiler/CompilerLiftingAuditRegressions.cpp
            Fission.Tests/Decompiler/FuzzSemanticRegressions.cpp
            Fission.Tests/Decompiler/FuzzSemanticEvaluationRegressions.cpp
            Fission.Tests/Decompiler/WhileLatchContinueMergeRegressions.cpp
            Fission.Tests/Decompiler/VarargCapturedAssignmentRegressions.cpp
            Fission.Tests/Decompiler/ChaosMachineRegression.cpp
            Fission.Tests/Decompiler/ChaosMachineNestedIfExprRegression.cpp
            Fission.Tests/Decompiler/ChaosMachineStateMachineRegression.cpp
            Fission.Tests/SSA/SSAInvariants.cpp
            Fission.Tests/Server/ServerMemoryLinux.cpp
            Fission.Tests/Server/ServerBehaviour.cpp
            Fission.Tests/Server/ServerReadDeadline.cpp
    )

    target_link_libraries(Fission.Tests PRIVATE
            Fission.Common
            Fission.Decompiler
            Fission.Server
            Catch2::Catch2WithMain
            Catch2
    )

    add_dependencies(Fission.Tests FissionVersionHeader)
    target_compile_options(Fission.Tests PRIVATE ${CXX_COMPILE_OPTIONS})
    target_link_options(Fission.Tests PRIVATE ${CXX_LINK_OPTIONS})

    # File-based regressions run from arbitrary working directories.
    target_compile_definitions(Fission.Tests PRIVATE
            FISSION_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}"
            FISSION_SERVER_EXE="$<TARGET_FILE:Fission.Server.CLI>"
    )
    add_dependencies(Fission.Tests Fission.Server.CLI)

    list(APPEND CMAKE_MODULE_PATH "${Catch2_SOURCE_DIR}/extras")

    include(Catch)
    catch_discover_tests(Fission.Tests)
endif()
