// Created by Dottik on 24/9/2026.
// Co-Created using Codex.

#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Deserializer.hpp"
#include "InstructionDecoder.hpp"
#include "LiftingSemanticsTestSupport.hpp"
#include "SSABuilder.hpp"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-parameter"
#include "Luau/Compiler.h"
#pragma clang diagnostic pop
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <chrono>
#include <cstdint>
#include <format>
#include <string>
#include <vector>

namespace {
    void AppendVarint(std::string &out, uint32_t value) {
        do {
            auto byte = static_cast<uint8_t>(value & 0x7f);
            value >>= 7;
            if (value)
                byte |= 0x80;
            out.push_back(static_cast<char>(byte));
        } while (value);
    }

    void AppendU32(std::string &out, uint32_t value) {
        for (int i = 0; i < 4; ++i)
            out.push_back(static_cast<char>((value >> (i * 8)) & 0xff));
    }

    // one v9 proto with the given raw instruction words and no constants/subfunctions.
    std::string SingleFunctionBytecode(const std::vector<uint32_t> &instructions) {
        std::string proto;
        proto.append({char(1), char(0), char(0), char(0), char(0), char(0)}); // stack, params, upvalues, vararg, flags, empty type info
        AppendVarint(proto, static_cast<uint32_t>(instructions.size()));
        for (uint32_t instruction : instructions)
            AppendU32(proto, instruction);
        AppendVarint(proto, 0);   // constants
        AppendVarint(proto, 0);   // child protos
        AppendVarint(proto, 0);   // line defined
        AppendVarint(proto, 0);   // debug name
        proto.push_back(char(0)); // line info
        proto.push_back(char(0)); // debug info

        std::string bytecode;
        bytecode.push_back(char(9)); // bytecode version
        bytecode.push_back(char(3)); // type version
        AppendVarint(bytecode, 0);   // strings
        bytecode.push_back(char(0)); // no userdata mappings
        AppendVarint(bytecode, 1);   // one proto
        bytecode += proto;
        AppendVarint(bytecode, 0); // main proto id
        return bytecode;
    }
} // namespace

TEST_CASE("Compiler audit: unread local keeps global read effects", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::CheckSameTraceWithPrelude(
        "local unused = watched\nprint('after')",
        R"LUA(setmetatable(getfenv(), {
    __index = function(_, key)
        if key == "watched" then print("read watched") end
    end
}))LUA"
    );
}

TEST_CASE("Compiler audit: global self-assignment keeps environment callbacks", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::CheckSameTraceWithPrelude(
        "watched = watched\nprint('after')",
        R"LUA(setmetatable(getfenv(), {
    __index = function(_, key)
        if key == "watched" then print("read watched"); return 7 end
    end,
    __newindex = function(_, key, value)
        if key == "watched" then print("write watched", value) end
    end
}))LUA"
    );
}

TEST_CASE("Compiler audit: GETIMPORT retains its full constant index", "[Decompiler][CompilerAudit][IR]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::string source;
    for (int i = 0; i < 270; ++i)
        source += "print('filler" + std::to_string(i) + "')\n";
    source += "return math.pi";

    Luau::CompileOptions options{};
    options.optimizationLevel = 1;
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    Fission::InstructionDecoder decoder{};
    BytecodeLifter lifter{&decoder};
    const auto lifted = lifter.LiftDeserializedBytecode(*decoded);

    bool sawHighImport = false;
    const auto &raw = decoded->lpMainFunction->instructions;
    REQUIRE(lifted.instructions.size() == raw.size());
    for (size_t pc = 0; pc < raw.size(); ++pc) {
        if (raw[pc].GetOpCode() != LOP_GETIMPORT || raw[pc].GetD() <= 255)
            continue;
        sawHighImport = true;
        REQUIRE(lifted.instructions[pc].operation == LiftedOperation::GETIMPORT);
        CHECK(lifted.instructions[pc].operands[1].value.imm.k == raw[pc].GetD());
    }
    REQUIRE(sawHighImport);
}

TEST_CASE("Compiler audit: deep table literals keep their values", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    constexpr int depth = 110;
    std::string source = "local t = " + std::string(depth, '{') + "7" + std::string(depth, '}') + "\n";
    source += "for i = 1, " + std::to_string(depth) + " do t = t[1] end\nreturn t";
    const auto bytecode = Luau::compile(source);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    const auto decompiled = lifting_semantics_test::DecompileOrFail(source);
    lifting_semantics_test::CheckSameTrace(source, decompiled, 1);
}

TEST_CASE("Compiler audit: closing captured locals preserves multret tail", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = "local x = 1\nlocal function capture() return x end\nx = 2\nreturn 5, math.modf(3.5)";
    Luau::CompileOptions options{};
    options.optimizationLevel = 1;
    options.debugLevel = 2;
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    const auto &instructions = decoded->lpMainFunction->instructions;
    bool foundProducerThenClose = false;
    for (size_t i = 0; i + 2 < instructions.size(); ++i)
        if (instructions[i].GetOpCode() == LOP_CALL && instructions[i + 1].GetOpCode() == LOP_CLOSEUPVALS && instructions[i + 2].GetOpCode() == LOP_RETURN) {
            foundProducerThenClose = true;
            break;
        }
    REQUIRE(foundProducerThenClose);
    const auto decompiled = lifting_semantics_test::DecompileVanillaOrFail(bytecode);
    INFO("decompiled:\n" << decompiled);
    lifting_semantics_test::CheckSameTrace(source, decompiled, 1);
}

TEST_CASE("Compiler audit: unused table with NaN key still raises", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = "local unused = { [0 / 0] = 1 }\nreturn 7";
    Luau::CompileOptions options{};
    options.optimizationLevel = 1;
    options.debugLevel = 2;
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    const auto decompiled = lifting_semantics_test::DecompileVanillaOrFail(bytecode);
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto output = fuzz::RunLuauTrace(Luau::compile(decompiled, options), prelude);
    INFO("decompiled:\n" << decompiled);
    REQUIRE(original.status == fuzz::SemTrace::Status::Error);
    CHECK(output.status == original.status);
    CHECK(output.trace == original.trace);
}

TEST_CASE("Compiler audit: global lookup stays before intervening call", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string prelude = R"LUA(local state = 0
trigger = function() state = 1 end
setmetatable(getfenv(), {
    __index = function(_, key)
        if key == "watched" then print("read", state); return state end
    end
}))LUA";
    const auto check = [&](const std::string &source, auto opcode) {
        Luau::CompileOptions options{};
        options.debugLevel = 2;
        const auto bytecode = Luau::compile(source, options);
        Deserializer deserializer{};
        const auto decoded = deserializer.Deserialize(bytecode);
        REQUIRE(decoded.has_value());
        bool found = false;
        for (const auto &instruction : decoded->lpMainFunction->instructions)
            found |= instruction.GetOpCode() == opcode;
        REQUIRE(found);
        lifting_semantics_test::CheckSameTraceWithPrelude(source, prelude);
    };
    check("local x = watched\ntrigger()\nreturn x", LOP_GETIMPORT);
    check("watched = nil\nlocal x = watched\ntrigger()\nreturn x", LOP_GETGLOBAL);
}

TEST_CASE("Compiler audit: generic loop latch reads generator state and control", "[Decompiler][CompilerAudit][SSA]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function step(state, index)
    if index < 2 then return index + 1, index + 1 end
end
local sum = 0
for key, value in step, {}, 0 do sum += value end
return sum)LUA";
    Luau::CompileOptions options{};
    options.optimizationLevel = 1;
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    Fission::InstructionDecoder decoder{};
    BytecodeLifter lifter{&decoder};
    auto lifted = lifter.LiftDeserializedBytecode(*decoded);
    ControlFlowAnalyzer cfa{};
    auto analyzed = cfa.DetermineBasicBlocks(&lifted);
    cfa.OptimizeGraph(analyzed);
    cfa.PruneUnreachable(analyzed);
    cfa.IdentifyStructures(analyzed);
    SSABuilder ssa{};
    ssa.Build(analyzed);

    bool found = false;
    for (const auto &instruction : lifted.instructions) {
        if (instruction.operation != LiftedOperation::FORGLOOP)
            continue;
        found = true;
        const auto use = analyzed.implicitUses.find(&instruction);
        REQUIRE(use != analyzed.implicitUses.end());
        REQUIRE(use->second.size() == 3);
        CHECK(use->second[0] == instruction.operands[0].ssaVersion);
    }
    REQUIRE(found);
}

TEST_CASE("Compiler short-circuit fallback remains reachable after false primary", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function k(a, b, c, d)
    return (a and b) and c or d
end
print(k(true, true, false, 7))
print(k(false, true, true, 8))
return k(true, true, 5, 9))LUA";
    for (int optLevel : {0, 1, 2}) {
        const auto output = lifting_semantics_test::DecompileOrFail(source, optLevel);
        lifting_semantics_test::CheckSameTrace(source, output, optLevel);
    }
}

TEST_CASE("Compiler shared short-circuit fallback runs after a false first value", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function nested(x, y, z)
    return (x and y) or (z and 42) or "fallback"
end
print(nested(true, false, false))
print(nested(true, nil, true))
print(nested(true, 5, false)))LUA";
    for (int optLevel : {0, 1, 2}) {
        const auto output = lifting_semantics_test::DecompileOrFail(source, optLevel);
        INFO("optimization level: " << optLevel << "\ndecompiled:\n" << output);
        lifting_semantics_test::CheckSameTrace(source, output, optLevel);
    }
}

TEST_CASE("Compiler variadic table list preserves all results after computed fields", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function key() print("key"); return "x" end
local function value() print("value"); return 1 end
local function make(...)
    local t = {[key()] = value(), 10, [key()] = value(), ...}
    print(t.x, t[1], t[2], t[3], t[4])
end
local function pass(...) return ... end
local function makeCall(...)
    local t = {[key()] = value(), 10, [key()] = value(), pass(...)}
    print(t.x, t[1], t[2], t[3], t[4])
end
make(10, false)
make()
make(10, nil, false)
makeCall(10, false))LUA";
    for (int optLevel : {0, 1, 2}) {
        const auto output = lifting_semantics_test::DecompileOrFail(source, optLevel);
        INFO("optimization level: " << optLevel << "\ndecompiled:\n" << output);
        lifting_semantics_test::CheckSameTrace(source, output, optLevel);
    }
}

TEST_CASE("Compiler variadic table list preserves results after global keys", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function value() print("value"); return 1 end
local function make(...)
    local t = {[keyA] = value(), 10, [keyB] = value(), ...}
    print(t.x, t.y, t[1], t[2], t[3])
end
keyA = "x"
keyB = "y"
make(10, false))LUA";
    for (int optLevel : {0, 1, 2}) {
        const auto output = lifting_semantics_test::DecompileOrFail(source, optLevel);
        INFO("optimization level: " << optLevel << "\ndecompiled:\n" << output);
        lifting_semantics_test::CheckSameTrace(source, output, optLevel);
    }
}

TEST_CASE("Compiler variadic table list preserves results after conditional keys", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function make(c, ...)
    local t = {[c and "x" or "y"] = 1, 10, [c and "a" or "b"] = 2, ...}
    print(t.x, t.y, t.a, t.b, t[1], t[2], t[3])
end
make(true, 10, false)
make(false, 10, false))LUA";
    for (int optLevel : {0, 1, 2}) {
        const auto output = lifting_semantics_test::DecompileOrFail(source, optLevel);
        INFO("optimization level: " << optLevel << "\ndecompiled:\n" << output);
        lifting_semantics_test::CheckSameTrace(source, output, optLevel);
    }
}

TEST_CASE("Compiler arithmetic chains remain recompilable", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::string source = "local x = 0\ncold = true\nif cold then\n";
    for (int i = 0; i < 10000; ++i)
        source += "x += 1\n";
    source += "end\nreturn x\n";
    const auto output = lifting_semantics_test::DecompileOrFail(source, 0);
    REQUIRE(lifting_semantics_test::CompilesOk(output));
    lifting_semantics_test::CheckSameTrace(source, output, 0);
}

TEST_CASE("Compiler method debug name does not shadow visible bindings", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string capturesOuter = R"LUA(local function count()
    print("outer")
    return 3
end
local obj = {}
function obj:count()
    return count()
end
print(obj:count(), count()))LUA";
    const std::string usesOuterLater = R"LUA(local function count()
    return 3
end
local obj = {}
function obj:count()
    return 4
end
print(obj:count(), count()))LUA";
    const std::string shadowsGlobal = R"LUA(local obj = {}
function obj:print()
    print("inner")
    return 4
end
print("outer")
print(obj:print()))LUA";
    for (int optLevel : {0, 1}) {
        for (const auto &source : {capturesOuter, usesOuterLater}) {
            const auto output = lifting_semantics_test::DecompileOrFail(source, optLevel);
            INFO("optimization level: " << optLevel << "\ndecompiled:\n" << output);
            lifting_semantics_test::CheckSameTrace(source, output, optLevel);
        }
    }
    for (int optLevel : {0, 1, 2}) {
        const auto output = lifting_semantics_test::DecompileOrFail(shadowsGlobal, optLevel);
        INFO("optimization level: " << optLevel << "\ndecompiled:\n" << output);
        lifting_semantics_test::CheckSameTrace(shadowsGlobal, output, optLevel);
    }
}

TEST_CASE("Compiler vector constant does not bind to a captured Vector3 local", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local v = Vector3.new(1, 2, 3)
local Vector3 = 5
local function read() return Vector3 end
Vector3 += 1
print(read(), v))LUA";
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 2;
    options.vectorLib = "Vector3";
    options.vectorCtor = "new";
    options.vectorType = "Vector3";
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    bool foundVector = false;
    for (const auto &constant : decoded->lpMainFunction->constants)
        foundVector |= constant.kType == LUA_TVECTOR;
    REQUIRE(foundVector);
    const auto output = lifting_semantics_test::DecompileVanillaOrFail(bytecode);
    INFO("decompiled:\n" << output);
    REQUIRE(lifting_semantics_test::Contains(output, "local __fissionVectorCtor = vector.create"));
    REQUIRE(lifting_semantics_test::Contains(output, "__fissionVectorCtor(1, 2, 3)"));
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(reconstructed.status == original.status);
    CHECK(reconstructed.trace == original.trace);
}

TEST_CASE("Compiler vector.create constant survives a Vector3 global write", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = "Vector3 = 5\nlocal v = vector.create(1, 2, 3)\nprint(v)";
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 2;
    options.vectorLib = "Vector3";
    options.vectorCtor = "new";
    options.vectorType = "Vector3";
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    bool foundVector = false;
    for (const auto &constant : decoded->lpMainFunction->constants)
        foundVector |= constant.kType == LUA_TVECTOR;
    REQUIRE(foundVector);
    const auto output = lifting_semantics_test::DecompileVanillaOrFail(bytecode);
    INFO("decompiled:\n" << output);
    const auto captureAt = output.find("local __fissionVectorCtor = vector.create");
    REQUIRE(captureAt != std::string::npos);
    REQUIRE(captureAt < output.find("Vector3 = 5"));
    REQUIRE(lifting_semantics_test::Contains(output, "print(__fissionVectorCtor(1, 2, 3))"));
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(reconstructed.status == original.status);
    CHECK(reconstructed.trace == original.trace);
}

TEST_CASE("Compiler vector constant survives a Vector3 write through _G", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 2;
    options.vectorLib = "Vector3";
    options.vectorCtor = "new";
    options.vectorType = "Vector3";
    const auto prelude = Luau::compile("", options);
    for (const std::string &source : {
             std::string{"_G.Vector3 = 5\nlocal v = vector.create(1, 2, 3)\nprint(v)"},
             std::string{R"LUA(local function key(n)
    if n == 0 then return "Vector3" end
    return key(n - 1)
end
_G[key(1)] = 5
print(vector.create(1, 2, 3)))LUA"},
         }) {
        const auto bytecode = Luau::compile(source, options);
        REQUIRE_FALSE(bytecode.empty());
        REQUIRE(bytecode[0] != '\0');
        Deserializer deserializer{};
        const auto decoded = deserializer.Deserialize(bytecode);
        REQUIRE(decoded.has_value());
        bool foundVector = false;
        for (const auto &constant : decoded->lpMainFunction->constants)
            foundVector |= constant.kType == LUA_TVECTOR;
        REQUIRE(foundVector);
        const auto output = lifting_semantics_test::DecompileVanillaOrFail(bytecode);
        INFO("source:\n" << source << "\ndecompiled:\n" << output);
        const auto captureAt = output.find("local __fissionVectorCtor = vector.create");
        REQUIRE(captureAt != std::string::npos);
        REQUIRE(captureAt < output.find("_G"));
        if (source.find("local function key") != std::string::npos)
            REQUIRE(lifting_semantics_test::Contains(output, "_G["));
        const auto original = fuzz::RunLuauTrace(bytecode, prelude);
        const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        CHECK(reconstructed.status == original.status);
        CHECK(reconstructed.trace == original.trace);
    }
}

TEST_CASE("Compiler nonfinite vector components survive source generation", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 2;
    options.vectorLib = "Vector3";
    options.vectorCtor = "new";
    options.vectorType = "Vector3";
    const auto bytecode = Luau::compile("print(vector.create(math.huge, -math.huge, math.sqrt(-1)))", options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode[0] != '\0');
    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    bool foundVector = false;
    for (const auto &constant : decoded->lpMainFunction->constants)
        foundVector |= constant.kType == LUA_TVECTOR;
    REQUIRE(foundVector);
    const auto output = lifting_semantics_test::DecompileVanillaOrFail(bytecode);
    INFO("decompiled:\n" << output);
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(bytecode, prelude);
    const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    CHECK(reconstructed.status == original.status);
    CHECK(reconstructed.trace == original.trace);
}

TEST_CASE("Inlined early return preserves the natural loop exit", "[Decompiler][CompilerAudit][Semantics]") {
    const std::string body = R"LUA(print((function()
    local x = 0
    if flag then
        while x < 1 do
            if early then return x end
            x += 1
        end
    end
    print("after short", x)
    return x
end)()))LUA";
    for (const std::string prefix : {"flag = true\n", "early = true\nflag = true\n", "flag = false\n"}) {
        const auto source = prefix + body;
        const auto output = lifting_semantics_test::DecompileOrFail(source, 2);
        INFO("decompiled:\n" << output);
        lifting_semantics_test::CheckSameTrace(source, output, 2);
    }

    std::string longBody = body;
    const auto returnAt = longBody.find("    return x\n");
    REQUIRE(returnAt != std::string::npos);
    for (int i = 0; i < 20; ++i)
        longBody.insert(returnAt, "    print(\"tail\", x)\n");
    const auto longSource = "flag = true\n" + longBody;
    const auto longOutput = lifting_semantics_test::DecompileOrFail(longSource, 2);
    INFO("decompiled long tail:\n" << longOutput);
    lifting_semantics_test::CheckSameTrace(longSource, longOutput, 2);

    std::string branchedBody = body;
    const auto branchAt = branchedBody.find("    return x\n");
    REQUIRE(branchAt != std::string::npos);
    for (int i = 0; i < 8; ++i)
        branchedBody.insert(branchAt, "    if branch" + std::to_string(i) + " then print(\"yes\", x) else print(\"no\", x) end\n");
    const auto branchedSource = "flag = true\n" + branchedBody;
    const auto branchedOutput = lifting_semantics_test::DecompileOrFail(branchedSource, 2);
    INFO("decompiled branched tail:\n" << branchedOutput);
    lifting_semantics_test::CheckSameTrace(branchedSource, branchedOutput, 2);
}

TEST_CASE("Inlined early return skips a following loop", "[Decompiler][CompilerAudit][Semantics]") {
    const std::string body = R"LUA(flag = true
print((function()
    local x = 0
    if flag then
        while x < 1 do
            if early then return x end
            x += 1
        end
    end
    local y = 0
    while y < 1 do
        y += 1
    end
    print("after", x, y)
    return x
end)()))LUA";
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 2;
    const auto prelude = Luau::compile("", options);
    for (const std::string prefix : {"", "early = true\n"}) {
        const auto source = prefix + body;
        const auto output = lifting_semantics_test::DecompileOrFail(source, 2);
        INFO("decompiled:\n" << output);
        const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
        const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(output, options), prelude);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        REQUIRE(reconstructed.status == original.status);
        CHECK(reconstructed.trace == original.trace);
    }
}

TEST_CASE("O2 shared closures retain identity after lifting", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(local function factory()
    return function() return 1 end
end
local a = factory()
local b = factory()
print(a == b, a(), b()))LUA";
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 0;
    Decompiler decompiler{};
    const auto result = decompiler.DecompileTestCode(source, static_cast<DecompilerFlags>(0), options);
    REQUIRE(result.resultCode == DecompileResult::Success);
    const auto prelude = Luau::compile("", options);
    const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
    const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
    INFO("decompiled:\n" << result.decompilationOutput);
    REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
    REQUIRE(original.trace.find("true") != std::string::npos);
    REQUIRE(reconstructed.status == original.status);
    CHECK(reconstructed.trace == original.trace);
}

TEST_CASE("O2 shared closure identity crosses conditional arms", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string body = R"LUA(local function factory()
    return function() return 1 end
end
local a
if flag then a = factory() else a = factory() end
local b = factory()
print(a == b, a(), b()))LUA";
    Luau::CompileOptions options{};
    options.optimizationLevel = 2;
    options.debugLevel = 0;
    const auto prelude = Luau::compile("", options);
    for (const std::string prefix : {"", "flag = true\n"}) {
        const auto source = prefix + body;
        Decompiler decompiler{};
        const auto result = decompiler.DecompileTestCode(source, static_cast<DecompilerFlags>(0), options);
        REQUIRE(result.resultCode == DecompileResult::Success);
        const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
        const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
        INFO("decompiled:\n" << result.decompilationOutput);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        REQUIRE(original.trace.find("true") != std::string::npos);
        REQUIRE(reconstructed.status == original.status);
        CHECK(reconstructed.trace == original.trace);
    }
}

TEST_CASE("Shared captured closures retain identity across repeated factory calls", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    const std::string source = R"LUA(input = 7
local stable = input
local function factory()
    return function() return stable end
end
local a = factory()
local b = factory()
print(a == b, a(), b()))LUA";
    for (int optLevel : {1, 2}) {
        Luau::CompileOptions options{};
        options.optimizationLevel = optLevel;
        options.debugLevel = 0;
        Decompiler decompiler{};
        const auto result = decompiler.DecompileTestCode(source, static_cast<DecompilerFlags>(0), options);
        REQUIRE(result.resultCode == DecompileResult::Success);
        const auto prelude = Luau::compile("", options);
        const auto original = fuzz::RunLuauTrace(Luau::compile(source, options), prelude);
        const auto reconstructed = fuzz::RunLuauTrace(Luau::compile(result.decompilationOutput, options), prelude);
        INFO("optimization level: " << optLevel << "\ndecompiled:\n" << result.decompilationOutput);
        REQUIRE(original.status == fuzz::SemTrace::Status::Ok);
        REQUIRE(original.trace.find("true") != std::string::npos);
        REQUIRE(reconstructed.status == original.status);
        CHECK(reconstructed.trace == original.trace);
    }
}

TEST_CASE("Compiler long alias chain snapshots an upvalue before mutation", "[Decompiler][CompilerAudit][Semantics]") {
    lifting_semantics_test::EnableLuauFFlagsOnce();
    std::string source = "local u = 1\nlocal function f()\nlocal a0 = u\n";
    for (int i = 1; i <= 65; ++i)
        source += "local a" + std::to_string(i) + " = a" + std::to_string(i - 1) + "\n";
    source += "u = 2\nreturn a65\nend\nreturn f()";
    const auto output = lifting_semantics_test::DecompileOrFail(source, 0);
    INFO("decompiled:\n" << output);
    lifting_semantics_test::CheckSameTrace(source, output, 0);
}

TEST_CASE("Compiler audit: truncated AUX word is rejected as malformed bytecode", "[Decompiler][CompilerAudit][Hostile]") {
    // GETGLOBAL is a two-slot instruction (opcode + AUX constant index); stopping after the opcode must
    // be rejected by the lifter instead of escaping as std::out_of_range.
    const std::string bytecode = SingleFunctionBytecode({static_cast<uint32_t>(LOP_GETGLOBAL) | (0u << 8)});
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::FissionDebugNotes);
    CHECK(result.resultCode == DecompileResult::FailedToDeserialize);
    CHECK(result.debugNotes.find("missing its AUX word") != std::string::npos);
}

TEST_CASE("Compiler audit: global name constant outside the pool is rejected without reading it", "[Decompiler][CompilerAudit][Hostile]") {
    // libFuzzer find: the rejection message read the out-of-range constant it was rejecting.
    for (const auto op : {LOP_GETGLOBAL, LOP_SETGLOBAL}) {
        const std::vector<uint32_t> instructions = {
            static_cast<uint32_t>(op),
            0x7fffffffu,
            static_cast<uint32_t>(LOP_RETURN) | (1u << 16),
        };
        Decompiler decompiler{};
        const auto result = decompiler.DecompileVanillaBytecode(SingleFunctionBytecode(instructions), DecompilerFlags::FissionDebugNotes);
        CHECK(result.resultCode == DecompileResult::FailedToDeserialize);
        CHECK(result.debugNotes.find("global name K2147483647") != std::string::npos);
    }
}

TEST_CASE("Compiler audit: GETIMPORT with an empty AUX path is rejected instead of desynchronising", "[Decompiler][CompilerAudit][Hostile]") {
    // getImportId encodes a path length of 1..3 in the top two bits and luaV_getimport asserts count > 0.
    // A zero count used to skip the padding NOP, so the lifted stream was one slot shorter than the raw
    // stream and every following instructionIndex was shifted.
    const std::vector<uint32_t> instructions = {
        static_cast<uint32_t>(LOP_GETIMPORT) | (0u << 8) | (0u << 16),
        0u, // AUX: empty import path
        static_cast<uint32_t>(LOP_RETURN) | (2u << 16),
    };
    const std::string bytecode = SingleFunctionBytecode(instructions);
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::FissionDebugNotes);
    CHECK(result.resultCode == DecompileResult::FailedToDeserialize);
    CHECK(result.debugNotes.find("GETIMPORT AUX encodes an empty import path") != std::string::npos);
}

TEST_CASE("Compiler audit: long single-use call chain stays within the native stack", "[Decompiler][CompilerAudit][StackDepth]") {
    // O0 keeps one SSA version per assignment, so each statement's call is the sole consumer of the
    // previous one. ShouldInline used to evaluate that chain recursively, one frame per statement; a
    // long straight-line spill block (SHA-style integer code) then overflowed the caller's stack.
    std::string source = "local function add(a, b) return a + b end\n"
                         "local function body()\n"
                         "    local a, b, c, d = 1, 2, 3, 4\n";
    const char *vars[] = {"a", "b", "c", "d"};
    for (int i = 0; i < 320; ++i) {
        const char *value = vars[i % 4];
        const char *next = vars[(i + 1) % 4];
        const char *third = vars[(i + 2) % 4];
        const char *fourth = vars[(i + 3) % 4];
        source += std::string("    ") + value + " = add(add(add(add(" + value + ", " + next + "), " + third + "), add(" + fourth + ", " + value + ")), 7)\n";
    }
    source += "    return a, b, c, d\nend\nprint(body())\n";

    const auto out = lifting_semantics_test::DecompileOrFail(source, 0, static_cast<DecompilerFlags>(0), 1);
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    lifting_semantics_test::CheckSameTrace(source, out, 0);
}

TEST_CASE("Compiler audit: wide table population plans in one pass", "[Decompiler][CompilerAudit][TablePlan]") {
    // O0 emits one store per field. The iterative ShouldInline resolver originally restarted the table
    // plan for every unresolved store decision, rescanning the constructor each time; a few thousand
    // stores took minutes. The plan now declares its whole window as one batch.
    std::string source = "local function build()\n"
                         "    local t = {}\n";
    constexpr int kStores = 2000;
    for (int i = 0; i < kStores; ++i)
        source += "    t[" + std::to_string(i) + "] = " + std::to_string(i % 7 + 1) + "\n";
    source += "    return #t, t[0], t[" + std::to_string(kStores - 1) + "]\nend\nprint(build())\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 0, static_cast<DecompilerFlags>(0), 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    // the pre-batch worklist took over a minute here in a debug build; keep generous headroom for CI
    CHECK(elapsed < 10.0);
    lifting_semantics_test::CheckSameTrace(source, out, 0);
}

TEST_CASE("Compiler audit: known loop cleanup stays linear under deep loop nesting", "[Decompiler][CompilerAudit][KnownLoopCleaner]") {
    // Loop-removal liveness re-walked every loop body to its fixpoint inside each walk of the enclosing loop, so the
    // cost grew as 3^depth: fourteen nested loops around a removable counted loop ran past a minute.
    std::string source = "local function run(t)\n    local acc = 0\n    for i = 1, 3 do\n        acc = acc + i\n    end\n";
    constexpr int kDepth = 14;
    std::string indent = "    ";
    for (int depth = 0; depth < kDepth; ++depth) {
        source += indent + "for _, v" + std::to_string(depth) + " in pairs(" + (depth == 0 ? std::string("t") : "v" + std::to_string(depth - 1)) + ") do\n";
        indent += "    ";
        source += indent + "if v" + std::to_string(depth) + " == " + std::to_string(depth) + " then acc = acc + " + std::to_string(depth) + " end\n";
    }
    source += indent + "print(acc)\n";
    for (int depth = 0; depth < kDepth; ++depth) {
        indent.resize(indent.size() - 4);
        source += indent + "end\n";
    }
    source += "    return acc\nend\nprint(run({}))\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, DecompilerFlags::RerollLoops, 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    CHECK(elapsed < 10.0);
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: deep pruning stays linear over a long chain of tests on one value", "[Decompiler][CompilerAudit][DeadArmPruner]") {
    // each test asked whether its local was declared again by counting the declarations of the whole block anew, so a
    // block of n tests ran n^2 scans
    std::string source = "local function run(t)\n";
    for (int local = 0; local < 180; ++local)
        source += "    local l" + std::to_string(local) + " = 0\n";
    source += "    local i = 0\n    while i < #t do\n        i += 1\n        local v = t[i]\n";
    constexpr int kTests = 2000;
    for (int test = 0; test < kTests; ++test)
        source += "        if v == " + std::to_string(test) + " then\n            print(" + std::to_string(test) + ")\n        end\n";
    for (int test = 0; test < kTests; ++test)
        source += "        if v == " + std::to_string(test) + " then\n            l" + std::to_string(test % 180) + " = v + " + std::to_string(test) + "\n        end\n";
    source += "    end\n    return l0 + l7 + l14 + l179\nend\nprint(run({1, 5, 9, 33, 200, 1999}))\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, DecompilerFlags::OptimizeIR, 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    CHECK(elapsed < 8.0);
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: deep pruning stays linear over a long run of stores that read each other", "[Decompiler][CompilerAudit][DeadArmPruner]") {
    // each read worked its local's whole history out again, and so did every read inside that history
    const std::string head = GENERATE("if p then", "for i = 1, s do", "do");
    std::string source = "local function f(p, s)\nlocal a, b, c = s, s + 1, 0\n" + head + "\n";
    for (int store = 0; store < 1500; ++store)
        source += store % 3 == 0   ? std::format("c = c ~= {} and c or c + 1\n", store)
                  : store % 3 == 1 ? std::format("a, b = b, a + {}\n", store)
                                   : std::format("c = (c * 5 + a - b) % {}\n", store);
    source += "end\nreturn a, b, c\nend\nprint(f(true, 3))\nprint(f(false, 2))\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, DecompilerFlags::OptimizeIR, 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    CHECK(elapsed < 8.0);
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: a table changed since it was made empty is not taken for empty", "[Decompiler][CompilerAudit][DeadArmPruner]") {
    // `list` is made after `x`, so what is known of it starts from a point where `x` was still empty
    const auto [change, stays] = GENERATE(table<std::string, bool>({
        {"for i = 1, n do\nif i % 2 == 0 then\nx[#x + 1] = i\nend\nend", true},
        {"while n > #x do\ntable.insert(x, n)\nend", true},
        {"local same = x\nsame[1] = n", true},
        {"if n > 1 then\nx = { n }\nend", true},
        {"local function add(v)\nx[#x + 1] = v\nend\nadd(n)", true},
        {"print(#x)", false},
    }));
    const std::string source = "local function f(n)\nlocal x = {}\nlocal list = {}\n" + change +
                               "\nif #x > 0 then\nlist[#list + 1] = x\nend\nfor i = 1, #list do\nprint(i, #list[i], list[i][1])\nend\nreturn #list\nend\n"
                               "print(f(1))\nprint(f(4))\n";
    INFO(source);
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, DecompilerFlags::OptimizeIR, 1);
    INFO(out);
    if (stays)
        CHECK(out.contains("for "));
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: lifting a long run of blocks that reuse dead locals' registers stays linear", "[Decompiler][CompilerAudit][ASTLifter]") {
    // each write into a reused register climbed the post-dominator chain of every older value, a chain as long as the loop
    std::string source = "local function run(t)\n";
    constexpr int kLocals = 120;
    for (int local = 0; local < kLocals; ++local)
        source += "    local x" + std::to_string(local) + " = 0\n";
    source += "    local i = 0\n    while i < #t do\n        i += 1\n        local v = t[i]\n";
    for (int test = 0; test < 3000; ++test) {
        const auto own = std::to_string(test % kLocals), next = std::to_string((test + 1) % kLocals);
        source += "        if v == " + std::to_string(test) + " then\n            local x" + own + " = v + " + std::to_string(test) + "\n            print(x" + own +
                  ")\n            x" + next + " = " + std::to_string(test) + "\n        end\n";
    }
    source += "    end\n    return i + x0 + x7\nend\nprint(run({1, 5, 9, 33, 200, 1999}))\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, static_cast<DecompilerFlags>(0), 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    CHECK(elapsed < 5.0);
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: a long table constructor lifts linearly", "[Decompiler][CompilerAudit][ASTLifter]") {
    // every SETLIST searched back for its table's opener and every entry re-checked its constructor membership, n^2 over the entries
    std::string source = "local function run(a)\n    local t = {\n";
    for (int entry = 0; entry < 24000; ++entry)
        source += entry % 2 ? "        k" + std::to_string(entry) + " = a + " + std::to_string(entry) + ",\n" : "        " + std::to_string(entry % 997) + ",\n";
    source += "    }\n    return t.k1, t.k23999, #t\nend\nprint(run(3))\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, static_cast<DecompilerFlags>(0), 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    CHECK(elapsed < 4.0);
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: known loop cleanup stays linear over a long run of small loops", "[Decompiler][CompilerAudit][KnownLoopCleaner]") {
    // each removed loop cleared the whole liveness cache, so every later loop re-derived liveness for the function
    std::string source = "local function run(a)\n    local acc = 0\n";
    for (int loop = 0; loop < 600; ++loop) {
        const auto index = std::to_string(loop);
        if (loop % 3 == 0)
            source += "    for j = 1, " + std::to_string(loop % 4 + 1) + " do\n        if (acc + j) % 7 == 0 then break end\n        acc = (acc + j * " + index +
                      ") % 65521\n    end\n";
        else if (loop % 3 == 1)
            source += "    do\n        local k = 0\n        while k < 3 do\n            k += 1\n            if k == 2 then continue end\n            acc = (acc + k) % 65521\n"
                      "        end\n    end\n";
        else
            source += "    do\n        local r = 0\n        repeat\n            r += 1\n            acc = (acc + r + " + index + ") % 65521\n        until r > 2\n    end\n";
    }
    source += "    return acc\nend\nprint(run(3))\n";

    const auto start = std::chrono::steady_clock::now();
    const auto out = lifting_semantics_test::DecompileOrFail(source, 1, DecompilerFlags::RerollLoops, 1);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    REQUIRE(lifting_semantics_test::CompilesOk(out));
    CHECK(elapsed < 2.5);
    lifting_semantics_test::CheckSameTrace(source, out, 1);
}

TEST_CASE("Compiler audit: closures capturing one changing local lift linearly", "[Decompiler][CompilerAudit][ASTLifter]") {
    // every by-reference capture worked out the whole cell again and re-recorded each of its versions, closures x writes
    std::string source = "local function run(a)\n    local x = 0\n    local t = {}\n";
    for (int closure = 0; closure < 3000; ++closure)
        source += std::format("    if a > {0} then x = x + {0} end\n    t[{1}] = function() return x end\n", closure, closure + 1);
    source += "    return t, x\nend\nlocal t, x = run(700)\nprint(x, t[1](), t[3000]())\n";

    for (const int debug : {1, 2}) {
        const auto start = std::chrono::steady_clock::now();
        const auto out = lifting_semantics_test::DecompileOrFail(source, 1, static_cast<DecompilerFlags>(0), debug);
        const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        REQUIRE(lifting_semantics_test::CompilesOk(out));
        CHECK(elapsed < 3.0);
        lifting_semantics_test::CheckSameTrace(source, out, 1);
    }
}

TEST_CASE("Compiler audit: long runs of tests and fused temporaries in one block lift linearly", "[Decompiler][CompilerAudit][ASTLifter]") {
    // a loopless function found its loop headers again per threaded jump, a read-only parameter was searched for back to the block
    // start per test, each fusion walked every temporary fused before it and each write scanned every merge of its register
    std::string tests = "local function run(a)\n    local s = 0\n";
    for (int test = 0; test < 12000; ++test)
        tests += std::format("    if a == {} then s = s + 1 else s = s - 1 end\n", test);
    tests += "    return s\nend\nprint(run(3), run(-1))\n";
    std::string values = "local function run(a, b, c)\n    local t = {}\n";
    for (int value = 0; value < 12000; ++value)
        values += std::format("    t[{}] = (a > {} and b) or c\n", value, value % 9);
    values += "    return t\nend\nlocal t = run(3, 4, 5)\nprint(#t, t[1], t[8])\n";

    for (const auto &source : {tests, values})
        for (const int debug : {1, 2}) {
            const auto start = std::chrono::steady_clock::now();
            const auto out = lifting_semantics_test::DecompileOrFail(source, 1, static_cast<DecompilerFlags>(0), debug);
            const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
            REQUIRE(lifting_semantics_test::CompilesOk(out));
            CHECK(elapsed < 15.0);
            lifting_semantics_test::CheckSameTrace(source, out, 1);
        }
}

TEST_CASE("Compiler audit: a long run of loops lifts linearly", "[Decompiler][CompilerAudit][LoopStrideFolder][ControlFlowAnalyzer]") {
    // every `#t` bound searched the whole function for uses of t, and every loop exit was followed to the end of the function
    std::string measured = "local function run(a, b, c)\n", tested = "local function run(a, b, c)\n";
    for (int loop = 0; loop < 6000; ++loop) {
        measured += std::format("    for i = 1, #a do local v = a[i]; if v > {} then b[v] = c(v) end end\n", loop);
        tested += std::format("    repeat local v = c(a, {0}) b[{0}] = v until v ~= nil\n", loop);
    }
    const std::string tail = "end\nlocal seen = {}\nrun({3, 1, 2}, seen, function(v) return v ~= 2 and 1 or 0 end)\nprint(seen[1], seen[2], seen[3])\n";

    for (const auto &source : {measured + tail, tested + tail}) {
        const auto start = std::chrono::steady_clock::now();
        const auto out = lifting_semantics_test::DecompileOrFail(source, 1, static_cast<DecompilerFlags>(0), 1);
        const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        REQUIRE(lifting_semantics_test::CompilesOk(out));
        CHECK(elapsed < 6.0);
        lifting_semantics_test::CheckSameTrace(source, out, 1);
    }
}

TEST_CASE("Compiler audit: a variable declared ahead of its arms keeps them as statements", "[Decompiler][CompilerAudit][ASTLifter]") {
    using lifting_semantics_test::CountOccurrences;
    const std::string bare = R"(
local function label(kind)
    local text
    if kind == "a" then
        text = "one"
    elseif kind == "b" then
        text = "two"
    else
        text = "other"
    end
    return text .. "s", text
end
print(label("a"), label("b"), label("c"))
)";
    const std::string valued = R"(
local function chance(tier)
    local percent = 0
    if tier then
        percent = 70
    else
        percent = 10
    end
    return percent * 2, percent
end
print(chance(true), chance(false))
)";
    const std::string looped = R"(
local function sorted(list)
    local swapped = false
    repeat
        swapped = false
        for i = 2, #list do
            if list[i] < list[i - 1] then
                list[i], list[i - 1] = list[i - 1], list[i]
                swapped = true
            end
        end
    until not swapped
    return list
end
print(table.concat(sorted({ 3, 1, 2 }), ","))
)";
    // one value from the start: no first value is loaded ahead of the test
    const std::string chosen = R"(
local function label(kind)
    local text = kind == "a" and "one" or kind == "b" and "two" or "other"
    return text .. "s", text
end
local function chance(tier)
    local percent = tier and 70 or 10
    return percent * 2, percent
end
print(label("a"), label("b"), label("c"), chance(true), chance(false))
)";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments;
    for (const int optimization : {1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto output = [&](const std::string &source) {
                auto out = lifting_semantics_test::DecompileOrFail(source, optimization, flags, debug);
                lifting_semantics_test::CheckSameTrace(source, out, optimization);
                return out;
            };
            const auto first = output(bare), second = output(valued), third = output(looped), fourth = output(chosen);
            INFO("O" << optimization << " g" << debug << "\n" << first << second << third << fourth);
            CHECK(CountOccurrences(first, " and ") + CountOccurrences(first, "if ") - CountOccurrences(first, "elseif ") == 1);
            CHECK(CountOccurrences(first, "elseif") == 1);
            CHECK(CountOccurrences(second, " = 0") >= 1);
            CHECK(CountOccurrences(second, " = 70") >= 1);
            CHECK(CountOccurrences(third, "= false") == 2);
            CHECK(CountOccurrences(third, "local ") == 2);
            CHECK(CountOccurrences(fourth, "local v") == 0);
            CHECK(CountOccurrences(fourth, "\n    end") == 0);
        }
}

TEST_CASE("Compiler audit: copies of one line roll into a loop, lines written apart do not", "[Decompiler][CompilerAudit][LoopReroller]") {
    using lifting_semantics_test::CountOccurrences;
    const std::string rolled = R"(
local function show(...) print(...) end
for i = 1, 4 do
    print("same")
end
for i = 1, 5 do
    show("square", i * i)
end
local t = { n = 0 }
for _ = 1, 3 do
    t.n += 2
    print(t.n)
end
)";
    const std::string apart = R"(
local function ping() print("p") end
print("same")
print("same")
print("same")
print("same")
ping()
ping()
ping()
print(1)
print(4)
print(9)
)";
    for (const int debug : {1, 2}) {
        const auto flags = DecompilerFlags::RerollLoops | DecompilerFlags::RecoverInline | DecompilerFlags::OmitFissionComments;
        const auto loops = lifting_semantics_test::DecompileOrFail(rolled, 2, flags, debug);
        const auto lines = lifting_semantics_test::DecompileOrFail(apart, 2, flags, debug);
        INFO(loops << "\n" << lines);
        lifting_semantics_test::CheckSameTrace(rolled, loops, 2);
        lifting_semantics_test::CheckSameTrace(apart, lines, 2);
        CHECK(CountOccurrences(loops, "for ") == 3);
        CHECK(CountOccurrences(loops, "print(\"same\")") == 1);
        CHECK(CountOccurrences(lines, "for ") == 0);
        CHECK(CountOccurrences(lines, "print(\"same\")") == 4);
    }
}

TEST_CASE("Compiler audit: two statements on one line are a loop's copies only where their numbers follow plainly", "[Decompiler][CompilerAudit][LoopReroller]") {
    using lifting_semantics_test::CountOccurrences;
    const auto flags = DecompilerFlags::RerollLoops | DecompilerFlags::RecoverInline | DecompilerFlags::OmitFissionComments;
    const std::string apart = "local t = {}\nt[39] = 91 t[40] = 79\nprint(1, 4) print(2, 9)\nreturn t[40]";
    const std::string rolled = "local t = {}\nfor i = 3, 4 do t[i] = i * 10 end\nfor i = 1, 2 do print(i, i + 3) end\nreturn t[4]";
    const auto lines = lifting_semantics_test::DecompileOrFail(apart, 2, flags, 1);
    const auto loops = lifting_semantics_test::DecompileOrFail(rolled, 2, flags, 1);
    INFO(lines << "\n" << loops);
    lifting_semantics_test::CheckSameTrace(apart, lines, 2);
    lifting_semantics_test::CheckSameTrace(rolled, loops, 2);
    CHECK(CountOccurrences(lines, "for ") == 0);
    CHECK(CountOccurrences(loops, "for ") == 2);
}

TEST_CASE("Compiler audit: a preset on a line of its own stays a statement, a chain over lines stays one value", "[Decompiler][CompilerAudit][ShortCircuit]") {
    using lifting_semantics_test::CountOccurrences;
    const std::string apart = R"(
local function wide(x, y)
    local found = false
    if x > 1 then
        found = y > 2
    end
    local fine = true
    if x > 2 then
        fine = not (y == 1 and x ~= 3)
    end
    return found, fine, x
end
for x = 0, 4 do print(wide(x, 1), wide(x, 3)) end
)";
    const std::string chained = R"(
local function wide(x, y, t)
    local found = x > 1
        and y > 2
        and not (y == 5 and x == 3)
        and t.a ~= nil
    local fine = x <= 2 or t.b
        or t.c
        or y == 1
        or x == 4
    return found, fine, x
end
for x = 0, 4 do print(wide(x, 1, { a = 1 }), wide(x, 5, { a = 2 }), wide(x, 3, { b = 1 }), wide(x, 3, { c = 2 })) end
)";
    const auto flags = DecompilerFlags::AutoNameVariables | DecompilerFlags::OmitFissionComments;
    for (const int optimization : {0, 1})
        for (const int debug : {0, 1, 2}) {
            const auto statements = lifting_semantics_test::DecompileOrFail(apart, optimization, flags, debug);
            const auto values = lifting_semantics_test::DecompileOrFail(chained, optimization, flags, debug);
            INFO("O" << optimization << " g" << debug << "\n" << statements << "\n" << values);
            lifting_semantics_test::CheckSameTrace(apart, statements, optimization);
            lifting_semantics_test::CheckSameTrace(chained, values, optimization);
            if (debug > 0)
                CHECK(CountOccurrences(statements, "    if ") == 2);
            CHECK(CountOccurrences(values, "if ") == 0);
        }
}

TEST_CASE("Compiler audit: a constructor with several numbered fields to a line stays one, an unrolled loop rolls back", "[Decompiler][CompilerAudit][Tables]") {
    using lifting_semantics_test::CountOccurrences;
    const std::string source = R"(
local kit = {}
kit.steps = {
    [1] = "open", [2] = "close", [3] = "lock", [4] = "bar",
    [5] = "guard", [6] = "leave", [7] = "return",
}
kit.sizes = {
    [1] = 4, [2] = 7, [3] = 2,
    [4] = 11, [5] = 3,
}
print(#kit.steps, #kit.sizes, table.concat(kit.steps, " "), table.concat(kit.sizes, " "))
)";
    const std::string loop = R"(
local squares = {}
for i = 1, 6 do
    squares[i] = i * i
end
print(#squares, table.concat(squares, " "))
)";
    for (const int optimization : {1, 2})
        for (const int debug : {0, 1, 2}) {
            const auto flags = DecompilerFlags::RerollLoops | DecompilerFlags::OmitFissionComments;
            const auto out = lifting_semantics_test::DecompileOrFail(source, optimization, flags, debug);
            const auto rolled = lifting_semantics_test::DecompileOrFail(loop, optimization, flags, debug);
            INFO("O" << optimization << " g" << debug << "\n" << out << "\n" << rolled);
            lifting_semantics_test::CheckSameTrace(source, out, optimization);
            lifting_semantics_test::CheckSameTrace(loop, rolled, optimization);
            CHECK(CountOccurrences(out, "[1] = ") == 2);
            CHECK(CountOccurrences(out, "{}") == 1);
            if (debug > 0)
                CHECK(CountOccurrences(rolled, "for ") == 1);
        }
}

TEST_CASE("Compiler audit: nesting has no limit and stays linear", "[Decompiler][CompilerAudit][ASTLifter]") {
    // each function reads a variable the ones around it change after making it
    std::string functions, tails;
    for (int depth = 0; depth < 120; ++depth) {
        functions += std::format("local v{0} = {0}\nlocal function f{0}()\n", depth);
        tails = std::format("return v{0}{1}\nend\nv{0} = v{0} + 1\n", depth, depth < 119 ? std::format(" + f{}()", depth + 1) : "") + tails;
    }
    const std::string closures = functions + tails + "print(f0(), v0)\n";
    // `a and (b or (a and (...)))`
    std::string condition = "a";
    for (int depth = 0; depth < 300; ++depth)
        condition = std::format("{} {} ({})", depth % 3 ? "a" : "b", depth % 2 ? "or" : "and", condition);
    const std::string tests = "local function run(a, b)\nlocal x = " + condition + "\nif " + condition + " then x = not x end\nreturn x\nend\n" +
                              "print(run(true, false), run(false, true), run(nil, 1), run(1, nil))\n";
    for (const auto &source : {closures, tests})
        for (const int debug : {0, 2}) {
            const auto start = std::chrono::steady_clock::now();
            const auto out = lifting_semantics_test::DecompileOrFail(source, 1, static_cast<DecompilerFlags>(0), debug);
            const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
            REQUIRE(lifting_semantics_test::CompilesOk(out));
            CHECK(elapsed < 6.0);
            lifting_semantics_test::CheckSameTrace(source, out, 1);
        }
}

TEST_CASE("Semantic oracle: prelude output does not mask an equal subject error", "[Decompiler][CompilerAudit][Semantics]") {
    // Prelude prints are harness setup, not subject behavior. They must not make two identical
    // subject errors look like a judged execution.
    const std::string prelude = Luau::compile("print('prelude')");
    const std::string subject = Luau::compile("error('boom')");
    const auto verdict = fuzz::CompareSemantics(subject, subject, {prelude});
    CHECK(verdict.kind == fuzz::SemVerdict::Kind::Unrunnable);
}
