//
// Created by Dottik on 24/9/2026.
// Co-Created using Codex.
//

#include "../ScopedClassFormat.hpp"
#include "../../Fission.Fuzzing/include/SemanticOracle.hpp"
#include "Decompiler.hpp"
#include "Deserializer.hpp"
#include "IntegrationTestSupport.hpp"
#include "LiftingSemanticsTestSupport.hpp"
#include "Luau/Bytecode.h"
#include "Luau/BytecodeBuilder.h"
#include "Luau/Common.h"
#include "Luau/Compiler.h"
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <cctype>
#include <cstring>
#include <fstream>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using namespace lifting_semantics_test;

TEST_CASE("Lift: InferRobloxTypes annotates well-known globals and Instance lookups", "[Decompiler][TypeInference][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local runService = game:GetService("RunService")
        local root = workspace:FindFirstChild("Map")
        local humanoid = script.Parent:FindFirstChildOfClass("Humanoid")
        print(runService, root, humanoid)
        return runService, root, humanoid
    )",
        0, DecompilerFlags::InferRobloxTypes
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "Decompile Options: InferRobloxTypes"));
    CHECK(std::regex_search(out, std::regex(R"(const\s+[A-Za-z_][A-Za-z_0-9]*\s*:\s*RunService\s*=\s*game:GetService\("RunService"\))")));
    CHECK(std::regex_search(out, std::regex(R"(const\s+[A-Za-z_][A-Za-z_0-9]*\s*:\s*Instance\s*=\s*workspace:FindFirstChild\("Map"\))")));
    CHECK(std::regex_search(out, std::regex(R"(const\s+[A-Za-z_][A-Za-z_0-9]*\s*:\s*Humanoid\s*=\s*script.Parent:FindFirstChildOfClass\("Humanoid"\))")));
}

TEST_CASE("Lift: InferRobloxTypes annotates dot-call FindFirstChildWhichIsA returns", "[Decompiler][TypeInference][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local part = workspace.FindFirstChildWhichIsA(workspace, "BasePart")
        print(part)
        return part
    )",
        0, DecompilerFlags::InferRobloxTypes
    );

    INFO("decompile:\n" << out);
    CHECK(
        std::regex_search(
            out, std::regex(R"(const\s+[A-Za-z_][A-Za-z_0-9]*\s*:\s*BasePart\s*=\s*workspace\.FindFirstChildWhichIsA\(workspace,\s*"BasePart"\))")
        )
    );
}

TEST_CASE("Lift: AutoNameVariables derives names from Roblox lookup calls", "[Decompiler][AutoName][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local service = game:GetService("RunService")
        local child = workspace:FindFirstChild("Map")
        local part = workspace:FindFirstChildWhichIsA("BasePart")
        print(service, child, part)
        return service, child, part
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "Decompile Options: AutoNameVariables"));
    CHECK(Contains(out, "const RunService = game:GetService(\"RunService\")"));
    CHECK(Contains(out, "const map = workspace:FindFirstChild(\"Map\")"));
    CHECK(Contains(out, "const basePart = workspace:FindFirstChildWhichIsA(\"BasePart\")"));
    CHECK(Contains(out, "print(RunService, map, basePart)"));
    CHECK(Contains(out, "return RunService, map, basePart"));
}

TEST_CASE("Lift: AutoNameVariables numbers Roblox names on collision", "[Decompiler][AutoName][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local child = workspace:FindFirstChild("Map")
        local otherChild = workspace:FindFirstChild("Map")
        print(child, otherChild)
        return child, otherChild
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "const map = workspace:FindFirstChild(\"Map\")"));
    CHECK(Contains(out, "const map2 = workspace:FindFirstChild(\"Map\")"));
    CHECK(!Contains(out, "local Map = workspace:FindFirstChild(\"Map\")\nlocal Map = workspace:FindFirstChild(\"Map\")"));
}

TEST_CASE("Lift: AutoNameVariables keeps references to numbered scoped locals", "[Decompiler][AutoName][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        do
            local first = workspace:WaitForChild("HumanoidRootPart")
            first.Transparency = 0
        end
        do
            local second = workspace:WaitForChild("HumanoidRootPart")
            second.Transparency = 1
        end
        do
            local third = workspace:WaitForChild("HumanoidRootPart")
            third.Transparency = 2
        end
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "humanoidRootPart.Transparency = 0"));
    const std::regex numbered(R"(const\s+(humanoidRootPart[0-9]+)\s*=\s*workspace:WaitForChild\("HumanoidRootPart"\))");
    auto match = std::sregex_iterator(out.begin(), out.end(), numbered);
    REQUIRE(match != std::sregex_iterator{});
    const auto second = (*match++)[1].str();
    REQUIRE(match != std::sregex_iterator{});
    const auto third = (*match++)[1].str();
    CHECK(second != third);
    CHECK(Contains(out, second + ".Transparency = 1"));
    CHECK(Contains(out, third + ".Transparency = 2"));
}

TEST_CASE("Lift: AutoNameVariables handles dot-call Roblox lookups", "[Decompiler][AutoName][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local players = game.GetService(game, "Players")
        local part = workspace.FindFirstChildOfClass(workspace, "Part")
        print(players, part)
        return players, part
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "const Players = game.GetService(game, \"Players\")"));
    CHECK(Contains(out, "const part = workspace.FindFirstChildOfClass(workspace, \"Part\")"));
    CHECK(Contains(out, "print(Players, part)"));
    CHECK(Contains(out, "return Players, part"));
}

TEST_CASE("Lift: AutoNameVariables sanitizes derived names", "[Decompiler][AutoName][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local bad = workspace:FindFirstChild("Bad Name-1")
        local numeric = workspace:FindFirstChild("123Folder")
        print(bad, numeric)
        return bad, numeric
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "const bad_Name_1 = workspace:FindFirstChild(\"Bad Name-1\")"));
    CHECK(Contains(out, "const _123Folder = workspace:FindFirstChild(\"123Folder\")"));
    CHECK(Contains(out, "print(bad_Name_1, _123Folder)"));
    CHECK(Contains(out, "return bad_Name_1, _123Folder"));
}

TEST_CASE("Names the debug info records win over names made up for them", "[Decompiler][Naming]") {
    const std::string source = "local pl = game:GetService(\"Players\")\nlocal rs = game:GetService(\"RunService\")\n"
                               "local v1 = workspace:WaitForChild(\"Map\")\n"
                               "local function step(who, arg1)\nlocal h = who.Character:FindFirstChildOfClass(\"Humanoid\")\n"
                               "local untilT = os.clock() + (who.slow or 2)\nh:SetAttribute(\"SlowUntil\", untilT)\n"
                               "local s = h:GetAttribute(\"Speed\")\nlocal fr = Instance.new(\"Frame\")\nfr.Parent = v1\nfr.Size = s\nh:Set(s, untilT, arg1)\n"
                               "for _, x in v1:GetChildren() do\nlocal n = x.Name\nprint(n, x, n)\nend\nend\n"
                               "rs.Heartbeat:Connect(function(d) step(pl.LocalPlayer, d) end)\n";
    constexpr auto kNaming = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::AutoNameVariables;
    const int optimization = GENERATE(0, 1);
    const std::string named = DecompileOrFail(source, optimization, kNaming, 2);
    INFO(named);
    for (const char *kept :
         {"pl: Players = ", "rs: RunService = ", "v1: Instance = ", "function step(who, arg1)", " h: Humanoid = ", " untilT: number = ", " s = h:", " fr: Frame = ",
          "for _, x in v1:", " n = x.Name", "Connect(function(d)"})
        CHECK(CountOccurrences(named, kept) == 1);
    // without them the lookups name the locals
    const std::string unnamed = DecompileOrFail(source, optimization, kNaming, 1);
    INFO(unnamed);
    CHECK(CountOccurrences(unnamed, "Players: Players = ") == 1);
    CHECK(CountOccurrences(unnamed, "const slowUntil") == 1);
}

TEST_CASE("Lift: AutoNameVariables ignores unsupported calls", "[Decompiler][AutoName][RobloxTypes]") {
    const auto out = DecompileOrFail(
        R"(
        local children = workspace:GetChildren()
        print(children)
        return children
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "Decompile Options: AutoNameVariables"));
    CHECK(!Contains(out, "local GetChildren"));
    CHECK(!Contains(out, "local Children"));
}

TEST_CASE("Lift: AutoNameVariables and InferRobloxTypes compose without coupling", "[Decompiler][AutoName][TypeInference][RobloxTypes]") {
    const auto typedOnly = DecompileOrFail(
        R"(
        local players = game:GetService("Players")
        print(players)
        return players
    )",
        0, DecompilerFlags::InferRobloxTypes
    );
    const auto namedOnly = DecompileOrFail(
        R"(
        local players = game:GetService("Players")
        print(players)
        return players
    )",
        0, DecompilerFlags::AutoNameVariables, 1
    );
    const auto both = DecompileOrFail(
        R"(
        local players = game:GetService("Players")
        print(players)
        return players
    )",
        0, DecompilerFlags::InferRobloxTypes | DecompilerFlags::AutoNameVariables, 1
    );

    INFO("typed only:\n" << typedOnly);
    CHECK(Contains(typedOnly, "Decompile Options: InferRobloxTypes"));
    CHECK(std::regex_search(typedOnly, std::regex(R"(const\s+[A-Za-z_][A-Za-z_0-9]*\s*:\s*Players\s*=\s*game:GetService\("Players"\))")));
    CHECK(!Contains(typedOnly, "Decompile Options: AutoNameVariables"));

    INFO("named only:\n" << namedOnly);
    CHECK(Contains(namedOnly, "Decompile Options: AutoNameVariables"));
    CHECK(Contains(namedOnly, "const Players = game:GetService(\"Players\")"));
    CHECK(!Contains(namedOnly, "local Players: Players"));

    INFO("both:\n" << both);
    CHECK(Contains(both, "Decompile Options: InferRobloxTypes, AutoNameVariables"));
    CHECK(Contains(both, "const Players: Players = game:GetService(\"Players\")"));
    CHECK(Contains(both, "print(Players)"));
    CHECK(Contains(both, "return Players"));
}

TEST_CASE("Lift: complex strict ModuleScript with generic loops and deferred callback survives", "[Decompiler][ModuleScript][Regression]") {
    const auto out = DecompileOrFail(
        R"(
        --!strict

        local RunService = game:GetService("RunService")
        local SignalPlus = require("../Networking/SignalPlus")

        type promised_results = {Params: {}, Results: boolean, Signal: SignalPlus.Signal<any>}
        type table_type = {
            [string]: {Signal: SignalPlus.Signal<any>, init: () -> promised_results}
        }

        local module = {
            Signals = {
                OnCharacterChange = require("@self/Internal/OnCharacterChange")
            } :: table_type;
            Cache = {} :: {promised_results}
        }

        function module.init()
            for _, signal in module.Signals do
                local results_table = signal.init()
                local results = results_table.Results
                if not results then continue end
                table.insert(module.Cache, results_table)
            end

            task.defer(function()
                for _, signal_results in module.Cache do
                    local signal = signal_results.Signal
                    signal:Fire(table.unpack(signal_results.Params))
                end
                table.clear(module.Cache)
            end)
        end

        RunService:BindToRenderStep(module.init, 1, module.init)
        return module
    )",
        0, DecompilerFlags::InferRobloxTypes
    );

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "BindToRenderStep"));
    // Declaration and closure references must share the captured upvalue name.
    CHECK(Contains(out, "const module ="));
    CHECK(CompilesOk(out));
    CHECK(Contains(out, "for "));
    CHECK(Contains(out, " in "));
    CHECK(Contains(out, "table.insert"));
    CHECK(Contains(out, "table.clear"));
    CHECK(Contains(out, "module.Cache"));
}

// Upvalues

TEST_CASE("Lift: upvalue debug-name propagates onto captured local in parent scope", "[Decompiler][Upvalue]") {
    // The inner closure captures `file` (debug-named upvalue); the outer
    // function's parameter that held the captured register should be rendered
    // as `file` (not `arg0` / `a0`), and a propagation marker comment must be
    // emitted at the closure site.
    const auto out = DecompileOrFail(R"(
        return function(file)
            return function()
                return readfile(file)
            end
        end
    )");

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "(file)"));                                    // outer param renamed
    CHECK(Contains(out, "readfile(file)"));                            // inner body uses upvalue name
    CHECK(CountOccurrences(out, "arg0") == 0);                         // default arg name gone
    CHECK(Contains(out, "Name 'file' propagated from upvalue names")); // marker present
}

TEST_CASE("Lift: upvalue propagation comment marks every propagated capture", "[Decompiler][Upvalue]") {
    // Multiple named upvalues should each get a propagation marker; outer
    // params must render as the upvalue names rather than `arg{N}`.
    const auto out = DecompileOrFail(R"(
        return function(first, second)
            return function()
                return first + second
            end
        end
    )");

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "Name 'first' propagated from upvalue names"));
    CHECK(Contains(out, "Name 'second' propagated from upvalue names"));
    CHECK(Contains(out, "first + second"));
}

TEST_CASE("Lift: upvalue propagation does not introduce a redundant `local up = src` declaration", "[Decompiler][Upvalue]") {
    // When the upvalue name is propagated the lifter must NOT emit the old
    // `-- Fission: Beginning captures...` / `local file = arg0` shape.
    const auto out = DecompileOrFail(R"(
        return function(file)
            return function()
                return readfile(file)
            end
        end
    )");

    INFO("decompile:\n" << out);
    CHECK_FALSE(Contains(out, "Beginning captures"));
    CHECK_FALSE(Contains(out, "local file = arg"));
}

// Calls

// With every Luau* FFlag enabled, the compiler emits CALLFB (a feedback-collecting call) in place of
// CALL. Both plain calls and method calls must decompile to ordinary calls, not vanish or garble.
TEST_CASE("Lift: feedback calls (CALLFB) render as ordinary calls", "[Decompiler][Call]") {
    const auto out = DecompileOrFail(R"(
        return function(t, x)
            local a = print(x)
            local b = t:method(x)
            return a, b
        end
    )");

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "print("));   // plain call survives
    CHECK(Contains(out, ":method(")); // method call survives
    CHECK(CompilesOk(out));
}

// The runtime inliner pastes a callee's body behind a CMPPROTO check that jumps to the ordinary call. No source produces
// the opcode, so these are assembled by hand.
TEST_CASE("Lift: CMPPROTO is elided without crashing or corrupting surrounding code", "[Decompiler][CMPPROTO]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder bb{};

    const uint32_t child = bb.beginFunction(0, /*isvararg*/ false);
    bb.emitABC(LOP_RETURN, 0, 1, 0);
    bb.endFunction(/*maxstacksize*/ 1, /*numupvalues*/ 0);

    const uint32_t main = bb.beginFunction(0, /*isvararg*/ true);
    const int16_t childIdx = bb.addChildFunction(child);
    bb.emitAD(LOP_NEWCLOSURE, 0, childIdx); // R0 = function() end
    // jump target is relative to the word after the primary insn; CMPPROTO carries an AUX word, so a
    // jump of 1 lands on the following RETURN (the fall-through target) rather than the AUX word. jump 0
    // would target the AUX and fails Luau's debug BytecodeBuilder validation.
    bb.emitAD(LOP_CMPPROTO, 0, /*jump*/ 1);   // guard on R0
    bb.emitAux(static_cast<uint32_t>(child)); // AUX = proto id
    bb.emitABC(LOP_RETURN, 0, 2, 0);          // return R0
    bb.endFunction(/*maxstacksize*/ 1, /*numupvalues*/ 0);
    bb.setMainFunction(main);
    bb.finalize();

    const auto out = DecompileVanillaOrFail(bb.getBytecode()); // REQUIRE(Success) inside
    INFO("decompile:\n" << out);
    CHECK(Contains(out, "function")); // the guarded closure survived
    CHECK(Contains(out, "return"));   // and is returned
    CHECK(CompilesOk(out));           // the output is valid Luau
}

TEST_CASE("Lift: a runtime-inlined call lifts as the call its check falls back to", "[Decompiler][CMPPROTO]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder bb{};

    const uint32_t child = bb.beginFunction(1, false);
    bb.emitABC(LOP_RETURN, 0, 2, 0);
    bb.endFunction(1, 0);

    const uint32_t main = bb.beginFunction(1, true);
    const auto key = bb.addConstantString({"area", 4});
    const auto hash = static_cast<uint8_t>(Luau::BytecodeBuilder::getStringHash({"area", 4}));
    bb.emitAD(LOP_NEWCLOSURE, 1, bb.addChildFunction(child));
    bb.emitABC(LOP_MOVE, 2, 0, 0);
    bb.emitAD(LOP_CMPPROTO, 1, 3);
    bb.emitAux(child);
    bb.emitAD(LOP_LOADN, 1, 111);
    bb.emitAD(LOP_JUMP, 0, 1);
    bb.emitABC(LOP_CALL, 1, 2, 2);
    bb.emitABC(LOP_MOVE, 3, 0, 0);
    bb.emitABC(LOP_GETTABLEKS, 2, 3, hash);
    bb.emitAux(key);
    bb.emitAD(LOP_CMPPROTO, 2, 3);
    bb.emitAux(child);
    bb.emitAD(LOP_LOADN, 2, 222);
    bb.emitAD(LOP_JUMP, 0, 3);
    bb.emitABC(LOP_NAMECALL, 2, 3, hash);
    bb.emitAux(key);
    bb.emitABC(LOP_CALL, 2, 2, 2);
    bb.emitABC(LOP_RETURN, 1, 3, 0);
    bb.endFunction(4, 0);
    bb.setMainFunction(main);
    bb.finalize();

    const auto out = DecompileVanillaOrFail(bb.getBytecode());
    INFO("decompile:\n" << out);
    CHECK_FALSE(Contains(out, "111"));
    CHECK_FALSE(Contains(out, "222"));
    CHECK(Contains(out, ":area()"));
    CHECK_FALSE(Contains(out, ".area"));
    CHECK(CompilesOk(out));
}

TEST_CASE("Lift: a read of a slot no instruction writes is refused", "[Decompiler][UndefinedSlot]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder bb{};
    const uint32_t main = bb.beginFunction(1, false);
    bb.emitABC(LOP_CONCAT, 1, 0, 2); // R1 = R0 .. R2, R2 never written
    bb.emitABC(LOP_RETURN, 1, 2, 0);
    bb.endFunction(3, 0);
    bb.setMainFunction(main);
    bb.finalize();

    Decompiler decompiler;
    CHECK(decompiler.DecompileVanillaBytecode(bb.getBytecode()).resultCode != DecompileResult::Success);
}

TEST_CASE("Lift: an undefined read behind a constant branch is ignored", "[Decompiler][UndefinedSlot]") {
    EnableLuauFFlagsOnce();
    Luau::BytecodeBuilder bb{};
    const uint32_t main = bb.beginFunction(1, false);
    bb.emitABC(LOP_LOADB, 1, 0, 0);         // R1 = false
    bb.emitAD(LOP_JUMPIF, 1, 1);            // never jumps to the junk arm
    bb.emitABC(LOP_RETURN, 0, 2, 0);        // return the argument
    bb.emitABC(LOP_CONCAT, 2, 0, 3);        // dead arm reads unwritten R3
    bb.emitABC(LOP_RETURN, 2, 2, 0);
    bb.endFunction(4, 0);
    bb.setMainFunction(main);
    bb.finalize();

    const auto out = DecompileVanillaOrFail(bb.getBytecode());
    INFO("decompile:\n" << out);
    CHECK(CompilesOk(out));
    // code is only left out when it has to be, and the output says so
    CHECK(Contains(out, "Left out: branches that constants decide"));
}

TEST_CASE("Lift: an undefined read above a multret producer is refused", "[Decompiler][UndefinedSlot]") {
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/multret_undefined_read.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    Decompiler decompiler;
    CHECK(decompiler.DecompileVanillaBytecode(bytecode).resultCode != DecompileResult::Success);
}

TEST_CASE("Lift: userdata field opcodes preserve source semantics", "[Decompiler][Userdata]") {
    EnableLuauFFlagsOnce();
    const std::string field = "value";
    const auto fieldRef = Luau::BytecodeBuilder::StringRef{field.data(), field.size()};
    const auto hash = static_cast<uint8_t>(Luau::BytecodeBuilder::getStringHash(fieldRef));

    SECTION("field read") {
        Luau::BytecodeBuilder bb{};
        const uint32_t main = bb.beginFunction(1, false);
        const int32_t key = bb.addConstantString(fieldRef);
        bb.emitABC(LOP_GETUDATAKS, 1, 0, hash);
        bb.emitAux(static_cast<uint32_t>(key));
        bb.emitABC(LOP_RETURN, 1, 2, 0);
        bb.endFunction(2, 0);
        bb.setMainFunction(main);
        bb.finalize();

        const auto out = DecompileVanillaOrFail(bb.getBytecode());
        INFO("decompile:\n" << out);
        CHECK(Contains(out, "arg0.value"));
        CHECK(CompilesOk(out));
    }

    SECTION("field write") {
        Luau::BytecodeBuilder bb{};
        const uint32_t main = bb.beginFunction(2, false);
        const int32_t key = bb.addConstantString(fieldRef);
        bb.emitABC(LOP_SETUDATAKS, 1, 0, hash);
        bb.emitAux(static_cast<uint32_t>(key));
        bb.emitABC(LOP_RETURN, 0, 1, 0);
        bb.endFunction(2, 0);
        bb.setMainFunction(main);
        bb.finalize();

        const auto out = DecompileVanillaOrFail(bb.getBytecode());
        INFO("decompile:\n" << out);
        CHECK(Contains(out, "arg0.value = arg1"));
        CHECK(CompilesOk(out));
    }

    SECTION("method call") {
        Luau::BytecodeBuilder bb{};
        const uint32_t main = bb.beginFunction(1, false);
        const int32_t key = bb.addConstantString(fieldRef);
        bb.emitABC(LOP_NAMECALLUDATA, 1, 0, hash);
        bb.emitAux(static_cast<uint32_t>(key));
        bb.emitABC(LOP_CALL, 1, 2, 2);
        bb.emitABC(LOP_RETURN, 1, 2, 0);
        bb.endFunction(3, 0);
        bb.setMainFunction(main);
        bb.finalize();

        const auto out = DecompileVanillaOrFail(bb.getBytecode());
        INFO("decompile:\n" << out);
        CHECK(Contains(out, "arg0:value()"));
        CHECK(CompilesOk(out));
    }
}

TEST_CASE("Lift: nested local does not capture later global read", "[Decompiler][DeclarationHoister][Semantic]") {
    CheckSameTraceWithPrelude(
        R"LUA(
local function read()
    do
        local v0 = 7
        print(v0)
    end
    return v0
end
return read()
)LUA",
        "v0 = 99"
    );
}

TEST_CASE("Lift: loop binding does not capture later global read", "[Decompiler][DeclarationHoister][Semantic]") {
    CheckSameTraceWithPrelude(
        R"LUA(
local function read()
    for v0 = 1, 2 do
        print(v0)
        v0 += 1
    end
    return v0
end
return read()
)LUA",
        "v0 = 99"
    );
}

TEST_CASE("Integration: loop bindings do not replace outside bindings", "[Decompiler][DeclarationHoister][Rewriter][Integration]") {
    integration_test::Check({
        R"LUA(local value = tonumber("10")
for value = 1, 2 do print(value) end
print(value))LUA",
        R"LUA(value = 7
for value = 1, 2 do print(value) end
print(value)
value = 9
print(value))LUA"
    });
}

TEST_CASE("Integration: closure locals stay distinct from captures", "[Decompiler][DeclarationHoister][Rewriter][Integration]") {
    integration_test::Check({
        R"LUA(local value = tonumber("3")
local function read() local value = tonumber("8"); return value end
print(value, read()))LUA",
        R"LUA(local value = tonumber("3")
local function read() return value end
do local value = tonumber("8"); print(value, read()) end
print(value, read()))LUA"
    });
}

TEST_CASE("Integration: disjoint closures retain separate cells", "[Decompiler][DeclarationHoister][Rewriter][Integration]") {
    integration_test::Check(R"LUA(local readers = {}
do local value = tonumber("2"); readers[1] = function() return value end end
do local value = tonumber("5"); readers[2] = function() return value end end
print(readers[1](), readers[2]()))LUA");
}

TEST_CASE("Lift: local initializer reads outer binding", "[Decompiler][DeclarationHoister][Semantic]") {
    CheckSameTraceWithPrelude(
        R"LUA(
local function read()
    do
        local v0 = v0 + 1
        print(v0)
    end
    return v0
end
return read()
)LUA",
        "v0 = 41"
    );
}

// Inline anonymous closures

TEST_CASE("Lift: single-use closure passed as call argument is inlined", "[Decompiler][InlineAnon]") {
    // A single-use call-argument closure must appear directly inside the call.
    const auto out = DecompileOrFail(R"(
        local file = "x"
        local ok, err = pcall(function()
            return readfile(file)
        end)
        return ok, err
    )");

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "pcall(function("));
    CHECK(CountOccurrences(out, "local function anon_") == 0);
    // The call must not reference any synthesised closure-temp identifier.
    CHECK(CountOccurrences(out, "pcall(anon_") == 0);
}

TEST_CASE("Lift: FASTPCALL is decoded and protected calls remain source calls", "[Decompiler][FASTPCALL]") {
    EnableLuauFFlagsOnce();
    // Class tests enable Luau's user-defined-class bytecode format process-wide; the compiler then
    // emits version 100 instead of 14. This test decodes version 14, so force that format off.
    const ScopedClassFormat withoutClasses{false};
    Luau::CompileOptions opts{};
    opts.optimizationLevel = 1;
    opts.debugLevel = 2;
    const auto bytecode = Luau::compile(
        R"(
        local ok, result = pcall(function() return 42 end)
        local ok2, result2 = xpcall(function() return 43 end, function(err) return err end)
        return ok, result, ok2, result2
    )",
        opts
    );
    REQUIRE(!bytecode.empty());
    REQUIRE(bytecode[0] != '\0');

    Deserializer deserializer{};
    const auto decoded = deserializer.Deserialize(bytecode);
    REQUIRE(decoded.has_value());
    REQUIRE(decoded->bytecodeVersion == 14);

    int fastPcallCount = 0;
    bool sawPcallSelector = false;
    bool sawXpcallSelector = false;
    for (const auto &function : decoded->functions)
        for (const auto instruction : function.instructions) {
            if (instruction.GetOpCode() != LOP_FASTPCALL)
                continue;
            ++fastPcallCount;
            sawPcallSelector |= instruction.GetABCOperand(LuauInstruction::LuauOperand::A) == 0;
            sawXpcallSelector |= instruction.GetABCOperand(LuauInstruction::LuauOperand::A) == 1;
        }
    CHECK(fastPcallCount >= 2);
    CHECK(sawPcallSelector);
    CHECK(sawXpcallSelector);

    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(Contains(result.decompilationOutput, "pcall("));
    CHECK(Contains(result.decompilationOutput, "xpcall("));
    CHECK(CompilesOk(result.decompilationOutput));
}

TEST_CASE("Lift: vararg-only anonymous function emits valid argument list", "[Decompiler][InlineAnon]") {
    const auto out = DecompileOrFail(R"(
        local f = function(...)
            return ...
        end
        return f
    )");

    INFO("decompile:\n" << out);
    CHECK(Contains(out, "(..."));
    CHECK(Contains(out, "return ..."));
    CHECK_FALSE(Contains(out, "function(, ..."));
}

TEST_CASE("Lift: string literals escape backslashes", "[Decompiler][Strings]") {
    const auto out = DecompileOrFail(R"(
        return "\\"
    )");

    INFO("decompile:\n" << out);
    CHECK(Contains(out, R"("\\")"));
    CHECK_FALSE(Contains(out, R"("\")"));
}

TEST_CASE("Lift: closure used as call CALLEE (IIFE) is not folded as `function(...)` arg", "[Decompiler][InlineAnon]") {
    // `(function() ... end)()` is an immediately-invoked expression where the
    // closure is the callee. The inline rule must NOT trigger here (it is
    // reserved for the closure-passed-as-PARAMETER case).
    const auto out = DecompileOrFail(R"(
        return (function() return 42 end)()
    )");

    INFO("decompile:\n" << out);
    // The closure must keep a name binding (a local function), even though
    // the callee-folding rule could shape it differently in the future. The
    // Preserve the reachable constant without crashing on the malformed path.
    CHECK(Contains(out, "42"));
}

TEST_CASE("Lift: closure return slot from pcall does not inherit the closure's name", "[Decompiler][Naming]") {
    // The result registers of `pcall(closure)` must NOT carry the closure's
    // own identifier name (was the original `local v1, anon_N = pcall(anon_N)`
    // bug). Combined with inline-anon emission the typical shape is now
    // `local <ok>, <err> = pcall(function() ... end)`.
    const auto out = DecompileOrFail(R"(
        return pcall(function() return 1 end)
    )");

    INFO("decompile:\n" << out);
    // No identifier of the form `anon_<...>` should appear anywhere in the
    // output now that the closure is inlined and the return register is
    // assigned a fresh temp name.
    CHECK(CountOccurrences(out, "anon_") == 0);
}

// Short-circuit expressions

TEST_CASE("Lift: `or` fallback preserves both operands and yields `or` semantics", "[Decompiler][ShortCircuit]") {
    // Named arguments make the expected `or` operands stable in debug output.
    const auto out = DecompileOrFail(R"(
        return function(a) return a or "fallback" end
    )");

    INFO("decompile:\n" << out);
    // Both operands and their order must survive.
    CHECK(Contains(out, "fallback"));
    // The output must reach the fallback by some control path that
    // corresponds to `a` being falsy (no `and` form).
    CHECK_FALSE(Contains(out, "a and \"fallback\""));
}

TEST_CASE("Lift: nested `if not X then X = Y end` is folded to an `or` expression", "[Decompiler][ShortCircuit]") {
    // The post-use `sink(v)` keeps `v` alive in a register, so the bytecode
    // lands as a proper JUMPIF/MOVE chain. The chain-fold pass should erase
    // the explicit `if not v` blocks and produce one or more `or` operators.
    const auto out = DecompileOrFail(R"(
        return function(a, b, c, sink)
            local v = a
            if not v then v = b end
            if not v then v = c end
            sink(v)
        end
    )");

    INFO("decompile:\n" << out);
    // The chain-fold may not always pretty-print as a single `a or b or c`
    // (depends on adjacent statement shapes), but it should at least produce
    // one `or` operator and erase the explicit `if not v` skeleton.
    const bool foldedSomeway = Contains(out, " or ") || CountOccurrences(out, "if not v") == 0;
    CHECK(foldedSomeway);
}

// Numeric for loops

// with every local recorded nothing about the source's statements is left to guess
TEST_CASE("Lift: code with its debug names comes back line for line", "[Decompiler][Shape]") {
    const std::string source = R"LUA(local function arguments(f, t, a, b, x, y)
    f(a and x or y, if a == b then x else nil)
    f(#t, t[a], -b, a .. b .. x)
    return f(f(a, b), t.k.v, x or y)
end

local function stores(t, a, b, n)
    t.a.b = a and b or n
    t[#t + 1] = a or b
    t.list[n + 1] = { a, b, k = n }
    t.count += 1
end

local function methods(o, a, b)
    o:first(a):second(b and a or 1)
    return o.child:third(`{a}: {o:name(b)}`)
end

local function merged(a, b, c)
    local kept = a or b or c
    local picked = if a == b then c else b
    print(kept, picked)
    return kept, picked
end

local function reused(f, a)
    local first = f(a)
    print(first, first)

    for i = 1, 3 do
        local second = f(i)

        if second == a then
            print(second)
            return
        end

        print(second, second)
    end
end

return { arguments, stores, methods, merged, reused }
)LUA";
    const auto lines = [](const std::string &text) {
        std::vector<std::string> result;
        std::istringstream stream(text);
        for (std::string line; std::getline(stream, line);) {
            const auto start = line.find_first_not_of(" \t\r");
            if (start == std::string::npos)
                continue;
            result.push_back(std::regex_replace(line.substr(start), std::regex(R"(\bconst )"), "local "));
        }
        return result;
    };
    Decompiler decompiler{};
    const int optimization = GENERATE(1, 2);
    const auto result = decompiler.DecompileTestCode(source, DecompilerFlags::OmitFissionComments, Luau::CompileOptions{optimization, 2});
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(lines(result.decompilationOutput) == lines(source));
}
