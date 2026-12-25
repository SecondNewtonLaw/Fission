//
// `local a, b` without an initializer compiles to nil loads nothing reads. The declaration they open
// must still be rendered: the registers are recycled by the loop body's writes, and a binding the
// lifter only knows by its register alias would otherwise resolve those writes to globals.
//

#include "Decompiler.hpp"
#include "IntegrationTestSupport.hpp"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <string>

namespace RecycledRegisterDeclarations {
    static std::string DecompileAt(const std::string &source, int optimization, int debug) {
        fuzz::EnableLuauFlags();
        const Luau::CompileOptions options{optimization, debug};
        const auto bytecode = Luau::compile(source, options);
        REQUIRE_FALSE(bytecode.empty());
        REQUIRE(bytecode.front() != '\0');
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OptimizeIR | DecompilerFlags::AutoNameVariables);
        REQUIRE(result.resultCode == DecompileResult::Success);
        return result.decompilationOutput;
    }

    static bool DeclaresLocal(const std::string &output, const std::string &name) {
        for (const char *keyword : {"local ", "const "})
            for (size_t at = output.find(keyword); at != std::string::npos; at = output.find(keyword, at + 1)) {
                const size_t end = output.find('\n', at);
                if (output.substr(at, end == std::string::npos ? std::string::npos : end - at).find(name) != std::string::npos)
                    return true;
            }
        return false;
    }

    // `local r_x, r_y` has no initializing instruction of its own: the compiler only nil-fills both
    // registers, and nothing reads that fill before the loop body writes them again.
    static const char *kSource = R"(
        local function iter(t)
            local i = 0
            return function()
                i = i + 1
                local v = t[i]
                if v ~= nil then
                    return v, i
                end
            end
        end

        local function is_prefix_of(iter_x, iter_y)
            local gen_x, param_x, state_x = iter(iter_x)
            local gen_y, param_y, state_y = iter(iter_y)

            local r_x, r_y
            repeat
                state_x, r_x = gen_x(param_x, state_x)
                if state_x == nil then
                    return true
                end

                state_y, r_y = gen_y(param_y, state_y)
            until state_y == nil or r_x ~= r_y

            return false
        end

        print(is_prefix_of({1, 2, 3}, {1, 2, 4}), is_prefix_of({1, 2}, {1, 2}), is_prefix_of({}, {}))
        return true
    )";

    TEST_CASE("an uninitialized multi-local declaration survives register reuse") {
        REQUIRE(DeclaresLocal(DecompileAt(kSource, 2, 2), "r_x"));
        REQUIRE(DeclaresLocal(DecompileAt(kSource, 2, 2), "r_y"));
        // Only debug level 2 names the binding; without it the register alias is all the lifter has.
        for (int optimization : {0, 1, 2}) {
            INFO("O" << optimization << " g2");
            const auto output = DecompileAt(kSource, optimization, 2);
            REQUIRE(DeclaresLocal(output, "r_x"));
            REQUIRE(DeclaresLocal(output, "r_y"));
        }
    }

    TEST_CASE("the reclaimed declaration keeps the loop's observable behaviour") { integration_test::Check(kSource); }

    // Rosetta nasty1969 at O0g2: a dead temporary and a branch's new local share one register slot.
    // `local n211` opens with the branch, while the slot already holds an unrelated temporary, so the
    // merge has to be recognised as a *new* binding and hoisted; otherwise both arms assign a global.
    static const char *kBranchLocalInRecycledSlot = R"LUA(
        do
            local n191 = 123456789.125
            local t195 = {(7 / 255), n191, (tonumber("1e3") + (- n191)), math.clamp((1_000 - 1e10), -4, 4)}
            local t207 = {10}
            local r209 = {["1abc"] = (("tab\there" .. "\r\t\v\f\a\b") .. "nil"), ["nil"] = ((n191 == (0 / 0)) or (t195[4] ~= math.huge)), [""] = (- (1e10 // 9007199254740993)), [1.5] = (("\x41\65" .. "\n") .. "a")}
            out("L45", (((if rawequal(a189, nil) then t207[1] else t195[2]) - (if (type("s") == "number") then math.ceil(1e300) else r209[""])) ~= tonumber(" 7 ")), 4294967296, a193, "\r\t\v\f\a\b")
            local n211 = (if false then string.len((r209[1.5] .. r205.name)) else math.max((1.7976931348623157e308 * r209[""]), (t207[1] * (2 ^ 53))))
            out("L49", s215, m213, n211, r209, t207, r205)
        end
    )LUA";

    static std::string DecompileWithFlags(const std::string &source, int optimization, int debug, DecompilerFlags flags) {
        fuzz::EnableLuauFlags();
        const Luau::CompileOptions options{optimization, debug};
        const auto bytecode = Luau::compile(source, options);
        REQUIRE_FALSE(bytecode.empty());
        REQUIRE(bytecode.front() != '\0');
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, flags);
        REQUIRE(result.resultCode == DecompileResult::Success);
        return result.decompilationOutput;
    }

    TEST_CASE("a branch local opened in a recycled register slot is declared, not leaked as a global") {
        // The phi names the new binding; the slot's previous occupant is an unrelated temporary. Both
        // arms write `n211`, so the declaration has to come from the hoist that the slot check skipped.
        const auto output = DecompileWithFlags(kBranchLocalInRecycledSlot, 0, 2, static_cast<DecompilerFlags>(0));
        INFO("decompiled:\n" << output);
        REQUIRE(DeclaresLocal(output, "n211"));
    }

    TEST_CASE("the hoisted branch local keeps the program's observable globals and behaviour") {
        constexpr auto environment = R"LUA(
            math.randomseed(0)
            local function show(value)
                if type(value) == "table" then return "table" end
                return type(value) == "number" and string.format("%.17g", value) or tostring(value)
            end
            out = function(...)
                local parts = {}
                for i = 1, select("#", ...) do
                    parts[i] = show((select(i, ...)))
                end
                print(table.concat(parts, "|"))
            end
            a189 = nil
            a193 = false
            r205 = {name = "n"}
            s215 = "s"
            m213 = 1
        )LUA";
        // rosetta's profiles: O0-O2 at debug 1 and 2. Only debug 2 names the recycled binding; the
        // debug-1 spellings must stay correct too.
        integration_test::CheckWithFlags(
            kBranchLocalInRecycledSlot, static_cast<DecompilerFlags>(0), {0, 1, 2}, {1, 2},
            R"LUA(
local baseline = {}
for key, value in pairs(_G) do baseline[key] = value end
local subject = __integration_subject
subject()
local changed = {}
for key, value in pairs(_G) do
    if baseline[key] == nil or not rawequal(baseline[key], value) then
        changed[#changed + 1] = tostring(key)
    end
end
table.sort(changed)
print("global-delta", table.concat(changed, ","))
)LUA",
            environment
        );
    }
    // O1 hands `character`'s register to `distance` once nothing reads it, though `distance` opens in a nested arm
    static const char *kNestedArmReuse = R"(
        local function closest(list, origin, maxDistance)
            local best, bestDistance = nil, maxDistance
            for _, item in ipairs(list) do
                local character = item.character
                local root = character and character.root
                if root then
                    local distance = math.abs(root.x - origin)
                    if distance < bestDistance then
                        bestDistance = distance
                        best = item
                    end
                end
            end
            return best, bestDistance
        end
        local best, distance = closest({ { character = { root = { x = 3 } } }, { character = false }, { character = { root = { x = 9 } } } }, 5, 100)
        print(best.character.root.x, distance)
    )";

    TEST_CASE("a local a nested arm opens in a dead local's register is a new binding") {
        const auto output = DecompileWithFlags(kNestedArmReuse, 1, 0, static_cast<DecompilerFlags>(0));
        INFO("decompiled:\n" << output);
        CHECK(std::regex_search(output, std::regex(R"((local|const) \w+ = math\.abs\()")));
    }

    TEST_CASE("the nested arm's new binding keeps behaviour") { integration_test::Check(kNestedArmReuse); }

    static std::string Declared(const char *source) {
        auto output = DecompileWithFlags(source, 1, 0, static_cast<DecompilerFlags>(0));
        INFO("decompiled:\n" << output);
        CHECK(output.find("local v") == std::string::npos);
        return output;
    }

    TEST_CASE("a register is free again once what a function took from it by value is gone") {
        const auto block = Declared(R"(
            do
                local seed = pick(3)
                keep(function() return seed end)
            end
            local reader = load("reader")
            local size = reader.size
            if size > 3 then
                local entries = list(size)
                print(entries)
            end
        )");
        CHECK(std::regex_search(block, std::regex(R"(const \w+ = list\()")));
        const auto counter = Declared(R"(
            for index = 1, 2 do
                keep(function() return index end)
            end
            local first, second = load("first"), load("second")
            local name = load("name")
            local long = name.long
            if long then
                local parts = split(long)
                print(#parts, parts)
            end
            print(first, second)
        )");
        CHECK(std::regex_search(counter, std::regex(R"(const \w+ = split\()")));
    }

    TEST_CASE("a variable functions share is still one variable where it is set again") {
        const auto output = DecompileWithFlags(
            R"(
                do
                    local seed = pick(3)
                    keep(function() return seed end)
                end
                local total = load("total")
                if total > 3 then
                    total = total * 2
                    print(total)
                end
                keep(function() total += 1 return total end)
                if total > 9 then
                    total = 9
                end
                print(total)
            )",
            1, 0, static_cast<DecompilerFlags>(0)
        );
        INFO("decompiled:\n" << output);
        CHECK(std::regex_search(output, std::regex(R"(local (\w+) = load\([^]*\n\s+\1 \*= 2[^]*\n\s+\1 = 9[^]*print\(\1\))")));
    }
} // namespace RecycledRegisterDeclarations
