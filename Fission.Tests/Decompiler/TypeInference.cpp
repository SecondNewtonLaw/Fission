//
// Created by Dottik on 2/6/2026.
//

// Type- and name-inference tests (run with InferTypes | InferRobloxTypes).

#include "IntegrationTestSupport.hpp"
#include <regex>
#include <string>

namespace {

    std::string DecompileTyped(const std::string &source, const std::string &environment = "") {
        fuzz::EnableLuauFlags();
        Decompiler decompiler{};
        const auto flags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::AutoNameVariables;
        std::string output;
        for (int optimization : {0, 1, 2}) {
            for (int debug : {0, 1, 2}) {
                INFO("O" << optimization << " D" << debug << "\n" << source);
                const Luau::CompileOptions options{optimization, debug};
                const auto bytecode = Luau::compile(source, options);
                REQUIRE_FALSE(bytecode.empty());
                REQUIRE(bytecode.front() != '\0');
                const auto result = decompiler.DecompileVanillaBytecode(bytecode, flags);
                REQUIRE(result.resultCode == DecompileResult::Success);
                integration_test::CheckOutput(bytecode, result.decompilationOutput, options, environment);
                if (optimization == 2 && debug == 1)
                    output = result.decompilationOutput;
            }
        }
        return output;
    }

    bool ContainsRegex(const std::string &hay, const std::regex &re) { return std::regex_search(hay, re); }

} // namespace

// Generated register names cannot be type annotations. Auto-named metatables fall back to table.
TEST_CASE("Types: setmetatable with an auto-named metatable falls back to table", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local function make(mt)
            local self = setmetatable({}, mt)
            return self
        end
        local value = make({__index = {answer = 42}})
        print(value.answer)
        value.answer = 7
        print(value.answer)
    )");
    INFO("decompile:\n" << out);
    // No annotation may be a generated identifier.
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*v\d+\b)")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*arg\d+\b)")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*uv_\d+\b)")));
}

// Whole-program sanity: a class-style module must not emit any generated-name
// type annotation anywhere.
TEST_CASE("Types: class module emits no register-named annotations", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local Klass = {}
        Klass.__index = Klass
        function Klass.new()
            local self = setmetatable({}, Klass)
            self.values = {1, 2, 3}
            self.name = "k"
            return self
        end
        function Klass.get(self)
            return self.values
        end
        local first, second = Klass.new(), Klass.new()
        first.values[1] = 9
        print(Klass.get(first)[1], Klass.get(second)[1], first.name)
    )");
    INFO("decompile:\n" << out);
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*v\d+\b)")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*uv_\d+\b)")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*arg\d+\b)")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*i_\d+\b)")));
}

// A number-typed local that survives optimisation gets `: number`.
// (Simple literals are inlined at -O2, so keep one alive via accumulation.)
TEST_CASE("Types: surviving numeric local is annotated number", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local function f(n)
            local total = 0
            for i = 1, n do
                total = total + i
            end
            return total
        end
        print(f(0), f(1), f(5))
    )");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(:\s*number\b)")));
    // Still no register-named annotations.
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(:\s*v\d+\b)")));
}

// Name inference

// A multi-use `:WaitForChild("X")` / `:GetService("X")` result is named after
// the child/service instead of `v1`.
TEST_CASE("Names: WaitForChild/GetService results are named after the child", "[Decompiler][Names][Integration]") {
    const auto out = DecompileTyped(
        R"(
        local function f(parent)
            local thing = parent:WaitForChild("MyThing")
            thing.A = 1
            thing.B = 2
            local svc = game:GetService("RunService")
            svc.X = 1
            svc.Y = 2
            return thing, svc
        end
        local child, service = f(parent)
        print(child.A, child.B, service.X, service.Y)
    )",
        R"(
        parent = {WaitForChild = function(self, name) print("child", name) return {} end}
        game = {GetService = function(self, name) print("service", name) return {} end}
    )"
    );
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(\bmyThing\b\s*[:=])")));
    CHECK(ContainsRegex(out, std::regex(R"(\bRunService\b\s*[:=])")));
}

// `require(path:WaitForChild("Module"))` is named after the module. The child
// string constant is inlined into the call (single-version pure constants inline
// even as call arguments), so the require-naming heuristic can see it.
TEST_CASE("Names: require of a WaitForChild is named after the module", "[Decompiler][Names][Integration]") {
    const auto out = DecompileTyped(
        R"(
        local function f(parent)
            local mod = require(parent:WaitForChild("Helper"))
            mod.A = 1
            mod.B = 2
            return mod
        end
        local module = f(parent)
        print(module.A, module.B)
    )",
        R"(
        parent = {WaitForChild = function(self, name) print("child", name) return name end}
        require = function(name) print("require", name) return {} end
    )"
    );
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(\bHelper\b\s*[:=])")));
}

TEST_CASE("Types: typed locals of one multiple declaration stay one statement", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local function value(x, y)
            local xi, yi = math.floor(x), math.floor(y)
            return xi * 2 + yi
        end
        print(value(1.5, 2.5))
    )");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"((local|const) \w+: number, \w+: number = math\.floor\(\w+\), math\.floor\(\w+\))")));
}

TEST_CASE("Types: no number annotation lets O2 swap a constant-led sum handed to a metamethod", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local log = {}
        local mt = {}
        mt.__add = function(a, b)
            log[#log + 1] = type(a) .. "+" .. type(b)
            return 1
        end
        mt.__mod = function(a, b)
            return 2
        end
        local function f(amount, count)
            local position = (count * 31 + amount) % 9973
            return position, -3 + amount
        end
        local chained = {}
        chained.__add = function(a, b)
            log[#log + 1] = "chain " .. type(a) .. "+" .. type(b)
            return setmetatable({}, chained)
        end
        chained.__sub = function(a, b)
            return setmetatable({}, chained)
        end
        local M = {}
        function M.g(value)
            local first = 2 + value
            local second = 13 - first
            return 1 + second
        end
        print(f(4, 5))
        print(f(setmetatable({}, mt), 5))
        print(type(M.g(4)), type(M.g(setmetatable({}, chained))))
        print(table.concat(log, ","))
    )");
    INFO("decompile:\n" << out);
    std::smatch sum;
    REQUIRE(std::regex_search(out, sum, std::regex(R"(-3 \+ (\w+))")));
    CHECK_FALSE(ContainsRegex(out, std::regex("\\b" + sum[1].str() + ": number")));
}

TEST_CASE("Types: parameters take the types of the Roblox APIs and calls they flow into", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local function place(position, className)
            local item = Instance.new(className)
            item:PivotTo(CFrame.new(position))
            return item
        end
        local function probe(origin, direction)
            return workspace:Raycast(origin, direction)
        end
        local function decode(queue, allow)
            local packet
            if allow(queue[1]) then
                packet = { queue[1] }
            else
                packet = { 0 }
            end
            return packet, packet[1], #queue
        end
        local keep = function(value) return value ~= nil end
        print(place ~= nil, probe ~= nil, #decode({ 1 }, keep))
    )");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(function \w+\(\w+: Vector3, \w+: string\))")));
    CHECK(ContainsRegex(out, std::regex(R"(function \w+\(\w+: Vector3, \w+: Vector3\))")));
    CHECK(ContainsRegex(out, std::regex(R"(function \w+\(\w+, \w+: \(\(\.\.\.any\) -> \.\.\.any\)\))")));
    CHECK(out.find(": unknown") == std::string::npos);
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const) \w+: \{ any \})")));
}

TEST_CASE("Types: with type info shipped, only annotated callees type an untyped parameter", "[Decompiler][Types][Integration]") {
    const std::string source = R"(
local Bank = {}
function Bank.deposit(account: { balance: number }, amount: number)
    account.balance += amount
end
function Bank.label(account: { balance: number }, currency: string): string
    return tostring(account.balance) .. currency
end
function Bank.payday(account, salary, currency)
    Bank.deposit(account, salary)
    return Bank.label(account, currency)
end
function Bank.power(base, exponent)
    return math.pow(base, exponent) + math.floor(base / 2)
end
print(Bank.payday({ balance = 5 }, 100, "USD"), Bank.power(2, 3))
)";
    fuzz::EnableLuauFlags();
    for (const int optimization : {0, 1, 2}) {
        Luau::CompileOptions options{optimization, 1};
        options.typeInfoLevel = 1;
        const auto bytecode = Luau::compile(source, options);
        Decompiler decompiler{};
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::InferTypes | DecompilerFlags::AutoNameVariables);
        REQUIRE(result.resultCode == DecompileResult::Success);
        const auto &out = result.decompilationOutput;
        INFO("O" << optimization << "\n" << out);
        integration_test::CheckOutput(bytecode, out, options);
        CHECK(ContainsRegex(out, std::regex(R"(\.payday\(\w+: \{ \[any\]: any \}, \w+: number, \w+: string\))")));
        CHECK(ContainsRegex(out, std::regex(R"(\.power\(\w+, \w+\))")));
    }
}

TEST_CASE("Types: local annotations reach variables inside function expressions", "[Decompiler][Types][Integration]") {
    const std::string source = R"(
local function read(values, count)
    local total = 0
    for index = 1, count do
        total += values[index]
    end
    return total
end
local api = {
    run = function(values, count)
        local first = read(values, count)
        local last = 0
        local copy = last
        return first, last, copy
    end,
}
print(api.run({ 3, 4, 5 }, 3))
)";
    fuzz::EnableLuauFlags();
    const Luau::CompileOptions options{1, 1};
    const auto bytecode = Luau::compile(source, options);
    REQUIRE_FALSE(bytecode.empty());
    REQUIRE(bytecode.front() != '\0');
    Decompiler decompiler{};
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::InferTypes | DecompilerFlags::AutoNameVariables);
    REQUIRE(result.resultCode == DecompileResult::Success);
    const auto &out = result.decompilationOutput;
    INFO("decompile:\n" << out);
    integration_test::CheckOutput(bytecode, out, options);
    CHECK(ContainsRegex(out, std::regex(R"((?:local|const) \w+: number = \w+\(.*\))")));
}

TEST_CASE("Types: a nil test makes a parameter optional, a plain use outranks passing it on to an optional one", "[Decompiler][Types][Integration]") {
    const std::string source = R"(
local function render(text: string, color: string?, size: number?)
    print(text, color or "white", size or 12)
end
local function damage(amount: number)
    print("damage", amount)
end
local function label(text, color)
    render(text, color, nil)
end
local function styled(text, color, size)
    label(text, color)
    render(text, color, size)
end
local function maybeHit(amount)
    if amount ~= nil then
        damage(amount)
    end
end
local function strictHit(amount)
    render("hit", nil, amount)
    damage(amount)
end
local function retry(times, action)
    for attempt = 1, times do
        if action(attempt) then
            return true
        end
    end
    return false
end
styled("hello", nil, 14)
maybeHit(nil)
strictHit(5)
print(retry(3, function(attempt) return attempt > 1 end))
)";
    fuzz::EnableLuauFlags();
    // O2 inlines the callees whose declared types are the evidence
    for (const int optimization : {0, 1}) {
        Luau::CompileOptions options{optimization, 1};
        options.typeInfoLevel = 1;
        const auto bytecode = Luau::compile(source, options);
        Decompiler decompiler{};
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::InferTypes | DecompilerFlags::AutoNameVariables);
        REQUIRE(result.resultCode == DecompileResult::Success);
        const auto &out = result.decompilationOutput;
        INFO("O" << optimization << "\n" << out);
        integration_test::CheckOutput(bytecode, out, options);
        CHECK(ContainsRegex(out, std::regex(R"(function label\(\w+: string, \w+: string\?\))")));
        CHECK(ContainsRegex(out, std::regex(R"(function styled\(\w+: string, \w+: string\?, \w+: number\?\))")));
        CHECK(ContainsRegex(out, std::regex(R"(function maybeHit\(\w+: number\?\))")));
        CHECK(ContainsRegex(out, std::regex(R"(function strictHit\(\w+: number\))")));
        CHECK(ContainsRegex(out, std::regex(R"(function retry\(\w+: number, \w+: \(\(\.\.\.any\) -> \.\.\.any\)\))")));
    }
}

TEST_CASE("Types: a type a branch gives a local ends with the branch", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local holder = nil
        if math.random() > 2 then
            holder = game:GetService("Players")
            print(holder.LocalPlayer)
        end
        local copy = holder
        print(copy)
    )");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(game:GetService\("Players"\))")));
    CHECK_FALSE(ContainsRegex(out, std::regex(R"(local\s+\w+\s*:\s*Players\s*=\s*\w+\s*\n\s*print\()")));
}

TEST_CASE("Types: a parameter passed on is typed once the function it reaches is", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local function outer(first, second)
            return inner(first, second)
        end
        function inner(count, label)
            if count > 1 then
                return inner(count - 1, label)
            end
            return label .. "!"
        end
        print(outer(3, "go"))
    )");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(function\s+\w+\(\w+\s*:\s*number\s*,\s*\w+\s*:\s*string\))")));
    CHECK(ContainsRegex(out, std::regex(R"(local function \w+\(\w+\s*:\s*number\s*,\s*\w+\s*:\s*string\))")));
}

TEST_CASE("Types: a bare local only ever given tables is typed as a table and one given anything else is not", "[Decompiler][Types][Integration]") {
    const auto out = DecompileTyped(R"(
        local function build(n)
            local list
            local other
            if n > 0 then
                list = {}
                other = {}
            else
                list = {n}
                other = n
            end
            list[1] = n
            print(#list, other)
        end
        build(2)
        build(-1)
    )");
    INFO("decompile:\n" << out);
    CHECK(ContainsRegex(out, std::regex(R"(local \w+\s*:\s*\{ any \}\s*\n\s*local \w+\s*\n)")));
}
