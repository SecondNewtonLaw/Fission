// Integration coverage for the failure families reported by rosetta's Fission run. Every source is
// generated from a small matrix instead of being a single frozen snippet, so a fix has to work for
// the shape rather than for one spelling of it. Each case compiles real Luau, runs the production
// decompiler with the bench's flag set, recompiles the output, and compares VM traces.

#include "IntegrationTestSupport.hpp"

#include <algorithm>
#include <array>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <optional>
#include <regex>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {
    using namespace std::string_view_literals;

    constexpr auto kProductionFlags = static_cast<DecompilerFlags>(0);

    std::string Replace(std::string text, std::string_view key, std::string_view value) {
        for (size_t at = text.find(key); at != std::string::npos; at = text.find(key, at + value.size()))
            text.replace(at, key.size(), value);
        return text;
    }

    std::string Fill(std::string text, std::initializer_list<std::pair<std::string_view, std::string_view>> values) {
        for (const auto &[key, value] : values)
            text = Replace(std::move(text), key, value);
        return text;
    }

    std::optional<std::string> EnvironmentVariable(const char *name) {
#ifdef _MSC_VER
        char *value = nullptr;
        size_t length = 0;
        if (_dupenv_s(&value, &length, name) != 0 || value == nullptr)
            return std::nullopt;
        std::string result{value};
        std::free(value);
        return result;
#else
        if (const char *value = std::getenv(name))
            return std::string{value};
        return std::nullopt;
#endif
    }

    // Snapshot the global table before the subject runs and report every new or changed global after
    // it returns. This is the generic form of rosetta's "also left behind" check: no specific name is
    // assumed, so a local that leaks under a generated name is still observed.
    constexpr auto kGlobalsDriver = R"LUA(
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
)LUA";

    void CheckProduction(const std::string &source, const std::string &driver = kGlobalsDriver, const std::string &environment = "math.randomseed(0)") {
        // rosetta's quick/full profiles: debug 1 (no local names) and debug 2 (local names).
        integration_test::CheckWithFlags(source, kProductionFlags, {0, 1, 2}, {1, 2}, driver, environment);
    }

    constexpr std::array<std::pair<std::string_view, std::string_view>, 5> kFieldPairs = {
        std::pair{"owner"sv, "balance"sv}, std::pair{"name"sv, "kind"sv},  std::pair{"left"sv, "right"sv},
        std::pair{"label"sv, "weight"sv},  std::pair{"node"sv, "value"sv},
    };
} // namespace

TEST_CASE("Integration: class constructors stay functions while receivers become methods", "[Decompiler][Class][Integration][Rosetta]") {
    for (const auto &[first, second] : kFieldPairs) {
        const auto fields = std::initializer_list<std::pair<std::string_view, std::string_view>>{{"${A}", first}, {"${B}", second}};

        DYNAMIC_SECTION("assigning constructor " << first << "/" << second) {
            CheckProduction(Fill(
                R"LUA(
local T = {}
T.__index = T

function T.new(${A}, ${B})
    local self = setmetatable({}, T)
    self.${A} = ${A}
    self.${B} = ${B}
    self.items = {}
    return self
end

function T:push(value)
    self.items[#self.items + 1] = value
    return self
end

function T:describe()
    return self.${A} .. "|" .. self.${B} .. "|" .. table.concat(self.items, ",")
end

function T.scale(value, factor)
    return value * factor
end

local object = T.new(3, 4)
object:push("x"):push("y")
print(object:describe(), T.scale(5, 6), object.${A} + object.${B})
)LUA",
                fields
            ));
        }

        DYNAMIC_SECTION("returning constructor " << first << "/" << second) {
            CheckProduction(Fill(
                R"LUA(
local T = {}
T.__index = T

function T.new(${A}, ${B})
    return setmetatable({ ${A} = ${A}, ${B} = ${B} }, T)
end

function T:rename(${A})
    return setmetatable({ ${A} = ${A}, ${B} = self.${B} }, T)
end

local object = T.new(7, "seven")
local renamed = object:rename(9)
print(object.${A}, object.${B}, renamed.${A}, renamed.${B})
)LUA",
                fields
            ));
        }
    }

    SECTION("one-argument constructor") {
        CheckProduction(R"LUA(
local Counter = {}
Counter.__index = Counter
function Counter.new(start)
    return setmetatable({ total = start }, Counter)
end
function Counter:bump(by)
    self.total += by
    return self.total
end
local counter = Counter.new(10)
counter:bump(2)
counter:bump(3)
print(counter.total)
)LUA");
    }

    SECTION("derived constructor chains through the base constructor") {
        CheckProduction(R"LUA(
local Base = {}
Base.__index = Base
function Base.new(name)
    return setmetatable({ name = name }, Base)
end
function Base:describe()
    return "base:" .. self.name
end

local Derived = setmetatable({}, { __index = Base })
Derived.__index = Derived
function Derived.new(name)
    local self = Base.new(name)
    return setmetatable(self, Derived)
end
function Derived:describe()
    return "derived:" .. Base.describe(self)
end

local object = Derived.new("d")
print(object:describe())
)LUA");
    }
}

TEST_CASE("Integration: method conversion preserves table constructor keys", "[Decompiler][Class][Integration][Rosetta]") {
    for (const auto &[first, second] : kFieldPairs) {
        const auto fields = std::initializer_list<std::pair<std::string_view, std::string_view>>{{"${A}", first}, {"${B}", second}};

        DYNAMIC_SECTION("class method keyed by its receiver parameter " << first) {
            CheckProduction(Fill(
                R"LUA(
local M = {}
M.__index = M
function M.describe(${A})
    return { ${A} = ${A}.value, label = ${A}.name, plain = ${A}.value + 1 }
end
local result = M.describe({ value = 7, name = "n" })
print(result.${A}, result.label, result.plain)
)LUA",
                fields
            ));
        }

        DYNAMIC_SECTION("module function keyed by its receiver parameter " << first) {
            CheckProduction(Fill(
                R"LUA(
local M = {}
M.describe = function(${A})
    return { ${A} = ${A}.value, label = ${A}.name, plain = ${A}.value + 1 }
end
local result = M.describe({ value = 11, name = "m" })
print(result.${A}, result.label, result.plain)
)LUA",
                fields
            ));
        }
    }
}

TEST_CASE("Integration: interpolated string receivers are parenthesized", "[Decompiler][Interpolation][Integration][Rosetta]") {
    constexpr std::array<std::string_view, 6> kMethods = {"upper()", "lower()", "rep(2)", "sub(2, 3)", "gsub(\"j\", \"k\")", "find(\"=\")"};

    for (const auto method : kMethods) {
        DYNAMIC_SECTION("interpolation method " << method) {
            CheckProduction(Fill(
                R"LUA(
local value = 7
local direct = (`tag=${value}`):${METHOD}
local holder = { value = (`tag=${value}`):${METHOD} }
local function read() return (`tag=${value}`):${METHOD} end
print(direct, holder.value, read())
)LUA",
                {{"${METHOD}", method}}
            ));
        }
    }

    SECTION("interpolation receiver in a call argument") {
        CheckProduction(R"LUA(
local value = 12
print((`n=${value}`):rep(3), (`n=${value}`):upper())
)LUA");
    }

    SECTION("plain string receivers remain valid") {
        CheckProduction(R"LUA(
print(("abc"):upper(), ("abc"):rep(2), ("a,b"):sub(2, 3))
)LUA");
    }
}

TEST_CASE("Integration: locals reused across debug lifetimes stay local", "[Decompiler][SSA][Declaration][Integration][Rosetta]") {
    constexpr std::array<std::string_view, 4> kTargets = {"target", "slot", "position", "index"};

    for (const auto target : kTargets) {
        for (int prefix = 1; prefix <= 4; ++prefix) {
            DYNAMIC_SECTION("top-level " << target << " after " << prefix << " multi-assignments") {
                std::string source = R"LUA(
local function triple() return 1, 2, 3 end
local holder = { 10, 20, 30, 40 }
)LUA";
                for (int i = 0; i < prefix; ++i) {
                    source += Fill(
                        R"LUA(
local a${I}, b${I}, c${I} = triple()
a${I}, b${I}, c${I} = c${I}, a${I}, b${I}
print(a${I}, b${I}, c${I})
)LUA",
                        {{"${I}", std::to_string(i + 1)}}
                    );
                }
                source += Fill(
                    R"LUA(
local ${TARGET} = 1
${TARGET}, holder[${TARGET}] = ${TARGET} + 1, "x"
print(${TARGET}, holder[1], holder[2])
)LUA",
                    {{"${TARGET}", target}}
                );
                CheckProduction(source, kGlobalsDriver);
            }

            DYNAMIC_SECTION("nested " << target << " after " << prefix << " multi-assignments") {
                std::string body = R"LUA(
local function triple() return 1, 2, 3 end
local holder = { 10, 20, 30, 40 }
)LUA";
                for (int i = 0; i < prefix; ++i) {
                    body += Fill(
                        R"LUA(
local a${I}, b${I}, c${I} = triple()
a${I}, b${I}, c${I} = c${I}, a${I}, b${I}
print(a${I}, b${I}, c${I})
)LUA",
                        {{"${I}", std::to_string(i + 1)}}
                    );
                }
                body += Fill(
                    R"LUA(
local ${TARGET} = 1
${TARGET}, holder[${TARGET}] = ${TARGET} + 1, "x"
return ${TARGET}, holder[1], holder[2]
)LUA",
                    {{"${TARGET}", target}}
                );
                CheckProduction("local function run()\n" + body + "\nend\nprint(run())\n", kGlobalsDriver);
            }
        }
    }
}

TEST_CASE("Integration: folded compound assignment keeps its local binding", "[Decompiler][SSA][Declaration][Integration][Rosetta]") {
    // Known gap: the initial LOAD is inlined, and the first emitted write is the folded ADD/MUL.
    // `counter = (0 + first) * 3` is emitted as a global assignment instead of declaring `counter`.
    CheckProduction(
        R"LUA(
local function pair() return 1, 2 end
local first, second = pair()
first, second = second, first
print(first, second)
local counter = 0
counter += first
counter *= 3
print(counter)
)LUA",
        kGlobalsDriver
    );
}

TEST_CASE("Integration: immutable constants fold opaque conditions", "[Decompiler][Conditions][Integration][Rosetta]") {
    SECTION("true and false directions") {
        CheckProduction(R"LUA(
local big = 12
if big * big >= 67 then
    print("big", big)
else
    print("small", big)
end
local small = 5
if small * small >= 67 then
    print("wrong", small)
else
    print("small", small)
end
)LUA");
    }

    SECTION("computed loop-invariant locals fold") {
        CheckProduction(R"LUA(
local base = tonumber("12")
if base * base >= 67 then
    print("big", base)
else
    print("small", base)
end
local floor = math.floor(12.9)
local length = string.len("abcdef")
if floor * floor >= 67 and length == 6 then
    print("computed", floor, length)
else
    print("wrong")
end
local kind = type(1)
if kind == "number" then
    print("number")
end
)LUA");
    }

    SECTION("shadowed constants keep their own value") {
        CheckProduction(R"LUA(
local value = 12
do
    local value = 5
    if value * value >= 67 then
        print("inner big")
    else
        print("inner small")
    end
end
if value * value >= 67 then
    print("outer big")
end
)LUA");
    }

    SECTION("mutable bindings do not propagate") {
        CheckProduction(R"LUA(
local value = 12
value = 5
if value * value >= 67 then
    print("wrong")
else
    print("small", value)
end
)LUA");
    }

    SECTION("nested returns stay inside their function") {
        CheckProduction(R"LUA(
local function choose(flag)
    local value = 12
    if value * value >= 67 then
        if flag then
            return "inner"
        end
    end
    return "outer"
end
print(choose(true), choose(false))
)LUA");
    }

    SECTION("RecoverInline constant condition") {
        integration_test::CheckWithFlags(
            R"LUA(
local function get()
    return ({ x = 1 }).x
end
local a = get()
if not get() then
    print(a)
end
)LUA",
            DecompilerFlags::RecoverInline, {2}, {1}, kGlobalsDriver
        );
    }

    SECTION("scope and control transfer survive folding") {
        CheckProduction(R"LUA(
local flag = true
if flag then
    local inner = 1
    print(inner)
end
local function stop()
    if flag then
        return "early"
    end
    print("unreachable")
end
print(stop())
)LUA");
    }
}

TEST_CASE("Integration: loop-body locals captured by closures stay per-iteration", "[Decompiler][Loops][Capture][Integration][Rosetta]") {
    constexpr std::array<int, 3> kIterations = {3, 4, 5};
    constexpr std::array<int, 2> kMultipliers = {2, 3};
    constexpr std::array<int, 2> kSkips = {2, 3};

    for (const int count : kIterations) {
        for (const int multiplier : kMultipliers) {
            for (const int skip : kSkips) {
                DYNAMIC_SECTION("numeric for " << count << "x" << multiplier << " skip " << skip) {
                    CheckProduction(Fill(
                        R"LUA(
local closures = {}
for i = 1, ${COUNT} do
    local j = i * ${MULT}
    if i % ${SKIP} ~= 0 then
        closures[#closures + 1] = function() return i + j end
    end
end
local results = {}
for _, closure in ipairs(closures) do results[#results + 1] = closure() end
print(table.concat(results, ","))
)LUA",
                        {{"${COUNT}", std::to_string(count)}, {"${MULT}", std::to_string(multiplier)}, {"${SKIP}", std::to_string(skip)}}
                    ));
                }
            }
        }
    }

    SECTION("captured loop local after earlier loops reuse its name") {
        // Register/debug-name reuse across disjoint loop scopes: a later body local with the same
        // name as an earlier loop variable must still be a fresh per-iteration binding.
        constexpr std::array<std::string_view, 3> kNames = {"j", "slot", "carry"};
        for (const auto name : kNames) {
            DYNAMIC_SECTION("name " << name) {
                CheckProduction(Fill(
                    R"LUA(
local out = {}
for i = 1, 4 do
    for ${NAME} = 1, 4 do
        if ${NAME} > i then break end
        if (i + ${NAME}) % 2 == 1 then continue end
        table.insert(out, i * 10 + ${NAME})
    end
    if i == 3 then continue end
    table.insert(out, -i)
end
print(table.concat(out, ","))

local function accumulate(n)
    local i, total = 0, 0
    while i < n do
        i += 1
        if i % 3 == 0 then continue end
        if total > 20 then break end
        total += i
    end
    return i, total
end
print(accumulate(5), accumulate(100))

local closures = {}
for i = 1, 3 do
    local ${NAME} = i * 2
    if i == 2 then continue end
    table.insert(closures, function() return i + ${NAME} end)
end
local results = {}
for _, closure in closures do table.insert(results, closure()) end
print(table.concat(results, ","))
)LUA",
                    {{"${NAME}", name}}
                ));
            }
        }
    }

    SECTION("while loop local") {
        CheckProduction(R"LUA(
local closures = {}
local i = 0
while i < 4 do
    i += 1
    local j = i * 3
    closures[i] = function() return i + j end
end
local results = {}
for _, closure in ipairs(closures) do results[#results + 1] = closure() end
print(table.concat(results, ","))
)LUA");
    }

    SECTION("repeat loop local") {
        CheckProduction(R"LUA(
local closures = {}
local i = 0
repeat
    i += 1
    local j = i * 2
    closures[i] = function() return i + j end
until i >= 4
local results = {}
for _, closure in ipairs(closures) do results[#results + 1] = closure() end
print(table.concat(results, ","))
)LUA");
    }

    SECTION("generic for local") {
        CheckProduction(R"LUA(
local closures = {}
for _, value in ipairs({ 2, 4, 6, 8 }) do
    local scaled = value * 3
    closures[#closures + 1] = function() return value + scaled end
end
local results = {}
for _, closure in ipairs(closures) do results[#results + 1] = closure() end
print(table.concat(results, ","))
)LUA");
    }

    SECTION("captured table is fresh each iteration") {
        CheckProduction(R"LUA(
local closures = {}
for i = 1, 4 do
    local box = { n = i }
    closures[i] = function()
        box.n += 1
        return box.n
    end
end
print(closures[1](), closures[1](), closures[2](), closures[3](), closures[4]())
)LUA");
    }

    SECTION("two captured locals, one reassigned after capture") {
        CheckProduction(R"LUA(
local closures = {}
for i = 1, 4 do
    local a, b = i, i * 10
    closures[i] = function()
        a += 1
        return a + b
    end
end
print(closures[1](), closures[1](), closures[2](), closures[3](), closures[4]())
)LUA");
    }

    SECTION("while body local mutated inside a nested repeat stays per-iteration") {
        // The repeat's header merges the value written before it, so a merge there must not be read
        // as the outer loop carrying the binding: declaring it above the while shares one cell
        // between every iteration's closures.
        constexpr std::array<int, 2> kLimits = {2, 3};
        for (const int limit : kLimits) {
            DYNAMIC_SECTION("limit " << limit) {
                CheckProduction(Fill(
                    R"LUA(
local makers = {}
local x = 0
while x < 3 do
    x += 1
    local w = x
    repeat
        local r = w * 100
        makers[#makers + 1] = function() return r + w end
        w -= 1
    until w <= x - ${LIMIT}
end
local sums = {}
for i, f in ipairs(makers) do sums[i] = f() end
print(table.concat(sums, ","))
)LUA",
                    {{"${LIMIT}", std::to_string(limit)}}
                ));
            }
        }
    }

    SECTION("while body local written by its closure survives a continue") {
        // The declaration has to stay in the loop body: hoisting it above the loop gives every
        // iteration's closure one shared cell, so the first call reads a later iteration's value.
        constexpr std::array<int, 3> kSkips = {1, 2, 3};
        for (const int skip : kSkips) {
            DYNAMIC_SECTION("continue at " << skip) {
                CheckProduction(Fill(
                    R"LUA(
local closures = {}
local w = 0
while w < 4 do
    w += 1
    local cell = w * 10
    if w == ${SKIP} then continue end
    closures[w] = function()
        cell += 1
        return cell, w
    end
end
local order = {}
for i = 1, w do
    if closures[i] then order[#order + 1] = closures[i] end
end
print(order[1](), order[1](), order[2](), order[3](), w)
)LUA",
                    {{"${SKIP}", std::to_string(skip)}}
                ));
            }
        }
    }
}

TEST_CASE("Integration: a method's receiver stays named inside for-loop headers", "[Decompiler][Class][Interpolation][Integration][Rosetta]") {
    constexpr std::array<std::string_view, 3> kFields = {"items", "entries", "slots"};
    for (const auto field : kFields) {
        DYNAMIC_SECTION("field " << field) {
            CheckProduction(Fill(
                R"LUA(
local Holder = {}
Holder.__index = Holder
function Holder.new(${FIELD})
    return setmetatable({ ${FIELD} = ${FIELD} }, Holder)
end
function Holder:rendered()
    local lines = {}
    for index, entry in ipairs(self.${FIELD}) do
        lines[index] = ("%d:%s"):format(index, entry.kind)
    end
    return table.concat(lines, ",")
end
function Holder.counted(this)
    local total = 0
    for index = 1, #this.${FIELD} do
        total += index
    end
    return total
end
local holder = Holder.new({ { kind = "a" }, { kind = "b" }, { kind = "c" } })
print(holder:rendered(), holder.counted(holder))
)LUA",
                {{"${FIELD}", field}}
            ));
        }
    }
}

TEST_CASE("Integration: a named closure stored into its own field does not shadow the table", "[Decompiler][Closures][Integration][Rosetta]") {
    constexpr std::array<std::pair<std::string_view, std::string_view>, 3> kNames = {
        std::pair{"inspect"sv, "inspect"sv},
        std::pair{"render"sv, "render"sv},
        std::pair{"module"sv, "describe"sv},
    };
    for (const auto &[table, field] : kNames) {
        DYNAMIC_SECTION("table " << table << " field " << field) {
            CheckProduction(Fill(
                R"LUA(
local ${TABLE} = { Options = { depth = 2 } }
function ${TABLE}.${FIELD}(root, options)
    local chosen = options or ${TABLE}.Options
    return chosen.depth .. ":" .. tostring(root)
end
setmetatable(${TABLE}, {
    __call = function(_, root, options) return ${TABLE}.${FIELD}(root, options) end,
})
print(${TABLE}(${TABLE}.${FIELD}("x")))
)LUA",
                {{"${TABLE}", table}, {"${FIELD}", field}}
            ));
        }
    }

    SECTION("a self-referential named closure keeps its declaration") {
        CheckProduction(R"LUA(
local walk = {}
function walk.walk(n)
    if n <= 0 then return 0 end
    return 1 + walk.walk(n - 1)
end
print(walk.walk(4))
)LUA");
    }
}

TEST_CASE("Integration: a value diamond in a table constructor keeps the following statements", "[Decompiler][Conditioner][Integration][Rosetta]") {
    // Reduced from a rosetta generated program: the second field's short-circuit inside an
    // interpolated string becomes a value diamond, and lifting it as a statement `if` used to hand
    // the rest of the chunk to the diamond's arm (the call and prints after it never ran).
    constexpr std::array<std::string_view, 3> kFields = {"y", "tail", "extra"};
    for (const auto field : kFields) {
        DYNAMIC_SECTION("field " << field) {
            CheckProduction(Fill(
                R"LUA(
local function take(value)
    print("take", value)
    return 1, 2
end
do
    local n = string.len((`end{nil}\{x}{(-1 / 0)}`):sub(1, 3))
    local table_ = {[1.5] = (string.format("%s|%g", "nil", 10) .. n), ["1abc"] = ((3 + 255) - 2)}
    local box = {x = (not (7 > n) and (1e-7 <= 1.7976931348623157e308)), ${FIELD} = `end{(false and "s" or (0 / 0))}{(0 / 0)}`}
    if box.x then
    end
    local first, second = take(false and false)
    print(first, second, box.x, tostring(box.${FIELD}))
    print(table_["1abc"], n)
end
)LUA",
                {{"${FIELD}", field}}
            ));
        }
    }
}

TEST_CASE("Integration: a materialised and-chain keeps its value inside a loop", "[Decompiler][Conditioner][Integration][Rosetta]") {
    // Reduced from rosetta generated programs: `((x and false) and y)` materialises the short-circuit
    // value in a register and tests it, so the test's join merges that value. Lifted as a statement
    // guard, the chain handed the loop body to the arm that keeps the value and dropped the false
    // store, so the printed argument became the nan operand instead of `false`.
    constexpr std::array<std::string_view, 3> kOperators = {"and", "and", "or"};
    constexpr std::array<std::string_view, 3> kTails = {"(if nil then \"s\" else 0)", "5", "total"};

    for (const auto op : kOperators) {
        for (const auto tail : kTails) {
            DYNAMIC_SECTION("chain " << op << " tail " << tail) {
                CheckProduction(Fill(
                    R"LUA(
local function emit(tag, ...)
    print(tag, ...)
end
local total = 0
repeat
    total += 1
    emit("chain", (if 0 then (((0 / 0) ${OP} false) ${OP} ${TAIL}) else 2))
    emit("rest", total)
until total >= 3
)LUA",
                    {{"${OP}", op}, {"${TAIL}", tail}}
                ));
            }
        }
    }

    SECTION("constant short-circuit link followed by the loop body") {
        for (const auto &[left, middle] : std::array<std::pair<std::string_view, std::string_view>, 3>{
                 std::pair{"true"sv, "true"sv}, std::pair{"true"sv, "false"sv}, std::pair{"false"sv, "true"sv}
             }) {
            DYNAMIC_SECTION("left " << left << " middle " << middle) {
                CheckProduction(Fill(
                    R"LUA(
local total = 0
local seen = {}
repeat
    total += 1
    local value = not ((${LEFT} or ${MIDDLE}) and false or ((0 / 0) or (0 / 0)))
    for index = 3, 1 do
    end
    seen[#seen + 1] = tostring(value)
    print("value", total, value)
until total >= 3
print(table.concat(seen, ","))
)LUA",
                    {{"${LEFT}", left}, {"${MIDDLE}", middle}}
                ));
            }
        }
    }
}

TEST_CASE("Integration: table constructor elements are evaluated in source order", "[Decompiler][EvaluationOrder][Integration][Rosetta]") {
    constexpr std::array<int, 3> kStarts = {1, 10, 100};
    constexpr std::array<int, 2> kDeltas = {10, 7};

    for (const int start : kStarts) {
        for (const int delta : kDeltas) {
            for (int position = 1; position <= 3; ++position) {
                DYNAMIC_SECTION("call at position " << position << " start " << start << " delta " << delta) {
                    std::string elements;
                    for (int field = 1; field <= 4; ++field) {
                        if (field > 1)
                            elements += ", ";
                        elements += field == position ? "bump()" : "n";
                    }
                    CheckProduction(Fill(
                        R"LUA(
local n = ${START}
local function bump()
    n += ${DELTA}
    return n
end
local values = { ${ELEMENTS} }
print(values[1], values[2], values[3], values[4], n)
)LUA",
                        {{"${START}", std::to_string(start)}, {"${DELTA}", std::to_string(delta)}, {"${ELEMENTS}", elements}}
                    ));
                }
            }
        }
    }

    SECTION("keyed constructor fields") {
        CheckProduction(R"LUA(
local n = 5
local function bump()
    n += 10
    return n
end
local values = { before = n, during = bump(), after = n }
print(values.before, values.during, values.after, n)
)LUA");
    }

    SECTION("constructor element reads a mutated table") {
        CheckProduction(R"LUA(
local box = { value = 3 }
local function bump()
    box.value += 4
    return box.value
end
local values = { box.value, bump(), box.value }
print(values[1], values[2], values[3], box.value)
)LUA");
    }

    SECTION("call arguments are evaluated left to right") {
        CheckProduction(R"LUA(
local n = 2
local function bump()
    n += 10
    return n
end
print(n, bump(), n)
print(n + bump(), n)
)LUA");
    }

    SECTION("multiple calls in one constructor") {
        CheckProduction(R"LUA(
local n = 0
local function bump()
    n += 1
    return n
end
local values = { n, bump(), bump(), n, bump() }
print(values[1], values[2], values[3], values[4], values[5], n)
)LUA");
    }

    SECTION("nested constructor argument order") {
        CheckProduction(R"LUA(
local n = 1
local function bump()
    n += 2
    return n
end
local values = { { n, bump() }, { n, bump(), n } }
print(values[1][1], values[1][2], values[2][1], values[2][2], values[2][3], n)
)LUA");
    }
}

TEST_CASE("Integration: shuffled forward jump before FORNLOOP lifts the loop body", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // Hard-tier O1g1+x2 bytecode for cases/contextual_keywords.luau: blocks are laid out so the
    // numeric-for body jump sits immediately before FORNLOOP. It must lift as body control flow,
    // and every shuffled latch must still pair with its FORNPREP as a numeric for.
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_for_loop.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(result.decompilationOutput.find("limit") == std::string::npos);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 1}, "math.randomseed(0)");
}

TEST_CASE("Integration: FORNLOOP laid out before its FORNPREP keeps the chunk", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // Hard-tier shuffled bytecode: the latch precedes its prep, the back-edge lands on JUMP glue, and the
    // prep's exit reaches the latch's fall-through only through more glue. Mispairing emptied the chunk.
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_for_latch_before_prep.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK(result.decompilationOutput.find(" = 1, 3 do") != std::string::npos);
}

TEST_CASE("Integration: shuffled FORGLOOP jumping forward still feeds the loop variables", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // cases/operators.luau at O1g0+x2 with only block shuffling: the inner FORGLOOP jumps forward to its body
    // and the prep shares a block with the table setup, whose constant loads used to shadow the loop variables.
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_forg_latch_before_body.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 0}, "math.randomseed(0)");
}

TEST_CASE("Integration: opaque predicates jumping into a loop body do not hide the loop", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // a collatz `while true` at O2g2+x7: always-one-way branches on constant scratch registers guard junk that
    // jumps into the loop past its header, so the loop is irreducible until those dead edges are folded away
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/opaque_predicate_loop_entry.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
    REQUIRE(result.resultCode == DecompileResult::Success);
    CHECK((result.decompilationOutput.find("while ") != std::string::npos || result.decompilationOutput.find("repeat") != std::string::npos));
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{2, 2}, "math.randomseed(0)");
}

TEST_CASE("Integration: block-shuffled chunks lift like the compiler's layout", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // cases/scopes.luau, control_flow.luau and strings.luau at O1g0+x2 with only block shuffling: an elseif chain
    // inside a loop, a while whose body falls into its header, and a constant select glued across chains
    fuzz::EnableLuauFlags();
    for (const char *fixture : {"shuffled_elseif_chain_in_loop", "shuffled_latch_falls_into_header", "shuffled_value_select"}) {
        INFO(fixture);
        std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/" + fixture + ".luauc", std::ios::binary);
        REQUIRE(input);
        const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
        REQUIRE_FALSE(bytecode.empty());

        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
        REQUIRE(result.resultCode == DecompileResult::Success);
        integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 0}, "math.randomseed(0)");
    }
}

TEST_CASE("Integration: a scrambled block order keeps every loop's own exits and latches", "[Decompiler][HardTier][Loops][Integration]") {
    // nested loops at O0g0 with their blocks shuffled, some of them stored twice
    fuzz::EnableLuauFlags();
    for (const char *fixture : {"relaid_layout_a",
                                "relaid_layout_b",
                                "relaid_layout_c",
                                "relaid_duplicates_a",
                                "relaid_duplicates_b",
                                "relaid_duplicates_c",
                                "relaid_nested_a",
                                "relaid_nested_b"}) {
        INFO(fixture);
        std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/" + fixture + ".luauc", std::ios::binary);
        REQUIRE(input);
        const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
        REQUIRE_FALSE(bytecode.empty());

        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
        REQUIRE(result.resultCode == DecompileResult::Success);
        integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{0, 0}, "math.randomseed(0)");
    }
}

TEST_CASE("Integration: junk around loops and branches lifts like the plain program", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // control_flow at O2g1+x4 (opaque predicates, glue jumps shared across chains, latches into shuffled bodies),
    // control_flow at O1g0+x2 (a NOP between FORNPREP and the body the latch resumes past) and iterators at
    // O0g0+x1 (a `while true` load that skips a NOP)
    fuzz::EnableLuauFlags();
    const std::pair<const char *, Luau::CompileOptions> fixtures[] = {
        {"opaque_shared_glue_elseif", Luau::CompileOptions{2, 1}},
        {"nop_between_prep_and_body", Luau::CompileOptions{1, 0}},
        {"loadb_skips_nop_while_true", Luau::CompileOptions{0, 0}},
        // closures at O2g1+x4: `fib = memoize(...)` writes a by-reference capture whose debug range the layout pass dropped
        {"cell_write_without_debug_range", Luau::CompileOptions{2, 1}},
        // upvalue_identity at O0g0 and O1g0+x2: per-iteration locals captured inside while/repeat bodies and
        // closed each iteration, whose header merges carry the register past the close
        {"per_iteration_captures", Luau::CompileOptions{0, 0}},
        {"per_iteration_captures_shuffled", Luau::CompileOptions{1, 0}},
        // control_flow and scopes at O1g2+x6: tests choosing between two copies of the same code, and exits that each
        // run their own copy of what follows
        {"duplicated_arms_and_exits", Luau::CompileOptions{1, 2}},
        {"duplicated_arms_scopes", Luau::CompileOptions{1, 2}},
    };
    for (const auto &[fixture, options] : fixtures) {
        INFO(fixture);
        std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/" + fixture + ".luauc", std::ios::binary);
        REQUIRE(input);
        const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
        REQUIRE_FALSE(bytecode.empty());

        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OmitFissionComments);
        REQUIRE(result.resultCode == DecompileResult::Success);
        integration_test::CheckOutput(bytecode, result.decompilationOutput, options, "math.randomseed(0)");
    }
}

TEST_CASE("Integration: a short-circuit and keeps the statement after its body", "[Decompiler][Conditioner][Integration][Rosetta]") {
    // O1g1+x2 bytecode for a loop whose body is `if A and B then X end; REST`. With the merge block
    // lost to the shuffle, REST used to be duplicated into both arms of `if A then ... else REST end`
    // (or run twice), so the trace diverges on the collected sum.
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_shortcircuit_and.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
    REQUIRE(result.resultCode == DecompileResult::Success);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 1}, "math.randomseed(0)");
}

TEST_CASE("Integration: OptimizeIR keeps a shuffled loop body after folding", "[Decompiler][OptimizeIR][Integration][Rosetta]") {
    // The FORNLOOP latch precedes the body in this layout, so SSA can bind a body use to the pre-loop
    // register. Constant propagation used to fold `i % 2 == 0` at i == 1 and delete the whole arm.
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_shortcircuit_and.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, DecompilerFlags::OptimizeIR);
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(result.decompilationOutput.find("if i % 2 == 0") != std::string::npos);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 1}, "math.randomseed(0)");
}

TEST_CASE("Integration: shuffled numeric-for body reaches the grid assignment", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // Hard-tier O1g1+x2 bytecode for rosetta mutant mut1-56. The numeric-for body is a shared block
    // with the outer loop's latch, so it must lift as a branch instead of ending in a bare `break`.
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_numeric_for_body.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
    REQUIRE(result.resultCode == DecompileResult::Success);
    INFO(result.decompilationOutput);
    CHECK(std::regex_search(result.decompilationOutput, std::regex(R"(\bv\d\[i\]\[j\] = )")));
    CHECK(result.decompilationOutput.find("\"S\"") != std::string::npos);
    CHECK(result.decompilationOutput.find("\"G\"") != std::string::npos);
}

TEST_CASE("Integration: shuffled numeric-for body keeps full-program parity", "[Decompiler][HardTier][Loops][Integration][Rosetta]") {
    // End-to-end guard for the O1g1+x2 shuffle of rosetta mutant mut1-56. Three defects showed up
    // here together, all now covered by dedicated unit-level fixes:
    //  1. the main chunk stopped lifting at the DIRECTIONS table because a FORGLOOP back-edge landed
    //     on a body-start block instead of its FORGPREP;
    //  2. `local top = self.items[1]` was inlined past `self.items[1] = ...`, so the heap `pop`
    //     returned the wrong element and the program errored;
    //  3. `if x == gx and y == gy then ... end` followed by the directions loop merged into
    //     `if ... else <directions> end`, skipping the loop whenever only one coordinate matched.
    // The recompiled output must now match the original bytecode's trace exactly (same path, same
    // visited cell count, same prints).
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/shuffled_numeric_for_body.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
    REQUIRE(result.resultCode == DecompileResult::Success);
    // the whole main chunk must survive the shuffled layout, not stop at the first closures
    CHECK(result.decompilationOutput.find("findPath") != std::string::npos);
    CHECK(result.decompilationOutput.find("found a path of") != std::string::npos);
    CHECK(result.decompilationOutput.find("no path") != std::string::npos);
    integration_test::CheckOutput(bytecode, result.decompilationOutput, Luau::CompileOptions{1, 1}, "math.randomseed(0)");
}

TEST_CASE("Integration: a repeat-until disjunction keeps the code after the loop", "[Decompiler][Loops][Integration][Rosetta]") {
    // `until a or not (<literal> or b)` lowers as two exit tests sharing one exit block, and the test
    // on the literal constant branches onto the bare jump that feeds the back-edge. That dead arm made
    // the bridge look reachable from two different tests, so the analyzer kept the loop classified as a
    // while; the lifter then inlined the whole remainder of the chunk into one arm of the exit test --
    // and lifted it a second time after the loop.
    constexpr std::array<std::string_view, 2> kLiterals = {"false"sv, "nil"sv};
    constexpr std::array<std::string_view, 2> kOtherOperands = {"0 / 0"sv, "1"sv};
    constexpr std::array<std::string_view, 2> kGuards = {"(0 / 0) ~= (0 / 0)"sv, "(0 / 0) <= 1"sv};
    constexpr std::string_view kMarker = "\"after\"";

    fuzz::EnableLuauFlags();
    for (const auto literal : kLiterals) {
        for (const auto other : kOtherOperands) {
            for (const auto guard : kGuards) {
                DYNAMIC_SECTION("until literal " << literal << " other " << other << " guard " << guard) {
                    const auto source = Fill(
                        R"LUA(
local hits = 0
local function tally(n)
    hits += n
    return hits
end
if ${GUARD} then
    repeat
        tally(1)
        for i = 1, 4 do
        end
    until hits >= 3 or not (${LITERAL} or ${OTHER})
    if (true and nil) then
        hits += 100
    end
end
local Class = {}
Class.__index = Class
function Class.new(x) return setmetatable({x = x}, Class) end
function Class:get() return self.x end
function Class:add(n) self.x += n return self end
local first = Class.new(-1)
print("after", hits, first:get(), first:add(2):get())
)LUA",
                        {{"${GUARD}", guard}, {"${LITERAL}", literal}, {"${OTHER}", other}}
                    );
                    for (const int optimization : {0, 1, 2}) {
                        for (const int debug : {1, 2}) {
                            const Luau::CompileOptions options{optimization, debug};
                            const auto bytecode = Luau::compile(source, options);
                            REQUIRE_FALSE(bytecode.empty());
                            REQUIRE(bytecode.front() != '\0');
                            Decompiler decompiler;
                            const auto result = decompiler.DecompileVanillaBytecode(bytecode, kProductionFlags);
                            INFO("O" << optimization << " D" << debug << "\n" << source << "\n" << result.decompilationOutput);
                            REQUIRE(result.resultCode == DecompileResult::Success);
                            // the statement after the loop belongs to the chunk, not to the loop body
                            size_t occurrences = 0;
                            for (auto at = result.decompilationOutput.find(kMarker); at != std::string::npos;
                                 at = result.decompilationOutput.find(kMarker, at + 1))
                                ++occurrences;
                            CHECK(occurrences == 1);
                            integration_test::CheckOutput(bytecode, result.decompilationOutput, options, "math.randomseed(0)", kGlobalsDriver);
                        }
                    }
                }
            }
        }
    }
}

TEST_CASE("Integration: renaming a local never rewrites a constructor field key", "[Decompiler][Rename][Declaration][Integration][Rosetta]") {
    // Naming a local after the property it is read from (`local y = math.huge` -> `huge`) rewrote every
    // identifier matching the old local name in the scope, including the literal key of a constructor
    // field (`{ y = 2 }`), so the table ended up with a `huge` field and lost `y`.
    constexpr std::array<std::pair<std::string_view, std::string_view>, 3> kSources = {
        std::pair{"y"sv, "math.huge"sv}, std::pair{"pi"sv, "math.pi"sv}, std::pair{"clock"sv, "os.clock"sv}
    };
    for (const auto &[localName, source] : kSources) {
        DYNAMIC_SECTION("local " << localName << " from " << source) {
            CheckProduction(Fill(
                R"LUA(
local x, ${NAME} = 10, ${SOURCE}
local rec = { x = 1, ${NAME} = 2, ["two words"] = 3, [10] = 4 }
local keys = {}
for key in pairs(rec) do
    table.insert(keys, tostring(key))
end
table.sort(keys)
print("keys", table.concat(keys, ","), x, rec[${KEY}] == 2, ${NAME} == ${SOURCE})
)LUA",
                {{"${NAME}", localName}, {"${SOURCE}", source}, {"${KEY}", std::string{"\""} + std::string{localName} + "\""}}
            ));
        }
    }
}

TEST_CASE("Corpus: rosetta generated programs keep parity", "[Corpus][Integration][Rosetta]") {
    // Fixed corpus gate for changes that re-lift `or`/short-circuit conditions. Generate it with
    // `rosetta gen <seed>` + `rosetta compile <seed> --profile O<opt>g<dbg>`, one .bc per profile.
    const auto corpusDirectory = EnvironmentVariable("FISSION_OR_CHAIN_CORPUS");
    if (!corpusDirectory)
        SKIP("set FISSION_OR_CHAIN_CORPUS to a directory of <seed>_O<opt>g<dbg>.bc files");
    fuzz::EnableLuauFlags();
    std::vector<std::filesystem::path> files;
    for (const auto &entry : std::filesystem::directory_iterator(*corpusDirectory))
        if (entry.is_regular_file() && entry.path().extension() == ".bc")
            files.push_back(entry.path());
    std::sort(files.begin(), files.end());
    REQUIRE_FALSE(files.empty());
    std::vector<std::string> failures;
    size_t checked = 0;
    for (const auto &file : files) {
        const std::string stem = file.stem().string();
        const auto marker = stem.rfind("_O");
        if (marker == std::string::npos || stem.size() < marker + 5) {
            failures.push_back(stem + " (name)");
            continue;
        }
        const std::string profile = stem.substr(marker + 1);
        const int optimization = profile[1] - '0';
        const int debug = profile[3] - '0';
        std::ifstream input(file, std::ios::binary);
        const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
        if (!input || bytecode.empty()) {
            failures.push_back(stem + " (read)");
            continue;
        }
        Decompiler decompiler;
        const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
        if (result.resultCode != DecompileResult::Success) {
            failures.push_back(stem + " (decompile)");
            continue;
        }
        const Luau::CompileOptions options{optimization, debug};
        const auto reconstructed = Luau::compile(result.decompilationOutput, options);
        if (reconstructed.empty() || reconstructed.front() == '\0') {
            failures.push_back(stem + " (recompile)");
            continue;
        }
        ++checked;
    }
    WARN("checked " << checked << " files, failures: " << failures.size());
    for (const auto &failure : failures)
        WARN("failed: " << failure);
    const auto baselinePath = EnvironmentVariable("FISSION_OR_CHAIN_BASELINE");
    if (baselinePath) {
        std::ifstream baseline{*baselinePath};
        REQUIRE(baseline);
        std::vector<std::string> expected;
        for (std::string line; std::getline(baseline, line);)
            if (!line.empty())
                expected.push_back(line);
        std::sort(expected.begin(), expected.end());
        std::sort(failures.begin(), failures.end());
        CHECK(failures == expected);
    }
    REQUIRE(checked > 0);
}

TEST_CASE("Integration: a block-scoped local function does not capture a same-named global", "[Decompiler][Scope][Integration][Rosetta]") {
    // rosetta mutant mut1-148 of value_chains, profile O2g1: the compiler unrolled a one-iteration
    // loop, and the `local function` inside it landed in a register a preceding generic-for had
    // already written. The debug name survived unchanged, so in the emitted source the hoisted local
    // swallowed the program's later reads of a global of the same name and two statements that had to
    // raise ran instead. The global is installed by the environment so the original still returns
    // cleanly: a leaking local then prints its own value where the global's is expected.
    for (const auto name : {"pick"sv, "probe"sv, "tag"sv}) {
        const auto environment = Replace("${NAME} = function(...) return 'global' end", "${NAME}", name);

        DYNAMIC_SECTION("generic-for warmup, global " << name) {
            integration_test::CheckWithFlags(
                Fill(
                    R"LUA(
local cases = { 1, 2, 3 }
for index, value in cases do
	print(index, value)
end
for _ = 1, 1 do
	local function ${NAME}(a, b, c)
		return "local"
	end
	print(${NAME}(1, 2, 3))
end
print(${NAME}(4, 5, 6))
)LUA",
                    {{"${NAME}", name}}
                ),
                kProductionFlags, {0, 1, 2}, {1, 2}, "", environment
            );
        }

        DYNAMIC_SECTION("table loop warmup after a printed local, global " << name) {
            integration_test::CheckWithFlags(
                Fill(
                    R"LUA(
local values = { 1, 2, 3 }
for _, value in values do
	print(value)
end
local first = 10
print(first)
for _ = 1, 1 do
	local function ${NAME}(a, b, c)
		return "local"
	end
	print(${NAME}(1, 2, 3))
end
print(${NAME}(4, 5, 6))
)LUA",
                    {{"${NAME}", name}}
                ),
                kProductionFlags, {0, 1, 2}, {1, 2}, "", environment
            );
        }
    }
}

TEST_CASE("Integration: a deep chain over an upvalue is recovered instead of refused", "[Decompiler][Closures][Nesting][Integration][Rosetta]") {
    // A legitimately deep lexical chain whose capture is an upvalue of the enclosing function. The
    // shipped guard refuses it; the retry has to share the proto bodies so the unfolding stays linear
    // and every level still writes the same cell.
    constexpr int kDepth = 40;
    std::string source = "local function outer(root)\n    local function chain()\n";
    for (int level = 0; level < kDepth; ++level) {
        const std::string pad(static_cast<size_t>(4 * (level + 2)), ' ');
        source += pad + "local function c" + std::to_string(level) + "()\n";
        source += pad + "    root += 1\n";
    }
    const std::string innermostPad(static_cast<size_t>(4 * (kDepth + 1)), ' ');
    source += innermostPad + "    return root + " + std::to_string(kDepth) + "\n";
    source += innermostPad + "end\n";
    for (int level = kDepth - 2; level >= 0; --level) {
        const std::string pad(static_cast<size_t>(4 * (level + 2)), ' ');
        source += pad + "    return c" + std::to_string(level + 1) + "() + 1\n";
        source += pad + "end\n";
    }
    source += "        return c0()\n    end\n    return chain(), chain(), root\nend\nprint(outer(1))\n";

    integration_test::CheckWithFlags(source, kProductionFlags, {0, 1, 2}, {1, 2});
}

TEST_CASE("Integration: a deep register-local chain is recovered and congruent", "[Decompiler][Closures][Nesting][Integration][Rosetta]") {
    // The same chain shape, but the captured variable is a register-named local of the chunk. The
    // retry makes the declaration authoritative (a one-element cell) and rewrites later reads through
    // it, so the output must be congruent rather than a stale value.
    constexpr int kDepth = 40;
    std::string source = "local root = 1\nlocal function chain()\n";
    for (int level = 0; level < kDepth; ++level) {
        const std::string pad(static_cast<size_t>(4 * (level + 1)), ' ');
        source += pad + "local function c" + std::to_string(level) + "()\n";
        source += pad + "    root += 1\n";
    }
    const std::string innermostPad(static_cast<size_t>(4 * kDepth), ' ');
    source += innermostPad + "    return root + " + std::to_string(kDepth) + "\n";
    source += innermostPad + "end\n";
    for (int level = kDepth - 2; level >= 0; --level) {
        const std::string pad(static_cast<size_t>(4 * (level + 1)), ' ');
        source += pad + "    return c" + std::to_string(level + 1) + "() + 1\n";
        source += pad + "end\n";
    }
    source += "    return c0()\nend\nprint(chain(), chain(), root)\n";

    fuzz::EnableLuauFlags();
    for (int optimization : {2}) {
        for (int debug : {1, 2}) {
            const Luau::CompileOptions options{optimization, debug};
            const auto bytecode = Luau::compile(source, options);
            REQUIRE_FALSE(bytecode.empty());
            Decompiler decompiler;
            const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
            REQUIRE(result.resultCode == DecompileResult::Success);
            integration_test::CheckOutput(bytecode, result.decompilationOutput, options);
        }
    }
}

TEST_CASE("Integration: a closure's dead local does not shadow a later global", "[Decompiler][Scoping][Integration][Rosetta]") {
    // The free name is declared as a dead local inside an inline-able closure, then assigned as a
    // global after it. Folding the branch into an if-expression used to rebuild the assignment target
    // and drop its global flag, so the hoister declared a local and the global write vanished.
    const auto source = R"LUA(local items = { 1, 2 }
local _ = (function()
    local value
end)()
if #items > 1 then
    value = "\0"
else
    value = "few"
end
print(value)
print(items[1], #items))LUA";

    integration_test::CheckWithFlags(source, kProductionFlags, {0, 1, 2}, {1, 2});
}

TEST_CASE("Integration: a spread call keeps every value in a table constructor", "[Decompiler][Tables][Integration][Rosetta]") {
    // A call in the final constructor position spreads all its results into consecutive slots. A
    // lifted 't[i] = f()' store would keep only the first result; the tail values must survive.
    const auto source = R"LUA(local function tail(...)
    return ...
end
local function build()
    local c = { [1.5] = "s", "a", (if true then -0 else 2.5e-3), { 1, "n" }, "b", tail(10, -0.5) }
    return c[5], c[6], c[1], c[2.5 == 2.5 and 1.5], #c
end
print(build()))LUA";

    integration_test::CheckWithFlags(source, kProductionFlags, {0, 1, 2}, {1, 2});
}

TEST_CASE("Integration: vector constants with empty statement slots decompile without crashing", "[Decompiler][Integration][Rosetta]") {
    // a vector constant makes the generator look for a `vector` binding across every statement, including a bare
    // `local`, a step-less numeric for and a generic for without state, whose expression slots are empty
    std::ifstream input(std::string(FISSION_SOURCE_DIR) + "/Fission.Tests/Fixtures/vector_constant_bare_slots.luauc", std::ios::binary);
    REQUIRE(input);
    const std::string bytecode{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
    REQUIRE_FALSE(bytecode.empty());

    fuzz::EnableLuauFlags();
    Decompiler decompiler;
    const auto result = decompiler.DecompileVanillaBytecode(bytecode, static_cast<DecompilerFlags>(0));
    CHECK(result.resultCode == DecompileResult::Success);
}