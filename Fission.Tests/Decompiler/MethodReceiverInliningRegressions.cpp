// Integration coverage for a method declaration whose receiver register is named after the callee an
// O2 profile inlined into it. Luau inlines a call by reusing the caller's register for an unmodified
// local argument and keeps the callee's parameter name as that register's debug local, so the caller's
// first parameter can end up spelled like another parameter. A colon conversion is a rename of the
// first parameter, so it must not be applied when that name is shared: it would redirect the other
// parameter's uses to the receiver and the emitted function would return the wrong value.

#include "IntegrationTestSupport.hpp"

#include <string>
#include <string_view>
#include <utility>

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

    // The production decompiler's flags; rosetta runs O0-O2 at debug 1 (no local names) and debug 2.
    void CheckProduction(const std::string &source) { integration_test::CheckWithFlags(source, kProductionFlags, {0, 1, 2}, {1, 2}, "", "math.randomseed(0)"); }

    // `getiter` is small and pure enough for Luau's inliner and reuses the caller's argument register,
    // which is what copies the callee's parameter name onto the receiver. The names are the variant:
    // the callee's parameter and the module function's own parameters either collide or do not.
    constexpr auto kInlinedIteratorModule = R"LUA(
local module = {}

module.isarray = function(t)
    return #t > 0
end

local getiter = function(${CALLEE})
    if module.isarray(${CALLEE}) then
        return ipairs
    elseif type(${CALLEE}) == "table" then
        return pairs
    end
    error("expected table", 3)
end

function module.remove(${RECEIVER}, ${WANTED})
    local iter = getiter(${RECEIVER})
    for i, v in iter(${RECEIVER}) do
        if v == ${WANTED} then
            table.remove(${RECEIVER}, i)
            break
        end
    end
    return ${WANTED}
end

local items = { 1, 2, 3, 4 }
print("removed", module.remove(items, 3))
print("len", #items, items[1], items[2], items[3])
print("missing", module.remove(items, 99))
print("len", #items)
)LUA";
} // namespace

TEST_CASE("Integration: an inlined callee's parameter name never stands in for the receiver", "[Decompiler][Class][Integration][Rosetta]") {
    struct Names {
        std::string_view callee;
        std::string_view receiver;
        std::string_view wanted;
    };

    constexpr Names kNameSets[] = {
        // the reported regression: the inlined callee's parameter is spelled like the second parameter
        {"x", "t", "x"},
        {"acc", "input", "acc"},
        // and the shape that already worked keeps working: no name is shared
        {"value", "tbl", "wanted"},
    };

    for (const auto &names : kNameSets) {
        DYNAMIC_SECTION("callee parameter " << names.callee << " / module parameters " << names.receiver << ", " << names.wanted) {
            CheckProduction(Fill(kInlinedIteratorModule, {{"${CALLEE}", names.callee}, {"${RECEIVER}", names.receiver}, {"${WANTED}", names.wanted}}));
        }
    }
}
