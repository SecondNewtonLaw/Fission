//
// Created by Dottik on 22/12/2026.
//

#include "Analysis/PersistentMap.hpp"

#include <catch2/catch_test_macros.hpp>

#include <algorithm>
#include <cstdint>
#include <map>
#include <optional>
#include <random>
#include <vector>

namespace {
    uint8_t MarksOf(const int &value) { return static_cast<uint8_t>(value % 3 == 0 ? 1 : value % 3 == 1 ? 2 : 0); }

    using Map = Fission::PersistentMap<int, &MarksOf>;
    using Model = std::map<uint32_t, int>;

    bool Agrees(const Map &map, const Model &model, const std::vector<uint32_t> &keys) {
        return map.Empty() == model.empty() && std::ranges::all_of(keys, [&](const uint32_t key) {
                   const auto *held = map.Find(key);
                   const auto known = model.find(key);
                   return held ? known != model.end() && known->second == *held : known == model.end();
               });
    }
} // namespace

TEST_CASE("PersistentMap: copies keep what they held and agree with an ordinary map", "[PersistentMap]") {
    std::mt19937 random{20261222};
    const auto pick = [&](const uint32_t below) { return std::uniform_int_distribution<uint32_t>{0, below - 1}(random); };
    const std::vector<uint32_t> keys{0, 1, 2, 3, 5, 8, 13, 63, 64, 65, 1000, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF};
    std::vector<std::pair<Map, Model>> maps(6);
    for (int step = 0; step < 20000; ++step) {
        auto &[map, model] = maps[pick(6)];
        const auto &[other, otherModel] = maps[pick(6)];
        const uint32_t key = keys[pick(static_cast<uint32_t>(keys.size()))];
        const auto value = static_cast<int>(pick(9));
        switch (pick(12)) {
        case 0:
            map = other;
            model = Model{otherModel};
            break;
        case 1:
        case 2:
            map.Erase(key);
            model.erase(key);
            break;
        case 3: {
            const auto stays = [](const int mine, const int theirs) { return mine <= theirs; };
            const size_t before = model.size();
            std::erase_if(model, [&](const auto &entry) {
                const auto found = otherModel.find(entry.first);
                return found == otherModel.end() || !stays(entry.second, found->second);
            });
            REQUIRE(map.Intersect(other, stays) == (model.size() != before));
            break;
        }
        case 4: {
            const auto marks = static_cast<uint8_t>(pick(4));
            const auto goes = [&](const uint32_t at, const int held) { return ((at ^ static_cast<uint32_t>(held)) & 1) != 0; };
            map.EraseIf(marks, goes);
            std::erase_if(model, [&](const auto &entry) { return (marks == 0 || (MarksOf(entry.second) & marks)) && goes(entry.first, entry.second); });
            break;
        }
        case 5:
            map.Update(1, [](const int held) { return held == 3 ? std::optional{7} : std::nullopt; });
            for (auto &entry : model)
                entry.second = entry.second == 3 ? 7 : entry.second;
            break;
        case 6:
            REQUIRE(map.AnyOf(2, [&](const uint32_t at, int) { return at > key; }) == std::ranges::any_of(model, [&](const auto &entry) {
                        return MarksOf(entry.second) == 2 && entry.first > key;
                    }));
            break;
        case 7:
            REQUIRE(map.EqualTo(other, [](const int mine, const int theirs) { return mine == theirs; }) == (model == otherModel));
            break;
        default:
            map.Set(key, value);
            model.insert_or_assign(key, value);
            break;
        }
        for (const auto &[one, ones] : maps)
            REQUIRE(Agrees(one, ones, keys));
    }
}
