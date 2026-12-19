//
// Created by Dottik on 19/12/2026.
//

#include "SafetyGuard.hpp"
#include <catch2/catch_test_macros.hpp>
#include <latch>
#include <thread>

TEST_CASE("Assertions keep throwing in a decompile that outlives another thread's", "[SafetyGuard]") {
    std::latch bothGuarded{2}, firstReleased{1};
    bool threw = false;
    std::thread first([&] {
        {
            Fission::ScopedThrowingAssertHandler guard;
            bothGuarded.arrive_and_wait();
        }
        firstReleased.count_down();
    });
    std::thread second([&] {
        Fission::ScopedThrowingAssertHandler guard;
        bothGuarded.arrive_and_wait();
        firstReleased.wait();
        try {
            ASSERT(false, "recovered");
        } catch (const Fission::DecompilerError &) {
            threw = true;
        }
    });
    first.join();
    second.join();
    REQUIRE(threw);
}
