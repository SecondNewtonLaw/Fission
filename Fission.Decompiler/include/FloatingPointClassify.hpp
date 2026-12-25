//
// Floating-point classification for fast-math builds.
//

#pragma once

#include <bit>
#include <cmath>
#include <cstdint>

namespace Fission {
    // -ffast-math (-ffinite-math-only) folds std::isnan to false. Test the IEEE-754 bits instead.
    inline bool IsNaNDouble(double value) { return (std::bit_cast<uint64_t>(value) & 0x7fffffffffffffffULL) > 0x7ff0000000000000ULL; }

    // -ffast-math (-ffinite-math-only) folds std::isfinite to true. Test the exponent bits instead.
    inline bool IsFiniteDouble(double value) { return (std::bit_cast<uint64_t>(value) & 0x7ff0000000000000ULL) != 0x7ff0000000000000ULL; }

    // -ffast-math flags INFINITY as undefined (an error under -Werror). Spell the bits instead.
    inline constexpr double InfinityDouble = std::bit_cast<double>(0x7ff0000000000000ULL);

    // As the VM raises to a constant: these three exponents round and sign zeros otherwise than `pow`.
    inline double PowerByConstant(double base, double exponent) {
        if (exponent == 2.0)
            return base * base;
        if (exponent == 0.5)
            return std::sqrt(base);
        return exponent == 3.0 ? base * base * base : std::pow(base, exponent);
    }
} // namespace Fission
