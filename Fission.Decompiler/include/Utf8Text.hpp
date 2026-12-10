//
// Created by Dottik on 10/12/2026.
//

#pragma once

#include <string>

namespace Fission {
    // Return a valid multi-byte UTF-8 sequence length, or zero.
    inline int ValidUtf8Length(const std::string &v, size_t i) {
        const size_t n = v.size();
        const auto at = [&](size_t k) { return static_cast<unsigned char>(v[k]); };
        const auto cont = [&](size_t k) { return k < n && (at(k) & 0xC0) == 0x80; };
        const unsigned char c = at(i);
        if (c < 0x80)
            return 0;
        if (c >= 0xC2 && c <= 0xDF)
            return cont(i + 1) ? 2 : 0;
        if (c == 0xE0)
            return (i + 2 < n && at(i + 1) >= 0xA0 && at(i + 1) <= 0xBF && cont(i + 2)) ? 3 : 0; // no overlong
        if (c >= 0xE1 && c <= 0xEC)
            return (cont(i + 1) && cont(i + 2)) ? 3 : 0;
        if (c == 0xED)
            return (i + 2 < n && at(i + 1) >= 0x80 && at(i + 1) <= 0x9F && cont(i + 2)) ? 3 : 0; // no surrogates
        if (c >= 0xEE && c <= 0xEF)
            return (cont(i + 1) && cont(i + 2)) ? 3 : 0;
        if (c == 0xF0)
            return (i + 3 < n && at(i + 1) >= 0x90 && at(i + 1) <= 0xBF && cont(i + 2) && cont(i + 3)) ? 4 : 0; // no overlong
        if (c >= 0xF1 && c <= 0xF3)
            return (cont(i + 1) && cont(i + 2) && cont(i + 3)) ? 4 : 0;
        if (c == 0xF4)
            return (i + 3 < n && at(i + 1) >= 0x80 && at(i + 1) <= 0x8F && cont(i + 2) && cont(i + 3)) ? 4 : 0; // <= U+10FFFF
        return 0; // lone continuation (0x80-0xBF), 0xC0/0xC1, 0xF5-0xFF
    }

    // Every non-ASCII byte belongs to a valid multi-byte sequence.
    inline bool IsValidUtf8(const std::string &v) {
        for (size_t i = 0; i < v.size();) {
            const int len = static_cast<unsigned char>(v[i]) < 0x80 ? 1 : ValidUtf8Length(v, i);
            if (len == 0)
                return false;
            i += static_cast<size_t>(len);
        }
        return true;
    }

    // The code point of the valid `len`-byte sequence at `i`.
    inline char32_t Utf8CodePoint(const std::string &v, const size_t i, const int len) {
        char32_t point = static_cast<unsigned char>(v[i]) & (0xFFu >> (len + 1));
        for (int k = 1; k < len; ++k)
            point = (point << 6) | (static_cast<unsigned char>(v[i + static_cast<size_t>(k)]) & 0x3Fu);
        return point;
    }

    // A C1 control, line/paragraph separator or BOM: printed raw it vanishes or breaks lines.
    inline bool IsUtf8Control(const char32_t point) { return point < 0xA0 || point == 0x2028 || point == 0x2029 || point == 0xFEFF; }

    // Whole-string UTF-8 text without C1 controls, line/paragraph separators or BOMs. Anything else is binary data and is escaped byte-for-byte,
    // so the emitted source stays ASCII and survives transports that re-encode text.
    inline bool IsUtf8Text(const std::string &v) {
        for (size_t i = 0; i < v.size();) {
            if (static_cast<unsigned char>(v[i]) < 0x80) {
                ++i;
                continue;
            }
            const int len = ValidUtf8Length(v, i);
            if (len == 0)
                return false;
            const auto b1 = static_cast<unsigned char>(v[i + 1]);
            const auto b2 = len > 2 ? static_cast<unsigned char>(v[i + 2]) : 0;
            if (static_cast<unsigned char>(v[i]) == 0xC2 && b1 < 0xA0)
                return false;
            if (static_cast<unsigned char>(v[i]) == 0xE2 && b1 == 0x80 && (b2 == 0xA8 || b2 == 0xA9))
                return false;
            if (static_cast<unsigned char>(v[i]) == 0xEF && b1 == 0xBB && b2 == 0xBF)
                return false;
            i += static_cast<size_t>(len);
        }
        return true;
    }
} // namespace Fission
