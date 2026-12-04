#pragma once

#include <cctype>
#include <string>
#include <unordered_set>

namespace Fission {
    // Luau keywords cannot be spelled as identifiers, so a debug name that happens to be one must
    // never reach the source generator verbatim. Keep this list in sync with SourceGenerator's
    // reserved-word check; it is duplicated here because the AST layer must not depend on the
    // generator.
    inline const std::unordered_set<std::string> &LuauReservedWords() {
        // Luau's contextual words (`continue`, `type`, `export`, ...) are legal identifiers; only the
        // classic Lua keywords cannot be spelled as one. Keep this identical to the generator's set.
        static const std::unordered_set<std::string> kReserved = {
            "and",   "break", "do",  "else", "elseif", "end",    "false", "for",  "function", "if",    "in",
            "local", "nil",   "not", "or",   "repeat", "return", "then",  "true", "until",    "while",
        };
        return kReserved;
    }

    inline bool IsLuauReservedWord(const std::string &name) { return LuauReservedWords().contains(name); }

    // A string that can be emitted as a Luau identifier: non-empty, ASCII alphanumeric/underscore,
    // not starting with a digit, and not a keyword.
    inline bool IsValidLuauIdentifier(const std::string &name) {
        if (name.empty() || std::isdigit(static_cast<unsigned char>(name.front())))
            return false;
        for (const char c : name)
            if (!std::isalnum(static_cast<unsigned char>(c)) && c != '_')
                return false;
        return !IsLuauReservedWord(name);
    }

    // Turn a hostile debug name into something the generator can emit. Valid names are preserved
    // exactly; otherwise illegal bytes become underscores and keywords gain a trailing underscore.
    // The fallback keeps a name that sanitizes to only underscores from collapsing to an empty or
    // ambiguous binding.
    inline std::string SanitizeLuauIdentifier(const std::string &name, const std::string &fallback) {
        std::string sanitized;
        sanitized.reserve(name.size());
        for (const char c : name)
            sanitized.push_back((std::isalnum(static_cast<unsigned char>(c)) || c == '_') ? c : '_');
        if (sanitized.empty() || std::isdigit(static_cast<unsigned char>(sanitized.front())) || sanitized.find_first_not_of('_') == std::string::npos)
            sanitized = fallback + sanitized;
        while (IsLuauReservedWord(sanitized))
            sanitized.push_back('_');
        return sanitized;
    }
} // namespace Fission
