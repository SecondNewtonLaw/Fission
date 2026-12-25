//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"

#include <charconv>
#include <cmath>
#include <cstdlib>
#include <memory>
#include <optional>
#include <string>
#include <variant>

namespace Fission {

// What Luau's operators give for literals: only numbers, strings, booleans and nil, on which none of them runs a metamethod.
struct LiteralValues {
    using Constant = std::variant<std::monostate, bool, double, std::string>;

    static bool Truthy(const Constant &value) {
        if (std::holds_alternative<std::monostate>(value))
            return false;
        if (const auto *boolean = std::get_if<bool>(&value))
            return *boolean;
        return true;
    }

    static std::shared_ptr<Expression> Literal(const Constant &value) {
        if (const auto *number = std::get_if<double>(&value))
            return MakeShared<NumberLiteralNode>(*number);
        if (const auto *boolean = std::get_if<bool>(&value))
            return MakeShared<BooleanLiteralNode>(*boolean);
        if (const auto *text = std::get_if<std::string>(&value))
            return MakeShared<StringLiteralNode>(*text);
        return MakeShared<NilLiteralNode>();
    }

    // Empty for all but a number, string, boolean or nil literal.
    static std::optional<Constant> ConstantOf(const std::shared_ptr<Expression> &expression) {
        if (const auto number = AsLiteral<NumberLiteralNode>(expression))
            return Constant{number->value};
        if (const auto text = AsLiteral<StringLiteralNode>(expression))
            return Constant{text->value};
        if (const auto boolean = AsLiteral<BooleanLiteralNode>(expression))
            return Constant{boolean->value};
        if (AsLiteral<NilLiteralNode>(expression))
            return Constant{std::monostate{}};
        return std::nullopt;
    }

    // Whether a table takes it as a key.
    static bool IsKey(const Constant &value) {
        const auto *number = std::get_if<double>(&value);
        return !std::holds_alternative<std::monostate>(value) && !(number && IsNaNDouble(*number));
    }

    // Empty where the operator raises.
    static std::optional<Constant> Fold(const std::string &op, const Constant &operand) {
        if (op == "not ")
            return Constant{!Truthy(operand)};
        if (const auto *number = std::get_if<double>(&operand); number && op == "-")
            return Constant{-*number};
        if (const auto *text = std::get_if<std::string>(&operand); text && op == "#")
            return Constant{static_cast<double>(text->size())};
        return std::nullopt;
    }

    // As above; `and` and `or`, which may skip an operand, are the caller's.
    static std::optional<Constant> Fold(const std::string &op, const Constant &left, const Constant &right) {
        // arithmetic reads a numeric string as its number; comparison never does
        if (const auto x = NumberOf(left), y = NumberOf(right); x && y) {
            if (op == "+")
                return Constant{*x + *y};
            if (op == "-")
                return Constant{*x - *y};
            if (op == "*")
                return Constant{*x * *y};
            if (op == "/")
                return Constant{*x / *y};
            if (op == "//")
                return Constant{std::floor(*x / *y)};
            if (op == "%")
                return Constant{*x - std::floor(*x / *y) * *y};
            // the VM and the compiler can differ here
            if (const double power = std::pow(*x, *y); op == "^")
                return std::bit_cast<uint64_t>(power) == std::bit_cast<uint64_t>(PowerByConstant(*x, *y)) ? std::optional{Constant{power}} : std::nullopt;
        }
        const auto *a = std::get_if<double>(&left), *b = std::get_if<double>(&right);
        const bool orders = op == "<" || op == "<=" || op == ">" || op == ">=", equates = op == "==" || op == "~=";
        // NaN is tested by its bits: under -ffast-math the comparisons below may assume it away
        if (a && b && (IsNaNDouble(*a) || IsNaNDouble(*b)) && (orders || equates))
            return Constant{op == "~="};
        if (a && b && orders)
            return Constant{op == "<" ? *a < *b : op == "<=" ? *a <= *b : op == ">" ? *a > *b : *a >= *b};
        const auto *s = std::get_if<std::string>(&left), *t = std::get_if<std::string>(&right);
        if ((s || a) && (t || b) && op == "..")
            return Constant{(s ? *s : NumberText(*a)) + (t ? *t : NumberText(*b))};
        // strings order bytewise, as memcmp does
        if (s && t && orders) {
            const int order = s->compare(*t);
            return Constant{op == "<" ? order < 0 : op == "<=" ? order <= 0 : op == ">" ? order > 0 : order >= 0};
        }
        // primitives compare by value and never reach __eq
        if (equates)
            return Constant{(left == right) == (op == "==")};
        return std::nullopt;
    }

  private:
    // `tostring` of a number as the VM prints it: shortest round-trip digits, fixed point while the dot sits in -5..21
    static std::string NumberText(const double number) {
        if (IsNaNDouble(number))
            return "nan";
        if (!IsFiniteDouble(number))
            return number < 0 ? "-inf" : "inf";
        const std::string sign = std::signbit(number) ? "-" : "";
        if (number == 0)
            return sign + "0";
        char raw[64];
        const auto printed = std::to_chars(raw, raw + sizeof(raw), std::fabs(number), std::chars_format::scientific).ptr;
        const std::string text(raw, printed);
        const auto e = text.find('e');
        std::string digits = text.substr(0, e);
        std::erase(digits, '.');
        while (digits.size() > 1 && digits.back() == '0')
            digits.pop_back();
        const int exponent = std::stoi(text.substr(e + 1));
        const int length = static_cast<int>(digits.size()), dot = exponent + 1;
        if (dot >= -5 && dot <= 21) {
            if (dot <= 0)
                return sign + "0." + std::string(-dot, '0') + digits;
            if (dot >= length)
                return sign + digits + std::string(dot - length, '0');
            return sign + digits.substr(0, dot) + "." + digits.substr(dot);
        }
        const int power = std::abs(dot - 1);
        return sign + digits.substr(0, 1) + (length > 1 ? "." + digits.substr(1) : "") + "e" + (dot - 1 < 0 ? "-" : "+") +
               (power < 10 ? "0" : "") + std::to_string(power);
    }

    // the number arithmetic coerces a string to; only plain decimal spellings, which every C library reads alike
    static std::optional<double> NumberOf(const Constant &value) {
        if (const auto *number = std::get_if<double>(&value))
            return *number;
        const auto *text = std::get_if<std::string>(&value);
        if (!text || text->empty())
            return std::nullopt;
        size_t at = *text->begin() == '-' || *text->begin() == '+' ? 1 : 0;
        size_t digits = 0;
        const auto run = [&] {
            for (; at < text->size() && (*text)[at] >= '0' && (*text)[at] <= '9'; ++at)
                ++digits;
        };
        run();
        if (at < text->size() && (*text)[at] == '.') {
            ++at;
            run();
        }
        if (!digits)
            return std::nullopt;
        if (at < text->size() && ((*text)[at] == 'e' || (*text)[at] == 'E')) {
            ++at;
            if (at < text->size() && ((*text)[at] == '-' || (*text)[at] == '+'))
                ++at;
            digits = 0;
            run();
            if (!digits)
                return std::nullopt;
        }
        return at == text->size() ? std::optional{std::strtod(text->c_str(), nullptr)} : std::nullopt;
    }
};

} // namespace Fission
