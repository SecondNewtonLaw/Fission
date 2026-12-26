//
// Created by Dottik on 25/12/2026.
//

// Writes the programs of a small grammar: every one of a size, random ones, or the one a list of choices stands for. The grammar is one
// of statements, or one of basic blocks by all that can pass between them. And runs them,
// writing down all that can be noticed from outside.

#pragma once

#include "Decompiler.hpp"

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-parameter"
#include "Luau/Compiler.h"
#pragma clang diagnostic pop

#include "lua.h"
#include "lualib.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <format>
#include <map>
#include <optional>
#include <random>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace fuzz {
    class PatternEnumerator {
      public:
        // what the programs are made of besides locals, tests and calls
        struct Grammar {
            int size = 3;
            bool closures = true, loops = true, helper = true, tables = false, values = false;
            bool blocks = false;   // made of blocks; `size` counts what jumps
            bool straight = false; // one block; `size` counts its operations
            // values made of values, functions that take some, lists of values, an object with a method
            bool deep = false, nested = false, lists = false, objects = false;

            static constexpr std::string_view kLetters = "clhtvenmo";

            // e.g. `clh3`, or `sclh3` in one block
            std::string Name() const {
                std::string name = blocks ? "b" : straight ? "s" : "";
                size_t at = 0;
                for (const bool has : {closures, loops, helper, tables, values, deep, nested, lists, objects})
                    if (const char letter = kLetters[at++]; has)
                        name += letter;
                return name + std::to_string(size);
            }
            static std::optional<Grammar> Named(std::string_view name) {
                const auto digits = (std::min)(name.find_first_of("0123456789"), name.size());
                const bool blocks = name.starts_with('b'), straight = name.starts_with('s');
                const auto parts = name.substr(blocks || straight, digits - (blocks || straight));
                if (parts.find_first_not_of(kLetters) != std::string_view::npos || name.size() - digits > 3)
                    return std::nullopt;
                Grammar grammar{0, parts.contains('c'), parts.contains('l'), parts.contains('h'), parts.contains('t'), parts.contains('v'), blocks, straight};
                grammar.deep = parts.contains('e');
                grammar.nested = parts.contains('n');
                grammar.lists = parts.contains('m');
                grammar.objects = parts.contains('o');
                for (const char digit : name.substr(digits)) {
                    if (digit < '0' || digit > '9')
                        return std::nullopt;
                    grammar.size = grammar.size * 10 + (digit - '0');
                }
                return grammar;
            }
        };
        struct Program {
            Grammar grammar;
            std::vector<int> choices; // without the zeros at the end
            std::string source;
        };

        explicit PatternEnumerator(Grammar grammar) : m_grammar(grammar) {}

        // the program some choices stand for: those that are missing are 0, those too large the last one there is
        static Program Written(const Grammar &grammar, const std::vector<int> &choices) {
            PatternEnumerator enumerator{grammar};
            for (const int choice : choices)
                enumerator.m_path.emplace_back(choice, 0);
            return enumerator.Finished();
        }
        static Program Random(const Grammar &grammar, std::mt19937_64 &random) {
            PatternEnumerator enumerator{grammar};
            enumerator.m_random = &random;
            return enumerator.Finished();
        }

        bool Done() const { return m_done; }

        // to go on in order from a place told before
        PatternEnumerator(Grammar grammar, const std::vector<int> &place) : m_grammar(grammar) {
            for (const int choice : place)
                m_path.emplace_back(choice, 0);
        }
        std::vector<int> Place() const {
            std::vector<int> place;
            for (const auto &[choice, among] : m_path)
                place.push_back(choice);
            return place;
        }

        // the next program, none once all are written
        std::optional<Program> Next() {
            if (m_done)
                return std::nullopt;
            Program program = Finished();
            while (!m_path.empty() && m_path.back().first + 1 >= m_path.back().second)
                m_path.pop_back();
            if (m_path.empty())
                m_done = true;
            else
                ++m_path.back().first;
            return program;
        }

      private:
        struct Scope {
            std::vector<std::string> names;
            bool inLoop = false, helper = false;
            bool open = false; // takes any number of values
            std::vector<std::string> functions{};
        };

        int Pick(int options) {
            if (m_at == m_path.size())
                m_path.emplace_back(m_random ? static_cast<int>((*m_random)() % static_cast<uint64_t>(options)) : 0, options);
            auto &[choice, among] = m_path[m_at++];
            among = options;
            choice = (std::min)(choice, options - 1);
            return choice;
        }

        Program Finished() {
            m_at = 0;
            Program program{m_grammar, {}, Source()};
            m_path.resize(m_at);
            for (const auto &[choice, among] : m_path)
                program.choices.push_back(choice);
            while (!program.choices.empty() && program.choices.back() == 0)
                program.choices.pop_back();
            return program;
        }

        std::string Source() {
            int left = m_grammar.size;
            m_budget = &left;
            m_locals = m_functions = 0;
            m_left = m_continues = false;
            if (m_grammar.straight) {
                m_names = {"p", "q"};
                std::string out = "return function(p, q)\n";
                while (left > 0 && !m_left)
                    out += Statement(left);
                return out + (m_left ? "" : "    return " + m_names.back() + ", q\n") + "end\n";
            }
            if (m_grammar.blocks) {
                m_touching = left <= 3 ? 2 : left - 1;
                const int origin = Pick(3);
                m_variable = origin == 0 ? "p" : "x";
                m_calls = Pick(2) == 0;
                std::string out = "return function(p, q)\n";
                out += origin == 1 ? "    local x = f(p)\n" : origin == 2 ? "    local x\n" : "";
                out += Blocks(left, 1, false, false);
                return out + (m_left ? "" : "    return " + m_variable + ", q\n") + "end\n";
            }
            std::string out;
            bool helper = false;
            if (m_grammar.objects) {
                Scope scope{{"a"}};
                out += "local o = { n = 1 }\nfunction o:m(a)\n" + Block(scope, left, 1);
                out += m_left ? "end\n" : "    return " + scope.names.back() + "\nend\n";
            }
            if (m_grammar.helper && Pick(2) == 1) {
                helper = true;
                Scope scope{{"p"}};
                const std::string body = Block(scope, left, 1);
                out += "local function h(p)\n" + body + "end\n";
            }
            Scope scope{{"p", "q"}, false, helper};
            out += "return function(p, q)\n";
            out += Block(scope, left, 1);
            // what the locals still in scope hold at the end
            if (!m_left)
                out += "    return " + Joined(scope.names) + "\n";
            return out + "end\n";
        }

        static std::string Joined(const std::vector<std::string> &names) {
            std::string out;
            for (const auto &name : names)
                out += (out.empty() ? "" : ", ") + name;
            return out;
        }

        const std::string &Variable(const Scope &scope) {
            // the last two: older ones only repeat what these show
            const auto count = static_cast<int>(scope.names.size() < 2 ? scope.names.size() : 2);
            return scope.names[scope.names.size() - 1 - static_cast<size_t>(Pick(count))];
        }

        std::string Value(const Scope &scope) {
            const auto &newest = scope.names.back();
            const int calls = scope.helper ? 1 : 0, tables = m_grammar.tables ? 2 : 0, values = m_grammar.values ? 4 : 0;
            const int plain = 5 + calls + tables + values;
            const auto others = Others(scope);
            const int kind = Pick(plain + static_cast<int>(others.size()));
            if (kind >= plain)
                return Made(others[static_cast<size_t>(kind - plain)], scope);
            switch (kind) {
            case 0:
                return Variable(scope);
            case 1:
                return "f(" + Variable(scope) + ")";
            case 2:
                return "1";
            case 3:
                return newest + " and 1 or 2";
            case 4:
                return "nil";
            default:
                if (kind < 5 + calls)
                    return "h(" + Variable(scope) + ")";
                switch (kind - calls) {
                case 5:
                    return m_grammar.tables ? "{ " + newest + ", k = f(" + newest + ") }" : "f(" + newest + ") or " + newest;
                case 6:
                    return m_grammar.tables ? "t.k" : "not " + newest;
                case 7:
                    return m_grammar.tables ? "f(" + newest + ") or " + newest : "f(1) == " + newest;
                default:
                    return m_grammar.tables && kind - calls == 8 ? "not " + newest : "(if " + newest + " then f(1) else " + newest + ")";
                }
            }
        }

        enum Other { Sum, Compare, And, Or, Not, Minus, Choice, Text, Given, Second, First, List, Length, Rest, Counted, Field, Item, Method, Held };
        std::vector<Other> Others(const Scope &scope) const {
            std::vector<Other> others;
            if (m_grammar.deep && *m_budget > 0)
                others = {Sum, Compare, And, Or, Not, Minus, Choice, Text};
            if (!scope.functions.empty())
                others.push_back(Given);
            if (m_grammar.lists)
                others.insert(others.end(), {Second, First, List, Length, Held});
            if (scope.open)
                others.insert(others.end(), {Rest, Counted});
            if (m_grammar.objects)
                others.insert(others.end(), {Field, Item, Method});
            return others;
        }
        // a value as an operand
        std::string Part(const Scope &scope) {
            const std::string value = Value(scope);
            return value.contains(' ') || value.starts_with('-') ? "(" + value + ")" : value;
        }
        std::string Made(Other other, const Scope &scope) {
            const auto both = [&](std::initializer_list<const char *> between) {
                --*m_budget;
                const auto *middle = between.begin()[between.size() == 1 ? 0 : Pick(static_cast<int>(between.size()))];
                const std::string left = Part(scope);
                return left + middle + Part(scope);
            };
            switch (other) {
            case Sum:
                return both({" + ", " - ", " * ", " .. ", " % ", " // "});
            case Compare:
                return both({" == ", " < ", " <= ", " ~= "});
            case And:
                return both({" and "});
            case Or:
                return both({" or "});
            case Not:
                --*m_budget;
                return "not " + Part(scope);
            case Minus:
                --*m_budget;
                return "-" + Part(scope);
            case Choice: {
                --*m_budget;
                const std::string test = Test(scope), first = Part(scope);
                return "(if " + test + " then " + first + " else " + Part(scope) + ")";
            }
            case Text: {
                --*m_budget;
                const std::string first = Part(scope);
                return "`{" + first + "}-{" + Part(scope) + "}`";
            }
            case Given: {
                const auto count = static_cast<int>((std::min)(scope.functions.size(), size_t{2}));
                const std::string name = scope.functions[scope.functions.size() - 1 - static_cast<size_t>(Pick(count))];
                return name + "(" + Passed(scope) + ")";
            }
            case Second:
                return "select(2, two(" + Variable(scope) + "))";
            case First:
                return "(two(" + Variable(scope) + "))";
            case List:
                return "{ " + Variable(scope) + ", two(" + Variable(scope) + ") }";
            case Length:
                return "#{ two(" + Variable(scope) + ") }";
            case Rest:
                return Pick(2) == 0 ? "(...)" : "{ ... }";
            case Counted:
                return "select(\"#\", ...)";
            case Field:
                return "o.n";
            case Item:
                return "o[" + Variable(scope) + "]";
            case Method:
                return "o:m(" + Passed(scope) + ")";
            case Held: {
                // a call in a table in a table, giving all its values or one
                const std::string values = "two(" + Variable(scope) + ")", call = Pick(2) == 0 ? "(" + values + ")" : values;
                switch (Pick(5)) {
                case 0:
                    return "{ " + call + " }";
                case 1:
                    return "{ { " + call + " } }";
                case 2:
                    return "{ k = { " + call + " } }";
                case 3:
                    return "{ { " + call + " }, two(1) }";
                default:
                    return "#{ [1] = " + call + ", " + call + " }";
                }
            }
            }
            return "nil";
        }
        // what a call gives along
        std::string Passed(const Scope &scope) {
            const std::string first = Value(scope);
            const int more = Pick(m_grammar.lists ? 2 + scope.open : 1);
            return more == 0 ? first : first + (more == 1 ? ", two(" + Variable(scope) + ")" : ", ...");
        }

        std::string Test(const Scope &scope) {
            const auto &newest = scope.names.back();
            const int plain = m_grammar.values ? 6 : 4;
            const int kind = Pick(plain + (m_grammar.deep && *m_budget > 0 ? 3 : 0));
            if (kind >= plain)
                return Made(kind == plain ? Compare : kind == plain + 1 ? And : Or, scope);
            switch (kind) {
            case 0:
                return Variable(scope);
            case 1:
                return newest + " == 1";
            case 2:
                return "more()";
            case 3:
                return newest + " and f(" + scope.names.front() + ")";
            case 4:
                return "not " + newest + " or more()";
            default:
                return "f(1) < f(" + scope.names.front() + ")";
            }
        }

        // what an operation takes: one of the newest values, a constant, or another operation's result where it stands
        std::string Operand(int &left) {
            const auto names = static_cast<int>((std::min)(m_names.size(), size_t{3}));
            const int pick = Pick(names + (left > 0 ? 2 : 1));
            return pick < names ? m_names[m_names.size() - 1 - static_cast<size_t>(pick)] : pick == names ? "2" : "(" + Operated(left) + ")";
        }

        // the last of a list, where a call gives all its values unless it stands in parentheses
        std::string Last(int &left) {
            const std::string value = Operand(left);
            const bool call = value.starts_with("(f(") || value.starts_with("(t:m(");
            return call && Pick(2) == 1 ? value.substr(1, value.size() - 2) : value;
        }

        std::string Operated(int &left) {
            --left;
            const int kind = Pick(17);
            const std::string a = kind == 0 || kind == 11 ? Last(left) : Operand(left);
            switch (kind) {
            case 0:
                return "f(" + a + ")";
            case 1:
                return "f(" + a + ", " + Last(left) + ")";
            case 2:
                return a + " + " + Operand(left);
            case 3:
                return a + " .. " + Operand(left);
            case 4:
                return a + " < " + Operand(left);
            case 5:
                return a + " == " + Operand(left);
            case 6:
                return "not " + a;
            case 7:
                return "-" + a;
            case 8:
                return "#" + a;
            case 9:
                return "t[" + a + "]";
            case 10:
                return "t.k";
            case 11:
                return "t:m(" + a + ")";
            case 12:
                return a + " and " + Operand(left);
            case 13:
                return a + " or " + Operand(left);
            case 14:
                return "{ " + a + ", " + Last(left) + " }";
            case 15:
                return "{ k = " + a + " }";
            default:
                return "if " + a + " then " + Operand(left) + " else q";
            }
        }

        std::string Statement(int &left) {
            const std::string indent = "    ";
            switch (Pick(7)) {
            case 0: {
                const std::string value = Operated(left);
                m_names.push_back(std::format("x{}", ++m_locals));
                return indent + "local " + m_names.back() + " = " + value + "\n";
            }
            case 1:
                return indent + m_names.back() + " = " + Operated(left) + "\n";
            case 2: {
                --left;
                const std::string first = Operand(left);
                return indent + "f(" + first + ", " + Last(left) + ")\n";
            }
            case 3: {
                --left;
                const std::string key = Operand(left);
                return indent + "t[" + key + "] = " + Operand(left) + "\n";
            }
            case 4: {
                --left;
                const auto count = m_names.size();
                return indent + m_names[count - 1] + ", " + m_names[count - 2] + " = " + m_names[count - 2] + ", " + m_names[count - 1] + "\n";
            }
            case 5: {
                const std::string value = Operated(left);
                m_left = true;
                return indent + "return " + value + ", " + Last(left) + "\n";
            }
            default: {
                --left;
                const std::string value = Operand(left);
                m_names.push_back(std::format("x{}", ++m_locals));
                m_names.push_back(std::format("x{}", ++m_locals));
                return indent + "local " + m_names[m_names.size() - 2] + ", " + m_names.back() + " = two(" + value + ")\n";
            }
            }
        }

        // what a block does with the variable another one may have written or go on to read
        std::string Touch(const std::string &indent) {
            const std::string &x = m_variable;
            const int role = Pick(m_touching > 0 ? 8 : 1);
            m_touching -= role > 0;
            switch (role) {
            case 0:
                return m_calls ? indent + "f(1)\n" : "";
            case 1:
                return indent + x + " = f(1)\n";
            case 2:
                return indent + "f(" + x + ")\n";
            case 3:
                return indent + x + " = f(" + x + ")\n";
            case 4:
                return indent + x + " = 1\n";
            case 5:
                return indent + x + ", q = q, " + x + "\n";
            case 6:
                return indent + "keep(function() return " + x + " end)\n";
            default:
                return indent + "keep(function() " + x + " = step(" + x + ") return " + x + " end)\n";
            }
        }

        std::string Exit() {
            const std::string &x = m_variable;
            const int test = Pick(m_touching > 0 ? 5 : 1);
            m_touching -= test > 0;
            const std::array<std::string, 5> tests{"more()", x, x + " == 1", x + " and more()", "not " + x + " or more()"};
            return tests[static_cast<size_t>(test)];
        }

        // blocks one after another and what jumps between them, within an arm up to how it is left
        std::string Blocks(int &left, int depth, bool inLoop, bool arm) {
            const std::string indent(static_cast<size_t>(depth) * 4, ' ');
            m_left = false;
            std::string out = Touch(indent);
            while (left > 0 && Pick(2) == 1) {
                --left;
                switch (Pick(6)) {
                case 0:
                    out += indent + "if " + Exit() + " then\n";
                    out += Blocks(left, depth + 1, inLoop, true) + indent + "end\n";
                    m_left = false;
                    break;
                case 1: {
                    out += indent + "if " + Exit() + " then\n";
                    out += Blocks(left, depth + 1, inLoop, true) + indent + "else\n";
                    const bool first = m_left;
                    out += Blocks(left, depth + 1, inLoop, true) + indent + "end\n";
                    m_left = m_left && first;
                    break;
                }
                case 2:
                    out += indent + "while " + Exit() + " do\n";
                    out += Blocks(left, depth + 1, true, false) + indent + "end\n";
                    m_left = false;
                    break;
                case 3: {
                    out += indent + "repeat\n" + Blocks(left, depth + 1, true, false);
                    out += indent + "until " + Exit() + "\n";
                    m_left = false;
                    break;
                }
                case 4:
                    out += indent + "for i = 1, 2 do\n" + Blocks(left, depth + 1, true, false) + indent + "end\n";
                    m_left = false;
                    break;
                default:
                    out += indent + "for k, v in t do\n" + Blocks(left, depth + 1, true, false) + indent + "end\n";
                    m_left = false;
                    break;
                }
                if (m_left)
                    return out;
                out += Touch(indent);
            }
            if (arm)
                if (const int end = Pick(inLoop ? 4 : 2); end > 0) {
                    out += indent + (end == 1 ? "return " + m_variable + "\n" : end == 2 ? "break\n" : "continue\n");
                    m_left = true;
                }
            return out;
        }

        // the statements up to where this block ends; `m_left` tells whether its end is never reached
        std::string Block(Scope &scope, int &left, int depth) {
            const std::string indent(static_cast<size_t>(depth) * 4, ' ');
            std::string out;
            m_left = false;
            while (left > 0) {
                enum Kind {
                    Stop,
                    Local,
                    Assign,
                    Call,
                    If,
                    IfElse,
                    Return,
                    Two,
                    Swap,
                    Do,
                    Writer,
                    Reader,
                    While,
                    Repeat,
                    Count,
                    Each,
                    Break,
                    Continue,
                    Store,
                    Add,
                    Range,
                    Function,
                    Perform,
                    Both,
                    Stores,
                    Fill,
                    Pass,
                    Gives,
                    Spread,
                    Put,
                    Grow,
                    PutItem,
                    Ask,
                    Over
                };
                std::vector<Kind> kinds{Stop, Local, Assign, Call, If, IfElse, Return, Two, Swap, Do};
                if (m_grammar.closures)
                    kinds.insert(kinds.end(), {Writer, Reader});
                if (m_grammar.loops)
                    kinds.insert(kinds.end(), {While, Repeat, Count, Each});
                if (scope.inLoop)
                    kinds.insert(kinds.end(), {Break, Continue});
                if (m_grammar.tables)
                    kinds.push_back(Store);
                if (m_grammar.deep)
                    kinds.push_back(Add);
                if (m_grammar.deep && m_grammar.loops)
                    kinds.push_back(Range);
                if (m_grammar.nested)
                    kinds.insert(kinds.end(), {Function, Function});
                if (!scope.functions.empty())
                    kinds.push_back(Perform);
                if (m_grammar.lists)
                    kinds.insert(kinds.end(), {Both, Stores, Fill, Pass, Gives});
                if (scope.open)
                    kinds.push_back(Spread);
                if (m_grammar.objects)
                    kinds.insert(kinds.end(), {Put, Grow, PutItem, Ask});
                if (m_grammar.lists && m_grammar.loops)
                    kinds.push_back(Over);
                const Kind kind = kinds[static_cast<size_t>(Pick(static_cast<int>(kinds.size())))];
                if (kind == Stop)
                    break;
                --left;
                const auto inner = [&](bool loop, const std::vector<std::string> &names = {}) {
                    Scope below = scope;
                    below.inLoop = loop || scope.inLoop;
                    below.names.insert(below.names.end(), names.begin(), names.end());
                    return Block(below, left, depth + 1);
                };
                switch (kind) {
                case Local: {
                    // a new name, or the one a local had before
                    const std::string value = Value(scope);
                    const std::string name = m_locals > 0 && Pick(2) == 1 ? "x1" : std::format("x{}", ++m_locals);
                    out += indent + "local " + name + " = " + value + "\n";
                    std::erase(scope.names, name);
                    scope.names.push_back(name);
                    break;
                }
                case Assign: {
                    const std::string name = Variable(scope);
                    out += indent + name + " = " + Value(scope) + "\n";
                    break;
                }
                case Call:
                    out += indent + "f(" + Variable(scope) + ")\n";
                    break;
                case Store:
                    out += indent + "t.k = " + Variable(scope) + "\n";
                    break;
                case Two: {
                    const std::string first = std::format("x{}", ++m_locals), second = std::format("x{}", ++m_locals);
                    out += indent + "local " + first + ", " + second + " = two(" + Variable(scope) + ")\n";
                    scope.names.insert(scope.names.end(), {first, second});
                    break;
                }
                case Swap: {
                    const auto &a = scope.names.back(), &b = scope.names.size() > 1 ? scope.names[scope.names.size() - 2] : a;
                    out += indent + (a == b ? a + " = " + a : a + ", " + b + " = " + b + ", " + a) + "\n";
                    break;
                }
                case Writer: {
                    const std::string name = Variable(scope);
                    out += indent + "keep(function() " + name + " = step(" + name + ") return " + name + " end)\n";
                    break;
                }
                case Reader:
                    out += indent + "keep(function() return " + Variable(scope) + " end)\n";
                    break;
                case If:
                case IfElse: {
                    out += indent + "if " + Test(scope) + " then\n";
                    out += inner(false);
                    if (kind == IfElse) {
                        const bool first = m_left;
                        out += indent + "else\n" + inner(false);
                        m_left = m_left && first;
                    } else {
                        m_left = false;
                    }
                    out += indent + "end\n";
                    break;
                }
                case Do:
                    out += indent + "do\n" + inner(false) + indent + "end\n";
                    break;
                case While:
                    out += indent + "while " + Test(scope) + " do\n";
                    out += inner(true) + indent + "end\n";
                    m_left = false;
                    break;
                case Repeat: {
                    out += indent + "repeat\n";
                    Scope below = scope;
                    below.inLoop = true;
                    const bool skipped = std::exchange(m_continues, false);
                    out += Block(below, left, depth + 1);
                    // a `continue` may skip a local the test would read
                    out += indent + "until " + Test(m_continues ? scope : below) + "\n";
                    m_continues |= skipped;
                    m_left = false;
                    break;
                }
                case Count:
                    out += indent + "for i = 1, 2 do\n" + inner(true, {"i"}) + indent + "end\n";
                    m_left = false;
                    break;
                case Each:
                    out += indent + "for k, v in t do\n" + inner(true, {"k", "v"}) + indent + "end\n";
                    m_left = false;
                    break;
                case Over: {
                    const std::string call = "two(" + Variable(scope) + ")";
                    const std::string over = std::array{
                        call, "(" + call + ")", "next, " + call, "next, (" + call + ")", Variable(scope) + ", " + call
                    }[static_cast<size_t>(Pick(5))];
                    out += indent + "for k, v in " + over + " do\n" + inner(true, {"k", "v"}) + indent + "end\n";
                    m_left = false;
                    break;
                }
                case Break:
                case Continue:
                    out += indent + (kind == Break ? "break\n" : "continue\n");
                    m_left = true;
                    m_continues |= kind == Continue;
                    return out;
                case Return:
                    out += indent + "return " + Value(scope) + "\n";
                    m_left = true;
                    return out;
                case Add: {
                    const std::string name = Variable(scope);
                    out += indent + name + (Pick(2) == 0 ? " += " : " ..= ") + Value(scope) + "\n";
                    break;
                }
                case Range:
                    out += indent + "for i = step(" + Variable(scope) + "), 3 do\n" + inner(true, {"i"}) + indent + "end\n";
                    m_left = false;
                    break;
                case Function: {
                    const std::string name = std::format("g{}", ++m_functions), taken = std::format("a{}", m_functions);
                    const int form = Pick(m_grammar.lists ? 3 : 2);
                    out += indent + (form == 1 ? "local " + name + " = function(" : "local function " + name + "(") + taken + (form == 2 ? ", ...)\n" : ")\n");
                    Scope below = scope;
                    below.inLoop = false;
                    below.open = form == 2;
                    below.names.push_back(taken);
                    if (form != 1)
                        below.functions.push_back(name);
                    const bool skipped = std::exchange(m_continues, false);
                    out += Block(below, left, depth + 1);
                    if (!m_left)
                        out += indent + "    return " + below.names.back() + "\n";
                    out += indent + "end\n";
                    m_continues = skipped;
                    m_left = false;
                    scope.functions.push_back(name);
                    break;
                }
                case Perform:
                    out += indent + Made(Given, scope) + "\n";
                    break;
                case Both: {
                    const std::string first = Value(scope), second = Value(scope);
                    const std::string name = std::format("x{}", ++m_locals), other = std::format("x{}", ++m_locals);
                    out += indent + "local " + name + ", " + other + " = " + first + ", " + second + "\n";
                    scope.names.insert(scope.names.end(), {name, other});
                    break;
                }
                case Stores: {
                    const std::string name = Variable(scope), first = Value(scope);
                    out += indent + name + ", t.k = " + first + ", " + Value(scope) + "\n";
                    break;
                }
                case Fill: {
                    const std::string first = Value(scope);
                    out += indent + "t.k, t.n = " + first + ", two(" + Variable(scope) + ")\n";
                    break;
                }
                case Pass:
                    out += indent + "f(" + Passed(scope) + ")\n";
                    break;
                case Gives:
                    out += indent + "return " + Passed(scope) + "\n";
                    m_left = true;
                    return out;
                case Spread: {
                    const std::string first = std::format("x{}", ++m_locals), second = std::format("x{}", ++m_locals);
                    out += indent + "local " + first + ", " + second + " = ...\n";
                    scope.names.insert(scope.names.end(), {first, second});
                    break;
                }
                case Put:
                    out += indent + "o.n = " + Value(scope) + "\n";
                    break;
                case Grow:
                    out += indent + "o.n += " + Value(scope) + "\n";
                    break;
                case PutItem: {
                    const std::string key = Variable(scope);
                    out += indent + "o[" + key + "] = " + Value(scope) + "\n";
                    break;
                }
                case Ask:
                    out += indent + Made(Method, scope) + "\n";
                    break;
                case Stop:
                    break;
                }
                // nothing may follow a block both ways out of which leave
                if (m_left)
                    return out;
            }
            return out;
        }

        Grammar m_grammar;
        std::vector<std::pair<int, int>> m_path; // what was chosen, of how many
        std::mt19937_64 *m_random = nullptr;
        size_t m_at = 0;
        int *m_budget = nullptr; // what is left of the size
        int m_locals = 0, m_functions = 0;
        bool m_done = false, m_left = false, m_continues = false;
        std::vector<std::string> m_names; // of a program of one block
        std::string m_variable;           // of a program made of blocks
        int m_touching = 0;               // blocks and tests that may still touch it
        bool m_calls = false;             // what the others do
    };

    // Runs the function a chunk returns and writes down what it calls, gives and leaves behind.
    class PatternRunner {
      public:
        PatternRunner() : m_state(lua_newstate(Allocate, this)) {
            luaL_openlibs(m_state);
            for (const auto &[name, function] :
                 {std::pair<const char *, lua_CFunction>{"f", F}, {"more", More}, {"two", Two}, {"keep", Keep}, {"step", Step}}) {
                lua_pushlightuserdata(m_state, this);
                lua_pushcclosure(m_state, function, name, 1);
                lua_setglobal(m_state, name);
            }
            // the other one is called by a loop itself, with what the loop was given
            for (const char *tracer : {"tracer", "other tracer"}) {
                lua_newtable(m_state);
                for (size_t at = 0; at < kEvents.size() - (tracer[0] == 'o'); ++at) {
                    lua_pushlightuserdata(m_state, this);
                    lua_pushinteger(m_state, static_cast<int>(at));
                    lua_pushcclosure(m_state, Event, kEvents[at], 2);
                    lua_setfield(m_state, -2, kEvents[at]);
                }
                lua_setfield(m_state, LUA_REGISTRYINDEX, tracer);
            }
            lua_pushvalue(m_state, LUA_GLOBALSINDEX);
            lua_setfield(m_state, LUA_REGISTRYINDEX, "library");
            lua_callbacks(m_state)->userdata = this;
            lua_callbacks(m_state)->interrupt = [](lua_State *state, int gc) {
                auto &self = *static_cast<PatternRunner *>(lua_callbacks(state)->userdata);
                if (gc < 0 && ++self.m_steps > (self.m_random ? kFar : kSteps)) {
                    self.m_cut = (std::min)(self.m_cut, self.m_log.size());
                    luaL_errorL(state, "endless");
                }
            };
            luaL_sandbox(m_state);
        }
        ~PatternRunner() { lua_close(m_state); }
        PatternRunner(const PatternRunner &) = delete;
        PatternRunner &operator=(const PatternRunner &) = delete;

        // whether made-up worlds take `1 + x` and `x + 1` for one, as code compiled at -O2 has to where x once held a number
        void Commutes(bool commutes) { m_commutes = commutes; }

        struct Outcome {
            std::string log;
            int steps = 0;
            bool endless = false;
        };

        // one outcome for each input, none if the chunk gives no function
        std::vector<Outcome> Run(const std::string &bytecode) {
            std::vector<Outcome> outcomes;
            for (int input = 0; input < 3; ++input) {
                m_log.clear();
                m_cut = std::string::npos;
                m_steps = 0;
                m_calls = 0;
                lua_State *thread = lua_newthread(m_state);
                luaL_sandboxthread(thread);
                lua_newtable(thread);
                lua_setglobal(thread, "t");
                lua_newtable(thread);
                lua_setfield(thread, LUA_REGISTRYINDEX, "kept");
                lua_getglobal(thread, "t");
                for (int item = 1; item <= 2; ++item) {
                    lua_pushinteger(thread, item * 10);
                    lua_rawseti(thread, -2, item);
                }
                lua_pop(thread, 1);
                if (luau_load(thread, "=p", bytecode.data(), bytecode.size(), 0) != 0 || lua_pcall(thread, 0, 1, 0) != 0 || !lua_isfunction(thread, -1)) {
                    lua_pop(m_state, 1);
                    return {};
                }
                const int base = lua_gettop(thread);
                if (input == 0)
                    lua_pushinteger(thread, 1);
                else if (input == 1)
                    lua_pushnil(thread);
                else
                    lua_pushboolean(thread, 0);
                if (input == 0)
                    lua_pushnil(thread);
                else
                    lua_pushinteger(thread, input + 1);
                const bool raised = lua_pcall(thread, 2, LUA_MULTRET, 0) != 0;
                if (const int steps = m_steps; steps > kSteps) {
                    outcomes.push_back({m_log, steps, true});
                    lua_pop(m_state, 1);
                    continue;
                }
                const int steps = std::exchange(m_steps, 0);
                if (raised) {
                    m_log += "error;";
                    lua_settop(thread, base - 1);
                } else {
                    m_log += "gives";
                    for (int at = base; at <= lua_gettop(thread); ++at)
                        Write(thread, at);
                    m_log += ';';
                    lua_settop(thread, base - 1);
                }
                lua_getfield(thread, LUA_REGISTRYINDEX, "kept");
                const int kept = lua_gettop(thread);
                const int count = (std::min)(lua_objlen(thread, kept), 6);
                for (int turn = 0; turn < 2; ++turn)
                    for (int at = 1; at <= count; ++at) {
                        lua_rawgeti(thread, kept, at);
                        if (lua_pcall(thread, 0, 1, 0) != 0)
                            m_log += "raises";
                        else
                            Write(thread, -1);
                        lua_pop(thread, 1);
                    }
                lua_settop(thread, 0);
                lua_getglobal(thread, "t");
                lua_rawgetfield(thread, -1, "k");
                Write(thread, -1);
                lua_settop(thread, 0);
                lua_pop(m_state, 1);
                outcomes.push_back({m_log, steps, false});
            }
            lua_gc(m_state, LUA_GCSTEP, 64);
            return outcomes;
        }

        // Whether a program does something else in one world when its objects lie elsewhere in memory: `next` goes by where they are.
        bool Unsteady(const std::string &bytecode, uint64_t world) {
            const auto first = Wander(bytecode, world, 1);
            for (int turn = 1; turn <= 6; ++turn) {
                m_padding = turn;
                const auto again = Wander(bytecode, world, 1);
                m_padding = 0;
                if (first.front().log != again.front().log)
                    return true;
            }
            return false;
        }

        // Where two programs part in the made-up worlds from `first` on, but for those that tell where objects lie.
        std::optional<std::string>
        Apart(const std::string &source, const std::string &output, const std::vector<Outcome> &a, const std::vector<Outcome> &b, uint64_t first = 0) {
            for (size_t at = 0; at < (std::min)(a.size(), b.size()); ++at)
                if (auto parting = Parting({a[at]}, {b[at]}, true, at))
                    if (!Unsteady(source, first + at) && !Unsteady(output, first + at))
                        return parting;
            return std::nullopt;
        }

        // One outcome for each made-up world. There, whatever the program did not make itself answers at random, tells which operation it is
        // used in, and may call what the program gave away at any time.
        std::vector<Outcome> Wander(const std::string &bytecode, uint64_t first, int count) {
            std::vector<Outcome> outcomes;
            for (int at = 0; at < count; ++at) {
                const uint64_t world = first + static_cast<uint64_t>(at);
                m_log.clear();
                m_cut = std::string::npos;
                m_steps = m_calls = m_depth = m_ids = 0;
                m_random = (world + 1) * 0x9E3779B97F4A7C15ull | 1;
                m_kinds = std::array{1, 3, 17, 63, 19, 9}[world % 6];
                m_often = 1 + static_cast<int>(world / 6 % 5);
                lua_State *thread = lua_newthread(m_state);
                luaL_sandboxthread(thread);
                lua_createtable(thread, m_padding, 0);
                for (int item = 1; item <= m_padding; ++item) {
                    lua_createtable(thread, 0, item & 1);
                    lua_rawseti(thread, -2, item);
                }
                lua_setfield(thread, LUA_REGISTRYINDEX, "padding");
                for (const char *name : {"kept", "ids", "seen", "asked"}) {
                    lua_newtable(thread);
                    lua_setfield(thread, LUA_REGISTRYINDEX, name);
                }
                // loading reads the globals it can, used or not
                const bool taken = luau_load(thread, "=p", bytecode.data(), bytecode.size(), 0) == 0;
                m_world = world;
                lua_pushvalue(thread, LUA_GLOBALSINDEX);
                lua_newtable(thread);
                lua_pushlightuserdata(thread, this);
                lua_pushcclosure(thread, Global, "global", 1);
                lua_setfield(thread, -2, "__index");
                lua_setmetatable(thread, -2);
                lua_pop(thread, 1);
                if (Foreign("error"))
                    lua_setsafeenv(thread, LUA_GLOBALSINDEX, false);
                if (Random(2)) {
                    Tracer(thread);
                } else {
                    lua_newtable(thread);
                    for (int item = 1; item <= 2; ++item) {
                        lua_pushinteger(thread, item * 10);
                        lua_rawseti(thread, -2, item);
                    }
                }
                lua_setglobal(thread, "t");
                const bool loaded = taken && lua_pcall(thread, 0, 1, 0) == 0 && lua_isfunction(thread, -1);
                const int base = lua_gettop(thread);
                if (!loaded) {
                    m_log += "no function;";
                } else {
                    Invent(thread);
                    Invent(thread);
                    // it may be called again, while it runs too
                    if (world % 4 == 3)
                        Hand(thread, base);
                    if (lua_pcall(thread, 2, LUA_MULTRET, 0) != 0)
                        m_log += "error;";
                    else
                        for (int value = base; value <= lua_gettop(thread); ++value) {
                            Write(thread, value);
                            Hand(thread, value);
                        }
                    lua_settop(thread, base - 1);
                    for (int turn = 0; turn < 6; ++turn)
                        Disturb(thread, true);
                }
                m_log += "globals";
                std::map<std::string, std::string> globals;
                lua_settop(thread, 0);
                lua_pushvalue(thread, LUA_GLOBALSINDEX);
                for (lua_pushnil(thread); lua_next(thread, 1) != 0; lua_pop(thread, 1))
                    if (lua_type(thread, -2) == LUA_TSTRING) {
                        const std::string log = std::exchange(m_log, {});
                        Write(thread, -1);
                        globals[lua_tostring(thread, -2)] = std::exchange(m_log, log);
                    }
                for (const auto &[name, value] : globals)
                    m_log += " " + name + value;
                lua_settop(thread, 0);
                lua_pop(m_state, 1);
                outcomes.push_back({m_log.substr(0, m_cut), m_steps, m_cut != std::string::npos || m_log.size() > kLog});
            }
            m_random = 0;
            lua_gc(m_state, LUA_GCSTEP, 256);
            return outcomes;
        }

        // where two runs of one input part, if they do; a run cut short agrees with what the other did up to there
        static std::optional<std::string>
        Parting(const std::vector<Outcome> &source, const std::vector<Outcome> &output, bool worlds = false, size_t world = 0) {
            if (source.size() != output.size())
                return "the output gives no function";
            for (size_t input = 0; input < source.size(); ++input) {
                const auto &a = source[input], &b = output[input];
                const bool cut = a.endless || b.endless;
                const bool same = cut ? a.log.starts_with(b.log) || b.log.starts_with(a.log) : a.log == b.log;
                const bool oneEnds = a.endless != b.endless && (std::min)(a.steps, b.steps) < (worlds ? kFar : kSteps) / 2;
                if (!same || oneEnds)
                    return std::format(
                        "{} {}\n--   source {}{}\n--   output {}{}", worlds ? "world" : "input", world + input + 1, a.log, a.endless ? " ..." : "", b.log,
                        b.endless ? " ..." : ""
                    );
            }
            return std::nullopt;
        }

      private:
        static constexpr int kSteps = 400;
        static constexpr size_t kMemory = size_t{24} << 20;
        // a text joined to itself over and over outgrows any machine: the run ends there, as an endless one does
        static void *Allocate(void *runner, void *block, size_t before, size_t after) {
            auto &self = *static_cast<PatternRunner *>(runner);
            if (after == 0) {
                self.m_memory -= before;
                std::free(block);
                return nullptr;
            }
            if (after > before && self.m_memory + after - before > kMemory) {
                self.m_cut = (std::min)(self.m_cut, self.m_log.size());
                return nullptr;
            }
            void *moved = std::realloc(block, after);
            if (moved)
                self.m_memory += after - before;
            return moved;
        }
        static constexpr int kFar = 10 * kSteps; // in a made-up world
        static constexpr size_t kLog = 4000;
        static constexpr std::array kEvents{"__index", "__newindex", "__call",   "__add", "__sub", "__mul", "__div", "__mod", "__pow",
                                            "__idiv",  "__unm",      "__concat", "__len", "__eq",  "__lt",  "__le",  "__iter"};

        // 0 to `below` - 1
        int Random(int below) {
            m_random ^= m_random << 13;
            m_random ^= m_random >> 7;
            m_random ^= m_random << 17;
            return static_cast<int>(m_random >> 33) % below;
        }
        void Tracer(lua_State *state) {
            lua_newtable(state);
            lua_getfield(state, LUA_REGISTRYINDEX, Random(3) ? "tracer" : "other tracer");
            lua_setmetatable(state, -2);
            lua_getfield(state, LUA_REGISTRYINDEX, "ids");
            lua_pushvalue(state, -2);
            lua_pushinteger(state, ++m_ids);
            lua_rawset(state, -3);
            lua_pop(state, 1);
            lua_getfield(state, LUA_REGISTRYINDEX, "seen");
            lua_pushvalue(state, -2);
            lua_rawseti(state, -2, lua_objlen(state, -2) + 1);
            lua_pop(state, 1);
        }
        // a value of one of the kinds this world has
        void Invent(lua_State *state) {
            static constexpr std::array numbers{0.0, 1.0, 2.0, 3.0, -1.0, 0.5, 4.0};
            static constexpr std::array texts{"a", "k", "10", ""};
            luaL_checkstack(state, 6, "values");
            int kind = Random(6);
            while ((m_kinds >> kind & 1) == 0)
                kind = Random(6);
            switch (kind) {
            case 0:
                return lua_pushnumber(state, Random(2) ? 100 + ++m_calls : numbers[static_cast<size_t>(Random(static_cast<int>(numbers.size())))]);
            case 1:
                return lua_pushnil(state);
            case 2:
                return lua_pushboolean(state, Random(2));
            case 3:
                return lua_pushstring(state, texts[static_cast<size_t>(Random(static_cast<int>(texts.size())))]);
            case 4:
                return Tracer(state);
            default:
                lua_getfield(state, LUA_REGISTRYINDEX, "seen");
                if (const int count = lua_objlen(state, -1); count == 0)
                    lua_pushnil(state);
                else
                    lua_rawgeti(state, -1, 1 + Random(count));
                lua_remove(state, -2);
            }
        }
        static void Hand(lua_State *state, int at) {
            if (!lua_isfunction(state, at))
                return;
            lua_pushvalue(state, at);
            lua_getfield(state, LUA_REGISTRYINDEX, "kept");
            if (const int count = lua_objlen(state, -1); count < 6) {
                lua_pushvalue(state, -2);
                lua_rawseti(state, -2, count + 1);
            }
            lua_pop(state, 2);
        }
        // how many values a call gives that mostly gives `usual`
        int Count(int usual) {
            const int chance = Random(7);
            return chance > 2 ? usual : chance == 2 ? 3 : chance;
        }
        // a world where other functions go by these names: those the compiler has no instruction for, which it takes to be what they are
        bool Foreign(std::string_view name) const {
            static constexpr std::array<std::string_view, 6> names{"error", "pcall", "print", "require", "warn", "xpcall"};
            return m_world % 4 == 3 && std::ranges::contains(names, name);
        }
        // What a global nobody set is. It takes nothing from the chances of what comes later: reading it once more is no difference.
        static int Global(lua_State *state) {
            auto &self = Self(state);
            if (lua_type(state, 2) != LUA_TSTRING)
                return 0;
            if (!self.Foreign(lua_tostring(state, 2))) {
                lua_getfield(state, LUA_REGISTRYINDEX, "library");
                lua_pushvalue(state, 2);
                lua_rawget(state, -2);
                if (!lua_isnil(state, -1))
                    return 1;
            }
            lua_getfield(state, LUA_REGISTRYINDEX, "asked");
            const int asked = lua_gettop(state);
            lua_pushvalue(state, 2);
            lua_rawget(state, asked);
            if (!lua_isnil(state, -1))
                return 1;
            uint64_t chance = (self.m_world + 1) * 0x9E3779B97F4A7C15ull;
            for (const char letter : std::string_view(lua_tostring(state, 2)))
                chance = (chance ^ static_cast<unsigned char>(letter)) * 0x100000001B3ull;
            switch ((chance >> 40) % 8) {
            case 0:
                return 0;
            case 1:
                lua_pushnumber(state, static_cast<double>((chance >> 44) % 5));
                break;
            case 2:
                lua_pushboolean(state, static_cast<int>(chance >> 44 & 1));
                break;
            default:
                lua_newtable(state);
                lua_getfield(state, LUA_REGISTRYINDEX, (chance >> 44) % 3 ? "tracer" : "other tracer");
                lua_setmetatable(state, -2);
            }
            lua_pushvalue(state, 2);
            lua_pushvalue(state, -2);
            lua_rawset(state, asked);
            return 1;
        }
        // calls something the program gave away
        void Disturb(lua_State *state, bool surely = false) {
            if (m_depth > 1 || (!surely && Random(m_often + 1) != 0))
                return;
            luaL_checkstack(state, 8, "values");
            lua_getfield(state, LUA_REGISTRYINDEX, "kept");
            const int count = lua_objlen(state, -1);
            if (count == 0)
                return lua_pop(state, 1);
            const int which = 1 + Random(count);
            lua_rawgeti(state, -1, which);
            m_log += std::format("[{}", which);
            ++m_depth;
            Invent(state);
            if (lua_pcall(state, 1, 1, 0) != 0)
                m_log += " raises";
            else
                Write(state, -1);
            --m_depth;
            m_log += "]";
            lua_pop(state, 2);
        }
        static int Event(lua_State *state) {
            auto &self = Self(state);
            const std::string_view event = kEvents[static_cast<size_t>(lua_tointeger(state, lua_upvalueindex(2)))];
            const int given = lua_gettop(state);
            if (self.m_commutes && (event == "__add" || event == "__mul") && lua_type(state, 1) == LUA_TNUMBER)
                lua_insert(state, 1);
            self.m_log += event.substr(2);
            for (int at = 1; at <= (std::min)(given, 6); ++at) {
                self.Write(state, at);
                Hand(state, at);
            }
            self.m_log += ',';
            self.Disturb(state);
            if (event == "__newindex")
                return 0;
            if (event == "__eq" || event == "__lt" || event == "__le")
                lua_pushboolean(state, self.Random(2));
            else if (event == "__len")
                lua_pushinteger(state, self.Random(4));
            else if (event == "__iter")
                lua_pushlightuserdata(state, &self), lua_pushcclosure(state, Next, "next", 1);
            else if (event == "__call") {
                const int count = self.Count(1);
                for (int at = 0; at < count; ++at)
                    self.Invent(state);
                return count;
            } else
                self.Invent(state);
            return 1;
        }
        static int Next(lua_State *state) {
            auto &self = Self(state);
            self.m_log += "next";
            self.Write(state, 2);
            self.Disturb(state);
            if (self.Random(3) == 0)
                return 0;
            lua_pushinteger(state, self.Random(5));
            self.Invent(state);
            return 2;
        }
        // which table it is, by when it was first seen, and what is in it
        void WriteTable(lua_State *state, int at, int depth) {
            luaL_checkstack(state, 8, "values");
            const int top = lua_gettop(state);
            lua_getfield(state, LUA_REGISTRYINDEX, "ids");
            lua_pushvalue(state, at);
            lua_rawget(state, -2);
            if (lua_isnil(state, -1)) {
                lua_pushvalue(state, at);
                lua_pushinteger(state, ++m_ids);
                lua_rawset(state, -4);
            }
            const int id = lua_isnil(state, -1) ? m_ids : lua_tointeger(state, -1);
            lua_pop(state, 2);
            m_log += std::format(" #{}", id);
            if (depth > 4)
                return;
            m_log += '{';
            // in an order that neither the size of the table nor where an object lies has a part in
            lua_getfield(state, LUA_REGISTRYINDEX, "ids");
            const int ids = lua_gettop(state);
            std::vector<std::pair<std::string, int>> keys;
            lua_pushnil(state);
            for (; keys.size() < 4000 && lua_next(state, at) != 0; luaL_checkstack(state, 8, "keys")) {
                lua_pop(state, 1);
                std::string spelled = lua_typename(state, lua_type(state, -1));
                if (const auto kind = lua_type(state, -1); kind == LUA_TNUMBER) {
                    spelled = std::format("{:024.6f}", lua_tonumber(state, -1));
                } else if (kind == LUA_TSTRING) {
                    spelled += lua_tostring(state, -1);
                } else if (kind == LUA_TBOOLEAN) {
                    spelled += lua_toboolean(state, -1) ? '1' : '0';
                } else if (kind == LUA_TTABLE) {
                    lua_pushvalue(state, -1);
                    lua_rawget(state, ids);
                    spelled += lua_isnil(state, -1) ? "s" : std::format("{:06}", lua_tointeger(state, -1));
                    lua_pop(state, 1);
                    // of tables met here first, what each stands for tells which comes ahead
                    lua_pushvalue(state, -1);
                    lua_rawget(state, at);
                    spelled += lua_typename(state, lua_type(state, -1));
                    if (const auto held = lua_type(state, -1); held == LUA_TNUMBER) {
                        spelled += std::format("{:024.6f}", lua_tonumber(state, -1));
                    } else if (held == LUA_TSTRING) {
                        spelled += lua_tostring(state, -1);
                    } else if (held == LUA_TTABLE) {
                        lua_pushvalue(state, -1);
                        lua_rawget(state, ids);
                        spelled += lua_isnil(state, -1) ? "" : std::format("{:06}", lua_tointeger(state, -1));
                        lua_pop(state, 1);
                    }
                    lua_pop(state, 1);
                }
                keys.emplace_back(std::move(spelled), lua_gettop(state));
                lua_pushvalue(state, -1);
            }
            std::ranges::stable_sort(keys, {}, &std::pair<std::string, int>::first);
            for (size_t entry = 0; entry < keys.size() && m_log.size() < kLog; ++entry) {
                WriteOne(state, keys[entry].second, depth + 1);
                m_log += '=';
                lua_pushvalue(state, keys[entry].second);
                lua_rawget(state, at);
                WriteOne(state, lua_gettop(state), depth + 1);
                lua_pop(state, 1);
            }
            lua_settop(state, top);
            m_log += '}';
        }
        // where an object lies in memory is no difference
        void WriteText(std::string text) {
            for (size_t from = 0; (from = text.find(": 0x", from)) != std::string::npos; from += 4)
                if (const size_t past = (std::min)(text.find_first_not_of("0123456789abcdef", from + 4), text.size()); past - from >= 20)
                    text.erase(from + 4, 16);
            // the chunk is named `p`, and says so only where it has line numbers
            for (size_t from = 0; (from = text.find("p:", from)) != std::string::npos;) {
                const size_t past = (std::min)(text.find_first_not_of("0123456789", from + 2), text.size());
                if (text.substr(past).starts_with(": "))
                    text.erase(from, past + 2 - from);
                else
                    from += 2;
            }
            m_log += " '" + text + "'";
        }
        void WriteOne(lua_State *state, int at, int depth) {
            if (lua_istable(state, at))
                WriteTable(state, at, depth);
            else if (lua_type(state, at) == LUA_TSTRING)
                WriteText(lua_tostring(state, at));
            else
                Write(state, at);
        }

        static PatternRunner &Self(lua_State *state) { return *static_cast<PatternRunner *>(lua_touserdata(state, lua_upvalueindex(1))); }

        void Write(lua_State *state, int at) {
            if (m_log.size() > kLog)
                return;
            at = lua_absindex(state, at);
            if (m_random && (lua_istable(state, at) || lua_type(state, at) == LUA_TSTRING))
                return WriteOne(state, at, 0);
            switch (lua_type(state, at)) {
            case LUA_TNUMBER:
                m_log += std::format(" {}", lua_tonumber(state, at));
                break;
            case LUA_TBOOLEAN:
                m_log += lua_toboolean(state, at) ? " true" : " false";
                break;
            case LUA_TTABLE:
                m_log += " {";
                lua_rawgeti(state, at, 1);
                m_log += lua_istable(state, -1) ? "table" : "";
                if (!lua_istable(state, -1))
                    Write(state, -1);
                lua_rawgetfield(state, at, "k");
                if (!lua_istable(state, -1))
                    Write(state, -1);
                lua_pop(state, 2);
                m_log += '}';
                break;
            default:
                m_log += std::format(" {}", lua_typename(state, lua_type(state, at)));
            }
        }

        // tells its argument and gives another value; every third call gives nothing true
        static int F(lua_State *state) {
            auto &self = Self(state);
            self.m_log += "f";
            for (int at = 1; at <= (std::max)(lua_gettop(state), 1); ++at)
                self.Write(state, at);
            self.m_log += ',';
            if (self.m_random)
                return self.Answer(state, self.Count(1));
            if (++self.m_calls % 3 == 0)
                lua_pushnil(state);
            else
                lua_pushinteger(state, 100 + self.m_calls);
            return 1;
        }
        // true twice, then false once
        static int More(lua_State *state) {
            auto &self = Self(state);
            self.m_log += "m,";
            if (self.m_random) {
                self.Disturb(state);
                lua_pushboolean(state, self.Random(self.m_often + 1) != 0);
                return 1;
            }
            lua_pushboolean(state, ++self.m_calls % 3 != 0);
            return 1;
        }
        static int Two(lua_State *state) {
            auto &self = Self(state);
            self.m_log += "two";
            self.Write(state, 1);
            self.m_log += ',';
            if (self.m_random)
                return self.Answer(state, self.Count(2));
            lua_pushinteger(state, 200 + ++self.m_calls);
            lua_pushvalue(state, 1);
            return 2;
        }
        int Answer(lua_State *state, int count) {
            for (int at = 1; at <= lua_gettop(state); ++at)
                Hand(state, at);
            Disturb(state);
            if (m_kinds == 63 && Random(24) == 0)
                luaL_errorL(state, "refused");
            for (int at = 0; at < count; ++at)
                Invent(state);
            return count;
        }
        static int Step(lua_State *state) {
            lua_pushnumber(state, lua_isnumber(state, 1) ? lua_tonumber(state, 1) + 1 : 0);
            return 1;
        }
        static int Keep(lua_State *state) {
            lua_getfield(state, LUA_REGISTRYINDEX, "kept");
            const int count = lua_objlen(state, -1);
            if (count < 6) {
                lua_pushvalue(state, 1);
                lua_rawseti(state, -2, count + 1);
            }
            return 0;
        }

        size_t m_memory = 0;
        lua_State *m_state;
        bool m_commutes = false;
        int m_padding = 0; // objects made ahead of a made-up world
        std::string m_log;
        int m_steps = 0, m_calls = 0;
        // of a made-up world: 0 outside of one
        uint64_t m_random = 0, m_world = 0;
        int m_kinds = 0, m_often = 0, m_depth = 0, m_ids = 0;
        size_t m_cut = std::string::npos; // how much was told when a run was stopped
    };

    struct PatternSetting {
        int optimization, debug;
        bool recover, optimizeIR;
        bool named = false;
        std::string Name() const {
            return std::format(
                "-O{} -g{}{}{}{}", optimization, debug, recover ? "" : " --no-recover-inline", optimizeIR ? " --optimize-ir" : "", named ? " --auto-name" : ""
            );
        }
        // e.g. `12r`: -O1 -g2, putting inlined calls back; `n` without that, `o` with --optimize-ir too, `a` with names made up from uses
        std::string Letters() const { return std::format("{}{}{}", optimization, debug, named ? 'a' : optimizeIR ? 'o' : recover ? 'r' : 'n'); }
        static std::optional<PatternSetting> Named(std::string_view letters) {
            if (letters.size() != 3 || letters[0] < '0' || letters[0] > '2' || letters[1] < '0' || letters[1] > '2' ||
                std::string_view{"rnoa"}.find(letters[2]) == std::string_view::npos)
                return std::nullopt;
            return PatternSetting{letters[0] - '0', letters[1] - '0', letters[2] != 'n', letters[2] == 'o', letters[2] == 'a'};
        }
        DecompilerFlags Flags() const {
            auto flags = DecompilerFlags::InferTypes | DecompilerFlags::InferRobloxTypes | DecompilerFlags::RerollLoops | DecompilerFlags::OmitFissionComments |
                         DecompilerFlags::OmitIR;
            if (recover)
                flags |= DecompilerFlags::RecoverInline;
            if (optimizeIR)
                flags |= DecompilerFlags::OptimizeIR;
            if (named)
                flags |= DecompilerFlags::AutoNameVariables;
            return flags;
        }
    };

    inline std::vector<PatternSetting> PatternSettings() {
        std::vector<PatternSetting> settings;
        for (int optimization = 0; optimization < 3; ++optimization)
            for (int debug = 0; debug < 3; ++debug) {
                settings.push_back({optimization, debug, true, false});
                if (optimization == 2)
                    settings.push_back({optimization, debug, false, false});
                settings.push_back({optimization, debug, true, true});
                settings.push_back({optimization, debug, true, false, true});
            }
        return settings;
    }

    inline std::string CompilePattern(const std::string &source, int optimization, int debug) {
        Luau::CompileOptions options{};
        options.optimizationLevel = optimization;
        options.debugLevel = debug;
        return Luau::compile(source, options);
    }
} // namespace fuzz
