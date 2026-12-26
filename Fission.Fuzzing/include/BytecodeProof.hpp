//
// Created by Dottik on 25/12/2026.
//
// Proves that two chunks do the same for every input. Both are walked side by side over symbols standing for the values their
// registers hold. What only moves values about (copies, constants, jumps, tests of a known value) is stepped over; whatever a program
// can notice (a call, a table access, a comparison that may run code) has to come next in both, on the same values. A call of a
// function the program made itself is walked into. A state met before ends its path. Reads the bytecode itself, so a slip in the decompiler's own passes cannot
// hide on both sides.
#pragma once

#include "Deserializer.hpp"
#include "InlineCallRecovery.hpp"
#include "SSAOracle.hpp"

#include "../src/BuiltinFolding.h" // the Luau compiler's own
#include "Luau/Allocator.h"
#include "Luau/Compiler.h"
#include "Luau/Lexer.h"
#include "lualib.h"

#include <algorithm>
#include <array>
#include <bitset>
#include <cmath>
#include <cstdint>
#include <format>
#include <initializer_list>
#include <iostream>
#include <iterator>
#include <limits>
#include <map>
#include <memory>
#include <numbers>
#include <numeric>
#include <optional>
#include <ranges>
#include <set>
#include <span>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace fuzz {
    class BytecodeProof {
      public:
        // where the two stop agreeing: the functions by their number in the chunk, and the words reached there
        struct Verdict {
            bool proven = false;
            std::string reason{};
            std::array<uint32_t, 2> functions{};
            std::array<int, 2> at{-1, -1};
        };

        static Verdict Compare(const DeserializedBytecode &a, const DeserializedBytecode &b) {
            if (!a.lpMainFunction || !b.lpMainFunction)
                return {false, "no main function"};
            BytecodeProof proof;
            proof.FixGlobals({&a, &b});
            if (proof.Functions(*a.lpMainFunction, *b.lpMainFunction, {}))
                return {true};
            Verdict first = std::exchange(proof.m_verdict, {});
            // one of them may have written out the turns of a loop, or a function where it is called
            proof.m_proven.clear();
            proof.m_countsOut = true;
            if (proof.Functions(*a.lpMainFunction, *b.lpMainFunction, {}))
                return {true};
            Verdict second = std::exchange(proof.m_verdict, {});
            // or uses the value it gave a call where the other uses what came back
            proof.m_proven.clear();
            proof.m_entersAll = true;
            if (proof.Functions(*a.lpMainFunction, *b.lpMainFunction, {}))
                return {true};
            // the sizes a table starts with show in the order it is walked in, and in nothing else
            const auto third = std::exchange(proof.m_verdict, {});
            proof.m_proven.clear();
            proof.m_anyRoom = true;
            if (proof.Functions(*a.lpMainFunction, *b.lpMainFunction, {}))
                return {false, kRoom, third.functions, third.at};
            return second.reason == kTooLarge ? first : second;
        }
        static constexpr const char *kRoom = "a table starts with another size";

        // how a function of one chunk and its counterpart in the other came out
        struct Pair {
            std::array<const DeserializedFunction *, 2> functions{};
            Verdict verdict{};
            bool alone = false; // what it takes along was not known, since the walk of its maker ended before it is made
        };
        // Every function by itself: one that is not proven is told and taken for the same by those that make it.
        static std::vector<Pair> Each(const DeserializedBytecode &a, const DeserializedBytecode &b) {
            if (!a.lpMainFunction || !b.lpMainFunction)
                return {};
            BytecodeProof proof;
            proof.FixGlobals({&a, &b});
            std::vector<Pair> pairs{{{a.lpMainFunction, b.lpMainFunction}}};
            std::vector<size_t> makers{0};
            proof.m_told.try_emplace(pairs.front().functions);
            for (size_t at = 0; at < pairs.size(); ++at)
                for (const auto &inner : proof.Matched(*pairs[at].functions[0], *pairs[at].functions[1]))
                    if (proof.m_told.try_emplace(inner).second)
                        pairs.push_back({inner}), makers.push_back(at);
            for (size_t at = 0; at < pairs.size(); ++at) {
                Pair &pair = pairs[at];
                pair.alone = at > 0 && !proof.m_told[pair.functions];
                if (at == 0 || pair.alone)
                    proof.Functions(*pair.functions[0], *pair.functions[1], proof.Unknown(pairs, makers, at));
            }
            for (Pair &pair : pairs) {
                pair.verdict = proof.m_told[pair.functions].value_or(Verdict{false, "not reached"});
                pair.verdict.proven |= proof.SameCode(*pair.functions[0], *pair.functions[1]);
            }
            return pairs;
        }

        // a global `b` writes, or reads outside the library, that `a` does not: a local lost its declaration
        static std::optional<std::string> Stray(const DeserializedBytecode &a, const DeserializedBytecode &b) {
            const auto known = Globals(a), named = Globals(b);
            for (const auto &name : named[1])
                if (!known[1].contains(name))
                    return "writes the global " + name;
            for (const auto &name : named[0])
                if (!known[0].contains(name) && !Library().contains("s:" + name))
                    return "reads the global " + name;
            return std::nullopt;
        }

        // tells what both programs do next, step by step
        static inline bool trace = false;

      private:
        // the names of the standard library, and whether they hold tables
        static const std::map<std::string, bool> &Library() {
            static const std::map<std::string, bool> library = [] {
                std::map<std::string, bool> names;
                const std::unique_ptr<lua_State, void (*)(lua_State *)> state{luaL_newstate(), lua_close};
                luaL_openlibs(state.get());
                lua_pushvalue(state.get(), LUA_GLOBALSINDEX);
                for (lua_pushnil(state.get()); lua_next(state.get(), 1) != 0; lua_pop(state.get(), 1))
                    names.emplace(std::string("s:") + lua_tostring(state.get(), 2), lua_istable(state.get(), 3));
                return names;
            }();
            return library;
        }
        // the names a chunk reads and the ones it writes
        static std::array<std::set<std::string>, 2> Globals(const DeserializedBytecode &chunk) {
            std::array<std::set<std::string>, 2> names;
            for (const auto &function : chunk.functions)
                for (size_t at = 0; at < function.instructions.size(); at += static_cast<size_t>((std::max)(function.instructions[at].GetOpCodeSize(), 1))) {
                    const auto operation = function.instructions[at].GetOpCode();
                    if ((operation != LOP_SETGLOBAL && operation != LOP_GETGLOBAL && operation != LOP_GETIMPORT) || at + 1 >= function.instructions.size())
                        continue;
                    const uint32_t extra = function.instructions[at + 1].instruction, index = operation == LOP_GETIMPORT ? extra >> 20 & 1023 : extra;
                    if (index < function.constants.size())
                        if (const auto *name = std::get_if<LuauString>(&function.constants[index].constantData))
                            names[operation == LOP_SETGLOBAL].insert(std::string(*name));
                }
            return names;
        }
        // the names of the standard library neither chunk gives another value: they hold the same wherever they are read
        void FixGlobals(std::initializer_list<const DeserializedBytecode *> chunks) {
            m_fixed.clear();
            for (const auto &[name, table] : Library())
                m_fixed.insert(name);
            for (const auto *chunk : chunks)
                for (const auto &function : chunk->functions) {
                    for (const auto &constant : function.constants)
                        if (const auto *name = std::get_if<LuauString>(&constant.constantData);
                            name && (*name == "_G" || *name == "getfenv" || *name == "setfenv" || *name == "loadstring"))
                            return m_fixed.clear();
                    for (size_t at = 0; at < function.instructions.size(); at += static_cast<size_t>((std::max)(function.instructions[at].GetOpCodeSize(), 1)))
                        if (function.instructions[at].GetOpCode() == LOP_SETGLOBAL && at + 1 < function.instructions.size())
                            if (const uint32_t index = function.instructions[at + 1].instruction; index < function.constants.size())
                                if (const auto *name = std::get_if<LuauString>(&function.constants[index].constantData))
                                    m_fixed.erase("s:" + *name);
                }
        }

        using Function = DeserializedFunction;
        static constexpr int kSilentSteps = 2000; // between two things a program can notice
        static constexpr int kLoneTests = 8, kLoneFunctions = 32;
        static constexpr int kSteps = 20000;
        static constexpr size_t kShapes = 12, kMostShapes = 96, kMostTold = size_t{256} << 20; // at one place; of all states met, in bytes
        static constexpr double kTurns = 16;                                                   // of a loop walked turn by turn
        static constexpr size_t kCalls = 8;                                                    // walked into, one in another
        static constexpr const char *kTooLarge = "too large";

        // apart at one pair of places before what they agree on is taken instead
        size_t States() const { return m_countsOut ? 40 : 6; }

        struct Constant {
            std::string key; // spelled with its type
            std::optional<double> number;
            bool falsy = false;
        };
        struct Place {
            bool shared = false;
            int at = -1; // a symbol, or a cell
        };
        struct Symbol {
            int constant = 0; // 0 if unknown
            int truth = -1;
            bool number = false, real = false; // no NaN
            int gives = -1;                    // a function that returns this many values whenever it does
            std::vector<std::pair<int, bool>> equals{};
            // A function that shares no variable, or a table, that nothing else has got hold of yet: nobody sees when it is made or
            // that it is. Which function or what kind of table, and the values it took.
            const Function *made = nullptr;
            std::string table{};
            std::vector<int> parts{};
            const Function *calls = nullptr;         // what calling it runs, whoever has it
            std::vector<Place> lent{};               // and the variables that takes along
            std::vector<int> cells{};                // the variables a part is the value of; written, they leave nothing known of it
            bool computed = false;                   // no object: `table` says what was done with the parts, which nobody can notice
            size_t fields = 0;                       // so many of the parts are the text keys of a table and their values, in one order
            std::vector<std::pair<int, int>> runs{}; // the others: lists from an index on, so many values; 0 for a key and its value
            bool object = false;                     // a table or a function, whoever has it
            bool plain = false;                      // a table that never gets a metatable
            bool alone = false;                      // a function that shares variables, and that the other program has yet to show one like
            bool IsTable() const { return !table.empty() && !computed; }
            bool IsOwn() const { return made || IsTable(); }
            bool IsObject() const { return object || IsOwn(); }
        };
        // A variable closures share: what it holds in each program. `fixed`: one program hands out its value instead, so nothing may change it.
        struct Cell {
            std::array<int, 2> held{};
            bool fixed = false, written = false; // by some closure, so any call may change it once other code was given one that has it
            bool given = false;
            int only = -1; // the program that has it, where a function the other does not make took it along
        };
        // a call walked into: where it goes on, and what takes its results
        struct Caller {
            const Function *function = nullptr;
            int next = 0, into = 0, count = 0; // -1: however many there are
            bool open = false;                 // they are a list
            std::vector<Place> registers{}, upvalues{};
        };
        struct Side {
            const Function *function = nullptr;
            std::vector<Caller> callers;
            int pc = 0, part = 0;
            int carried = -1;    // between the steps of one instruction
            bool turned = false; // went back since its last step
            bool enters = false; // goes into the call it is at
            bool takes = false;  // makes the next function out of what its variables hold, which nothing may change from there on
            // the register an open result list starts at; the list, or how many values it is known to have
            int tail = -1, tailValue = -1, tailCount = -1;
            std::vector<Place> registers, upvalues;
        };
        struct State {
            std::array<Side, 2> sides;
            std::vector<Cell> cells; // those of the upvalues first
            std::vector<Symbol> symbols;
            std::vector<int> varargs; // all of them as a list, then one by one
            int world = -1;           // stands for all that other code can change, until it runs again
            bool settled = false;     // stands for the states met at its places
            int lone = 0;             // steps one program made without the other since the last one of both
        };
        // what a program does next
        struct Step {
            enum Kind { Value, Test, Return, Split, Closure, Hang } kind = Value;
            std::string key;
            std::vector<int> operands;
            std::vector<std::pair<int, int>> results; // register, index of the result
            int tail = -1;                            // the register the whole result list goes to
            int next = 0, otherwise = 0, part = 0;
            bool runsCode = false, usesTail = false;
            bool numbers = false, truthy = false; // the results
            bool carries = false;                 // the result goes to the next part
            int gives = -1;                       // results the callee has at all
            int counted = -1;                     // those of the result list that are used
            bool known = false, again = false;    // a call of a function that can be gone into, and one it is in already
            int copies = -1, copiedTo = -1;
            // a split: the symbol asked about, and the constant if not its truth
            int asked = -1, constant = 0;
            const Function *made = nullptr;
            std::vector<std::pair<int, int>> captures; // kind, register
        };
        // what a closure is given: equal ids are one variable
        struct Given {
            struct One {
                bool shared = false, fixed = false;
                int id = 0;
                int constant = 0, truth = -1, gives = -1;
                bool object = false, plain = false;
                bool number = false, real = false;
                const Function *calls = nullptr;
                std::vector<One> lent{}; // what that function takes along, where it is told first
                bool operator==(const One &) const = default;
                std::weak_ordering operator<=>(const One &other) const {
                    const auto told = [](const One &one) {
                        return std::tuple{one.shared, one.fixed, one.id,     one.constant, one.truth, one.gives,
                                          one.object, one.plain, one.number, one.real,     one.calls};
                    };
                    if (const auto order = told(*this) <=> told(other); order != 0)
                        return order;
                    return std::lexicographical_compare_three_way(lent.begin(), lent.end(), other.lent.begin(), other.lent.end());
                }
            };
            std::array<std::vector<One>, 2> values;
            auto operator<=>(const Given &) const = default;
        };

        struct Code {
            std::vector<uint32_t> words;
            std::vector<std::bitset<256>> live; // before each word
            std::vector<int> constants;         // 0 where the kind is not followed
            std::set<int> writes, uses;         // its upvalues that it or a function in it writes, or does anything with
            std::vector<int> order;             // the latter, by where it does first
            int gives = -1;
        };

        BytecodeProof() {
            m_constants.push_back({});
            m_nil = Intern("nil"), m_false = Intern("false"), m_true = Intern("true");
        }

        int Intern(const std::string &key) {
            const auto [found, fresh] = m_constantIds.try_emplace(key, static_cast<int>(m_constants.size()));
            if (fresh)
                m_constants.push_back({key, std::nullopt, key == "nil" || key == "false"});
            return found->second;
        }
        int Number(double value) {
            const int id = Intern(std::format("n:{}", value));
            m_constants[static_cast<size_t>(id)].number = value;
            return id;
        }
        int Text(const std::string &text) { return Intern("s:" + text); }

        int ConstantOf(const LuauConstant &constant) {
            if (constant.kType == LUA_TSTRING)
                return Text(std::get<LuauString>(constant.constantData));
            if (constant.kType == LUA_TNUMBER)
                return Number(std::get<LuauNumber>(constant.constantData));
            if (constant.kType == LUA_TBOOLEAN)
                return std::get<LuauBoolean>(constant.constantData) ? m_true : m_false;
            if (constant.kType == LUA_TNIL && !constant.IsClassShape())
                return m_nil;
            if (constant.kType == LUA_TVECTOR) {
                std::string key = "v:";
                std::visit(
                    [&](const auto &parts) {
                        // vectors have three numbers here; the fourth is there to be read by none
                        for (const auto part : parts | std::views::take(3))
                            key += std::format("{},", part);
                    },
                    std::get<LuauVectorConstant>(constant.constantData).components
                );
                return Intern(key);
            }
            return 0;
        }

        // the function an instruction makes a closure of, if it does
        static const Function *Made(const Function &function, uint32_t word) {
            const auto index = static_cast<size_t>(LUAU_INSN_D(word));
            if (LUAU_INSN_OP(word) == LOP_NEWCLOSURE)
                return index < function.subfunctions.size() ? function.subfunctions[index] : nullptr;
            if (LUAU_INSN_OP(word) == LOP_DUPCLOSURE && index < function.constants.size())
                if (const auto &held = function.constants[index].constantData; std::holds_alternative<LuauProto>(held))
                    return std::get<LuauProto>(held);
            return nullptr;
        }

        const Code &CodeOf(const Function &function) {
            const auto [found, fresh] = m_code.try_emplace(&function);
            Code &code = found->second;
            if (!fresh)
                return code;
            for (const auto &instruction : function.instructions)
                code.words.push_back(instruction.instruction);
            for (const auto &constant : function.constants)
                code.constants.push_back(ConstantOf(constant));
            const auto starts = ssa_oracle::OperationStarts(code.words);
            std::vector<uint8_t> reached(code.words.size());
            for (std::vector<int32_t> pending{0}; !pending.empty();) {
                const int32_t at = pending.back();
                pending.pop_back();
                if (at < 0 || static_cast<size_t>(at) >= reached.size() || std::exchange(reached[static_cast<size_t>(at)], uint8_t{1}))
                    continue;
                for (const int32_t to : ssa_oracle::Successors(code.words, at))
                    pending.push_back(to);
            }
            std::set<int> given;
            std::set<int32_t> joined; // reached from elsewhere than what stands before
            for (size_t at = 0; at < starts.size(); ++at)
                for (const int32_t to : ssa_oracle::Successors(code.words, starts[at]))
                    if (at + 1 >= starts.size() || to != starts[at + 1])
                        joined.insert(to);
            code.live = ssa_oracle::LiveBefore(code.words, starts);
            for (size_t at = 0; at < starts.size(); ++at) {
                const uint32_t word = code.words[starts[at]];
                if (!reached[static_cast<size_t>(starts[at])])
                    continue;
                // `n = n`
                if (const uint32_t after = at + 1 < starts.size() ? code.words[starts[at + 1]] : 0;
                    LUAU_INSN_OP(word) == LOP_GETUPVAL && LUAU_INSN_OP(after) == LOP_SETUPVAL && LUAU_INSN_A(word) == LUAU_INSN_A(after) &&
                    LUAU_INSN_B(word) == LUAU_INSN_B(after) && at + 2 < starts.size() && !joined.contains(starts[at + 1]) &&
                    !code.live[static_cast<size_t>(starts[at + 2])][LUAU_INSN_A(word)]) {
                    ++at;
                    continue;
                }
                if (LUAU_INSN_OP(word) == LOP_RETURN) {
                    given.insert(static_cast<int>(LUAU_INSN_B(word)) - 1);
                } else if (LUAU_INSN_OP(word) == LOP_SETUPVAL || LUAU_INSN_OP(word) == LOP_GETUPVAL) {
                    if (code.uses.insert(LUAU_INSN_B(word)).second)
                        code.order.push_back(LUAU_INSN_B(word));
                    // not where it only puts back what it is
                    const uint32_t before = at > 0 ? code.words[starts[at - 1]] : 0;
                    if (LUAU_INSN_OP(word) == LOP_SETUPVAL && !(!joined.contains(starts[at]) && LUAU_INSN_OP(before) == LOP_GETUPVAL &&
                                                                LUAU_INSN_A(before) == LUAU_INSN_A(word) && LUAU_INSN_B(before) == LUAU_INSN_B(word)))
                        code.writes.insert(LUAU_INSN_B(word));
                } else if (const Function *made = Made(function, word)) {
                    const auto &inner = CodeOf(*made);
                    std::vector<int> captures;
                    for (; at + 1 < starts.size() && LUAU_INSN_OP(code.words[starts[at + 1]]) == LOP_CAPTURE; ++at)
                        captures.push_back(
                            LUAU_INSN_A(code.words[starts[at + 1]]) == LCT_UPVAL ? static_cast<int>(LUAU_INSN_B(code.words[starts[at + 1]])) : -1
                        );
                    for (const int used : inner.order)
                        if (static_cast<size_t>(used) < captures.size() && captures[static_cast<size_t>(used)] >= 0) {
                            const int taken = captures[static_cast<size_t>(used)];
                            if (inner.writes.contains(used))
                                code.writes.insert(taken);
                            if (code.uses.insert(taken).second)
                                code.order.push_back(taken);
                        }
                }
            }
            code.gives = given.size() == 1 ? *given.begin() : -1;
            // what a function that is never used, or only tested, takes along is not needed for it; one in a variable others share is used by them
            auto words = code.words;
            std::set<uint32_t> variables;
            for (const auto start : starts)
                if (const uint32_t word = words[static_cast<size_t>(start)]; LUAU_INSN_OP(word) == LOP_CAPTURE && LUAU_INSN_A(word) == LCT_REF)
                    variables.insert(LUAU_INSN_B(word));
            std::set<int32_t> targets;
            for (const auto start : starts)
                for (const int32_t to : ssa_oracle::Successors(code.words, start))
                    if (LUAU_INSN_OP(code.words[static_cast<size_t>(start)]) != LOP_CAPTURE)
                        targets.insert(to);
            for (const auto start : starts) {
                auto past = static_cast<size_t>(start) + 1;
                if (!Made(function, words[static_cast<size_t>(start)]) || variables.contains(LUAU_INSN_A(words[static_cast<size_t>(start)])))
                    continue;
                while (past < words.size() && LUAU_INSN_OP(words[past]) == LOP_CAPTURE)
                    ++past;
                if (past == static_cast<size_t>(start) + 1 || past >= words.size() || targets.contains(static_cast<int32_t>(past)) ||
                    LUAU_INSN_A(words[past]) != LUAU_INSN_A(words[static_cast<size_t>(start)]))
                    continue;
                if (LUAU_INSN_OP(words[past]) == LOP_JUMPIF)
                    words[past] = (words[past] & 0xFFFF0000u) | static_cast<uint32_t>(LOP_JUMP);
                else if (LUAU_INSN_OP(words[past]) == LOP_JUMPIFNOT)
                    words[past] = static_cast<uint32_t>(LOP_NOP);
            }
            while (true) {
                code.live = ssa_oracle::LiveBefore(words, starts);
                bool dropped = false;
                for (const auto start : starts) {
                    auto past = static_cast<size_t>(start) + 1;
                    if (!Made(function, words[static_cast<size_t>(start)]) || variables.contains(LUAU_INSN_A(words[static_cast<size_t>(start)])))
                        continue;
                    while (past < words.size() && LUAU_INSN_OP(words[past]) == LOP_CAPTURE)
                        ++past;
                    if (past < words.size() && !code.live[past][LUAU_INSN_A(words[static_cast<size_t>(start)])]) {
                        std::fill(words.begin() + start, words.begin() + static_cast<std::ptrdiff_t>(past), static_cast<uint32_t>(LOP_NOP));
                        dropped = true;
                    }
                }
                if (!dropped)
                    break;
            }
            return code;
        }

        static int Fresh(State &state) { return Fresh(state, Symbol{}); }
        static int Fresh(State &state, Symbol symbol) {
            state.symbols.push_back(std::move(symbol));
            return static_cast<int>(state.symbols.size()) - 1;
        }
        int Known(State &state, int constant) const {
            // one symbol for one constant: two states that hold another one there both times still agree that all its places hold the same
            for (size_t at = 0; constant != 0 && at < state.symbols.size(); ++at)
                if (state.symbols[at].constant == constant)
                    return static_cast<int>(at);
            const auto &facts = m_constants[static_cast<size_t>(constant)];
            return Fresh(state, {.constant = constant, .truth = facts.falsy ? 0 : 1, .number = facts.number.has_value()});
        }
        std::optional<double> NumberOf(const State &state, int symbol) const { return m_constants[static_cast<size_t>(state.symbols[symbol].constant)].number; }
        // the result of something nobody can notice; done twice with the same values it is one
        static int Compute(State &state, const std::string &key, const std::vector<int> &parts, bool number) {
            const auto alike = [&](const int left, const int right) {
                return left == right || (state.symbols[left].constant != 0 && state.symbols[left].constant == state.symbols[right].constant);
            };
            for (size_t at = 0; at < state.symbols.size(); ++at)
                if (const Symbol &symbol = state.symbols[at]; symbol.computed && symbol.table == key && std::ranges::equal(symbol.parts, parts, alike))
                    return static_cast<int>(at);
            return Fresh(state, {.truth = number ? 1 : -1, .number = number, .table = key, .parts = parts, .computed = true});
        }
        // one value of a list there can be any number of
        static int Item(State &state, int list, int at) {
            return list == state.varargs[0] && static_cast<size_t>(at) + 1 < state.varargs.size() ? state.varargs[static_cast<size_t>(at) + 1]
                                                                                                  : Compute(state, std::format("item {}", at), {list}, false);
        }
        // where types make both numbers the compiler puts the constant of a sum or a product second
        void PutConstantsLast(State &state) const {
            for (Symbol &made : state.symbols)
                if (made.computed && made.number && made.parts.size() == 2 && (made.table == "+" || made.table == "*") && NumberOf(state, made.parts[0]) &&
                    !NumberOf(state, made.parts[1]))
                    std::swap(made.parts[0], made.parts[1]);
        }
        // whether nothing writes the variable `made` takes from a register at `pc` any more, so that it may as well be a copy
        bool StaysAsItIs(const Function &function, int pc, int next, int reg, const Function &made, size_t capture) {
            if (CodeOf(made).writes.contains(static_cast<int>(capture)))
                return false;
            const auto [known, fresh] = m_stays.try_emplace({&function, pc, reg}, true);
            if (!fresh)
                return known->second;
            const auto &words = CodeOf(function).words;
            const auto starts = ssa_oracle::OperationStarts(words);
            std::vector<uint8_t> seen(words.size());
            std::vector<int32_t> pending{next};
            while (!pending.empty()) {
                const int32_t at = pending.back();
                pending.pop_back();
                if (at < 0 || static_cast<size_t>(at) >= words.size() || std::exchange(seen[static_cast<size_t>(at)], uint8_t{1}))
                    continue;
                const uint32_t word = words[static_cast<size_t>(at)];
                if (LUAU_INSN_OP(word) == LOP_CLOSEUPVALS && static_cast<int>(LUAU_INSN_A(word)) <= reg)
                    continue;
                const auto writes = ssa_oracle::Describe(words, starts, static_cast<size_t>(std::ranges::lower_bound(starts, at) - starts.begin())).writes;
                bool written = std::ranges::find(writes, reg) != writes.end() && !(LUAU_INSN_OP(word) == LOP_MOVE && LUAU_INSN_B(word) == LUAU_INSN_A(word));
                if (const Function *other = Made(function, word))
                    for (int taken = at + 1, index = 0;
                         static_cast<size_t>(taken) < words.size() && LUAU_INSN_OP(words[static_cast<size_t>(taken)]) == LOP_CAPTURE; ++taken, ++index)
                        written |= LUAU_INSN_A(words[static_cast<size_t>(taken)]) == LCT_REF &&
                                   static_cast<int>(LUAU_INSN_B(words[static_cast<size_t>(taken)])) == reg && CodeOf(*other).writes.contains(index);
                if (written)
                    return m_stays[{&function, pc, reg}] = false;
                for (const int32_t to : ssa_oracle::Successors(words, at))
                    pending.push_back(to);
            }
            return true;
        }
        // how many list items a table has room for from the start
        static int RoomOf(const Symbol &table) {
            constexpr std::string_view kSized = "table ";
            const auto &text = table.table;
            return text.starts_with(kSized) && !text.starts_with("table of") ? std::atoi(text.c_str() + text.find(' ', kSized.size())) : 0;
        }
        // Puts values into a table from an index on. One after another or all at once, they are one list.
        static void Lists(Symbol &into, int index, const std::vector<int> &values, bool open) {
            const auto spelled = [](const std::pair<int, int> &run) {
                return std::format(" list {}{} of {}", run.first, run.second < 0 ? " ..." : "", std::abs(run.second));
            };
            std::pair<int, int> run{index, static_cast<int>(values.size())};
            if (!into.runs.empty() && into.runs.back().first > 0 && into.runs.back().second > 0 && into.runs.back().first + into.runs.back().second == index) {
                run.first = into.runs.back().first;
                run.second += into.runs.back().second;
                into.table.resize(into.table.size() - spelled(into.runs.back()).size());
                into.runs.pop_back();
            }
            if (open)
                run.second = -run.second;
            into.table += spelled(run);
            into.runs.push_back(run);
            into.parts.insert(into.parts.end(), values.begin(), values.end());
        }
        // Puts a value over the one a table holds under a constant that is no text, where the last one put there is known.
        bool Replaces(const State &state, Symbol &into, int key, int value) const {
            const int constant = state.symbols[key].constant;
            const auto index = NumberOf(state, key);
            size_t at = into.parts.size();
            for (size_t run = into.runs.size(); run-- > 0;) {
                const auto &[first, count] = into.runs[run];
                at -= static_cast<size_t>(std::abs(count));
                if (first == 0) {
                    const auto other = NumberOf(state, into.parts[at]);
                    if (index && other ? *index == *other : state.symbols[into.parts[at]].constant == constant) {
                        into.parts[at + 1] = value;
                        return true;
                    }
                } else if (count < 0) {
                    return false;
                } else if (index && *index >= first && *index < first + count && std::floor(*index) == *index) {
                    into.parts[at + static_cast<size_t>(*index) - static_cast<size_t>(first)] = value;
                    return true;
                }
            }
            return false;
        }
        // the text of a constant string, or what a number becomes that no exponent is written for
        std::optional<std::string> TextOf(const State &state, int symbol) const {
            const auto &key = m_constants[static_cast<size_t>(state.symbols[symbol].constant)].key;
            if (const auto number = NumberOf(state, symbol); number && std::abs(*number) < 1e14 && !(*number == 0 && std::signbit(*number)) &&
                                                             (std::floor(*number) == *number || (std::abs(*number) > 1e-3 && std::abs(*number) < 1e9)))
                return std::floor(*number) == *number ? std::format("{:.0f}", *number) : std::format("{}", *number);
            return key.starts_with("s:") ? std::optional{key.substr(2)} : std::nullopt;
        }
        // `a` of the first program and `b` of the second, or two of one
        bool Same(const State &state, int a, int b) {
            if (a == b)
                return true;
            if (a < 0 || b < 0)
                return false;
            // what holds itself is the same if nothing else tells the two apart
            if (const auto asked = std::ranges::find(m_comparing, std::pair{a, b}); asked != m_comparing.end()) {
                m_leansOn = std::min(m_leansOn, static_cast<size_t>(asked - m_comparing.begin()));
                return true;
            }
            if (m_comparing.empty())
                m_compared.clear();
            else if (const auto known = m_compared.find({a, b}); known != m_compared.end())
                return known->second;
            const size_t depth = m_comparing.size(), before = std::exchange(m_leansOn, depth);
            m_comparing.emplace_back(a, b);
            const bool same = Equal(state, a, b);
            m_comparing.pop_back();
            if (!same || m_leansOn >= depth)
                m_compared.emplace(std::pair{a, b}, same);
            m_leansOn = m_leansOn < depth ? std::min(before, m_leansOn) : before;
            return same;
        }
        bool Equal(const State &state, int a, int b) {
            const Symbol &x = state.symbols[a], &y = state.symbols[b];
            if (x.constant != 0)
                return x.constant == y.constant;
            if (x.computed)
                return y.computed && x.table == y.table && x.parts.size() == y.parts.size() &&
                       std::ranges::equal(x.parts, y.parts, [&](const int left, const int right) { return Same(state, left, right); });
            if (x.alone || y.alone)
                return (x.alone || x.made) && (y.alone || y.made) && EqualFunctions(state, x, y);
            const auto sized = [](const Symbol &symbol) { return symbol.table.starts_with("table ") && !symbol.table.starts_with("table of"); };
            if (!x.IsOwn() || !y.IsOwn() || !x.made != !y.made || x.fields != y.fields || (x.table != y.table && !(m_anyRoom && sized(x) && sized(y))))
                return false;
            if (!x.made || x.made == y.made)
                return x.parts.size() == y.parts.size() &&
                       std::ranges::equal(x.parts, y.parts, [&](const int left, const int right) { return Same(state, left, right); });
            return EqualFunctions(state, x, y);
        }
        // the values a function or a table has, -1 for a variable instead
        static std::vector<int> Parts(const Symbol &symbol) {
            std::vector<int> parts = symbol.parts;
            for (const Place &place : symbol.alone ? symbol.lent : std::vector<Place>{})
                parts.push_back(place.shared ? -1 : place.at);
            return parts;
        }
        bool EqualFunctions(const State &state, const Symbol &x, const Symbol &y) {
            const std::array<std::vector<int>, 2> parts{Parts(x), Parts(y)};
            const std::array<std::vector<Place>, 2> taken{Lent(x), Lent(y)};
            // the other program does without a variable only this one shares
            const auto varies = [&](const Place &place) {
                return place.shared && (!state.cells[place.at].fixed || (state.cells[place.at].only >= 0 && state.cells[place.at].written));
            };
            for (const auto &places : taken)
                for (const Place &place : places)
                    if (place.shared && !varies(place) && state.cells[place.at].written)
                        return false;
            Given given;
            const auto alike = Alike(state, parts[0], parts[1]);
            // by symbol, in each program; a part of a part is numbered after them
            std::array<std::map<int, int>, 2> ids;
            for (size_t at = 0; at < parts[0].size(); ++at)
                ids[0].try_emplace(parts[0][at], 1 + static_cast<int>(at));
            for (size_t at = 0; at < parts[1].size(); ++at)
                ids[1].try_emplace(parts[1][at], 1 + static_cast<int>(alike[at]));
            std::map<int, int> variables;
            int last = static_cast<int>(parts[0].size() + parts[1].size()), lending = 0;
            const auto tell = [&](const auto &self, int which, const Place place, int depth) -> typename Given::One {
                if (varies(place)) {
                    const auto [id, fresh] = variables.try_emplace(place.at, last + 1);
                    last += fresh;
                    return {.shared = true, .id = id->second};
                }
                const int part = place.shared ? state.cells[place.at].held[static_cast<size_t>(which)] : place.at;
                const Symbol &symbol = state.symbols[part];
                typename Given::One one{
                    .constant = symbol.constant,
                    .truth = symbol.truth,
                    .gives = symbol.gives,
                    .object = symbol.IsObject(),
                    .plain = symbol.plain,
                    .number = symbol.number,
                    .real = symbol.real,
                    .calls = Called(symbol)
                };
                if (one.constant != 0)
                    return one;
                const auto [id, fresh] = ids[static_cast<size_t>(which)].try_emplace(part, 0);
                if (fresh) {
                    const auto other = ids[static_cast<size_t>(1 - which)].find(part);
                    id->second = other != ids[static_cast<size_t>(1 - which)].end() ? other->second : ++last;
                }
                one.id = id->second;
                // a function goes with what it takes along itself, so that it can be gone into there
                const Function *body = symbol.made ? symbol.made : symbol.calls;
                if (const auto lent = Lent(symbol);
                    body && !one.calls && (depth == 0 || fresh) && depth < 3 && ++lending < 24 &&
                    std::ranges::none_of(
                        lent, [&](const Place &taken) { return taken.shared && (state.cells[taken.at].fixed || state.cells[taken.at].only >= 0); }
                    )) {
                    one.calls = body;
                    for (const Place &taken : lent)
                        one.lent.push_back(self(self, which, taken, depth + 1));
                }
                return one;
            };
            for (int which = 0; which < 2; ++which)
                for (const Place &place : taken[static_cast<size_t>(which)])
                    given.values[which].push_back(tell(tell, which, place, 0));
            return Functions(x.made ? *x.made : *x.calls, y.made ? *y.made : *y.calls, given);
        }
        // what calling it runs, where that takes no variables along
        static const Function *Called(const Symbol &symbol) {
            return symbol.made ? (symbol.parts.empty() ? symbol.made : nullptr) : symbol.lent.empty() ? symbol.calls : nullptr;
        }
        static std::vector<Place> Lent(const Symbol &symbol) {
            std::vector<Place> lent = symbol.lent;
            for (const int part : symbol.made ? symbol.parts : std::vector<int>{})
                lent.push_back({false, part});
            return lent;
        }
        // all the places a side has, also those of the calls it is in
        static void EachPlace(Side &side, const auto &visit) {
            for (auto *places : {&side.registers, &side.upvalues})
                for (Place &place : *places)
                    visit(place);
            for (Caller &caller : side.callers)
                for (auto *places : {&caller.registers, &caller.upvalues})
                    for (Place &place : *places)
                        visit(place);
        }
        // which part of the first each part of the second is, no object being two; past them all if none
        std::vector<std::ptrdiff_t> Alike(const State &state, const std::vector<int> &first, const std::vector<int> &second) {
            std::vector<std::ptrdiff_t> alike;
            for (const int part : second) {
                const auto known = std::ranges::find(second, part) - second.begin();
                if (known < std::ssize(alike)) {
                    alike.push_back(alike[static_cast<size_t>(known)]);
                    continue;
                }
                const auto found = std::ranges::find_if(first, [&](const int &other) {
                    return other >= 0 && Same(state, other, part) &&
                           !((state.symbols[other].IsOwn() || state.symbols[other].alone) && std::ranges::contains(alike, &other - first.data()));
                });
                alike.push_back(found != first.end() ? found - first.begin() : std::ssize(first) + known);
            }
            return alike;
        }

        // Two objects found to be the same are one from here on: others may have got hold of it. What it holds goes with it.
        // False where one of them is another object of the other program already.
        bool Unite(State &state, int a, int b) {
            const auto own = [&](int symbol) { return state.symbols[symbol].IsOwn() || state.symbols[symbol].alone; };
            if (a == b || a < 0 || b < 0 || (!own(a) && !own(b)))
                return true;
            if (!own(a) || !own(b))
                return false;
            const Symbol x = state.symbols[a], y = state.symbols[b];
            for (const auto *cells : {&x.cells, &y.cells})
                for (const int cell : *cells)
                    state.cells[cell].given = true;
            for (const Symbol *function : {&x, &y})
                for (const Place &place : function->alone ? function->lent : std::vector<Place>{})
                    if (place.shared) {
                        Cell &cell = state.cells[place.at];
                        cell.given = true;
                        cell.fixed &= cell.only < 0 || !cell.written;
                        cell.only = -1;
                    }
            const bool inOrder = x.made == y.made && !x.alone && !y.alone;
            const auto alike = inOrder ? std::vector<std::ptrdiff_t>{} : Alike(state, Parts(x), Parts(y));
            const int one =
                Fresh(state, {.truth = 1, .gives = x.gives, .calls = x.made ? x.made : x.calls, .lent = Lent(x), .object = true, .plain = x.plain && y.plain});
            const auto replace = [&](int &held) {
                if (held == a || held == b)
                    held = one;
            };
            for (Side &side : state.sides) {
                EachPlace(side, [&](Place &place) {
                    if (!place.shared)
                        replace(place.at);
                });
                replace(side.carried);
                replace(side.tailValue);
            }
            for (Cell &cell : state.cells)
                for (int &held : cell.held)
                    replace(held);
            for (Symbol &symbol : state.symbols) {
                for (int &part : symbol.parts)
                    replace(part);
                for (Place &place : symbol.lent)
                    if (!place.shared)
                        replace(place.at);
            }
            for (int *held : m_alsoHeld)
                replace(*held);
            for (size_t at = 0; at < Parts(y).size(); ++at) {
                const size_t like = inOrder ? at : static_cast<size_t>(alike[at]);
                if (like < Parts(x).size() && !Unite(state, Parts(state.symbols[a])[like], Parts(state.symbols[b])[at]))
                    return false;
            }
            return true;
        }
        static int Read(State &state, int side, int reg) {
            auto &place = state.sides[side].registers[static_cast<size_t>(reg)];
            int &held = place.shared ? state.cells[place.at].held[side] : place.at;
            if (held < 0)
                held = Fresh(state);
            return held;
        }
        static void Write(State &state, int side, int reg, int symbol) {
            if (auto &place = state.sides[side].registers[static_cast<size_t>(reg)]; place.shared)
                Assign(state, side, place.at, symbol);
            else
                place.at = symbol;
        }
        // a function that took what `cell` held is none of known values once that can change
        static void Changes(Symbol &symbol, int cell) {
            if (!std::ranges::contains(symbol.cells, cell))
                return;
            symbol.made = nullptr;
            symbol.parts.clear();
            symbol.cells.clear();
            symbol.object = true;
        }
        static void Assign(State &state, int side, int at, int value) {
            Cell &cell = state.cells[at];
            if (cell.fixed && cell.held[side] != value) {
                for (Symbol &symbol : state.symbols)
                    Changes(symbol, at);
                if (!cell.given)
                    cell.held[1 - side] = value;
            }
            cell.held[side] = value;
        }

        // whether `symbol` equals the constant, where that is known
        std::optional<bool> Equals(const State &state, int symbol, int constant) const {
            const auto &known = state.symbols[symbol];
            const auto &asked = m_constants[static_cast<size_t>(constant)];
            const auto same = [&](int held) {
                const auto &facts = m_constants[static_cast<size_t>(held)];
                return facts.number && asked.number ? *facts.number == *asked.number : held == constant;
            };
            if (known.constant != 0)
                return same(known.constant);
            for (const auto &[held, holds] : known.equals)
                if (held == constant)
                    return holds;
            if ((known.truth >= 0 && (known.truth == 1) == asked.falsy) || (known.number && !asked.number) || known.IsObject())
                return false;
            for (const auto &[held, holds] : known.equals)
                if (holds)
                    return same(held);
            return std::nullopt;
        }
        // False where it cannot be after what is known already.
        bool Learn(State &state, int symbol, int constant, bool holds) {
            auto &known = state.symbols[symbol];
            if (constant == 0) {
                known.truth = holds;
            } else {
                const auto &facts = m_constants[static_cast<size_t>(constant)];
                known.equals.emplace_back(constant, holds);
                std::ranges::sort(known.equals);
                // -0 equals 0 without being it
                if (holds && !(facts.number && *facts.number == 0))
                    known.constant = constant;
                if (holds) {
                    known.truth = !facts.falsy;
                    known.number = facts.number.has_value();
                }
            }
            const bool notNil = std::ranges::contains(known.equals, std::pair{m_nil, false}),
                       notFalse = std::ranges::contains(known.equals, std::pair{m_false, false});
            if (known.truth < 0 && notNil && notFalse)
                known.truth = 1;
            if (known.truth == 0 && known.constant == 0 && (notNil || notFalse))
                known.constant = notNil ? m_false : m_nil;
            return Follows(state);
        }
        // What the answers of the comparisons say about the numbers compared. False where they cannot all be.
        bool Follows(State &state) {
            for (bool changed = true; changed;) {
                changed = false;
                for (Symbol &made : state.symbols)
                    if (made.computed && made.number && made.constant == 0 && (made.parts.size() == 2 || made.table == "minus")) {
                        const auto first = NumberOf(state, made.parts[0]), second = made.parts.size() == 2 ? NumberOf(state, made.parts[1]) : first;
                        if (!first || !second || (made.table != "minus" && std::string_view("+-*/%^").find(made.table[0]) == std::string_view::npos))
                            continue;
                        made.constant = Number(made.table == "minus" ? -*first : Calculated(made.table, *first, *second));
                        changed = true;
                    }
                for (const Symbol &answer : state.symbols) {
                    if (!answer.computed || answer.truth < 0 || answer.parts.size() != 2)
                        continue;
                    const auto first = NumberOf(state, answer.parts[0]), second = NumberOf(state, answer.parts[1]);
                    const bool equality = answer.table == "==";
                    if (answer.truth == 1 && answer.table.starts_with('<'))
                        for (const int part : answer.parts)
                            state.symbols[static_cast<size_t>(part)].real = true;
                    if (first && second && (equality || answer.table == "<" || answer.table == "<="))
                        if ((equality ? *first == *second : answer.table == "<" ? *first < *second : *first <= *second) != (answer.truth == 1))
                            return false;
                    if (!equality)
                        continue;
                    for (int which = 0; which < 2; ++which) {
                        const Symbol &one = state.symbols[answer.parts[static_cast<size_t>(which)]];
                        Symbol &other = state.symbols[answer.parts[static_cast<size_t>(1 - which)]];
                        if (answer.truth == 1 && one.number && !other.number) {
                            if (other.IsObject() || other.truth == 0 || other.constant != 0)
                                return false;
                            other.number = changed = true;
                            other.truth = 1;
                        }
                        if (one.constant != 0 && other.constant == 0 && !std::ranges::contains(other.equals, one.constant, &std::pair<int, bool>::first)) {
                            other.equals.emplace_back(one.constant, answer.truth == 1);
                            std::ranges::sort(other.equals);
                            if (answer.truth == 1 && NumberOf(state, answer.parts[static_cast<size_t>(which)]) != 0.0)
                                other.constant = one.constant;
                            changed = true;
                        }
                    }
                }
            }
            return true;
        }

        // what a table nobody else has holds under a constant, where that is known
        std::optional<int> Held(State &state, int table, int key) const {
            const Symbol from = state.symbols[table];
            const auto &facts = m_constants[static_cast<size_t>(state.symbols[key].constant)];
            if (!from.IsTable() || (!facts.number && !facts.key.starts_with("s:")))
                return std::nullopt;
            int held = -1;
            if (!facts.number) {
                for (size_t at = 0; at < from.fields; at += 2)
                    if (state.symbols[from.parts[at]].constant == state.symbols[key].constant)
                        held = from.parts[at + 1];
            } else {
                size_t at = from.fields;
                for (const auto &[first, count] : from.runs) {
                    const double index = *facts.number - first;
                    if (first == 0) {
                        if (const auto number = NumberOf(state, from.parts[at]); number && *number == *facts.number)
                            held = from.parts[at + 1];
                    } else if (index >= 0 && index < count && std::floor(index) == index) {
                        held = from.parts[at + static_cast<size_t>(index)];
                    } else if (index >= std::abs(count) - 1 && count < 0) {
                        // a list too short for it leaves what was there
                        if (held >= 0 || index > 64 || std::floor(index) != index)
                            return std::nullopt;
                        held = Item(state, from.parts[at + static_cast<size_t>(std::abs(count)) - 1], static_cast<int>(index) - std::abs(count) + 1);
                    } else if (index >= 0 && count < 0 && std::floor(index) == index) {
                        held = from.parts[at + static_cast<size_t>(index)];
                    }
                    at += static_cast<size_t>(std::abs(count));
                }
            }
            return held >= 0 ? held : Known(state, m_nil);
        }

        // the numbers the compiler has for library functions, by the symbols that stand for them
        static const std::unordered_map<std::string, int> &Builtins() {
            static const std::unordered_map<std::string, int> known = [] {
                std::unordered_map<std::string, int> builtins;
                const std::unique_ptr<lua_State, void (*)(lua_State *)> owned{luaL_newstate(), lua_close};
                lua_State *state = owned.get();
                luaL_openlibs(state);
                Luau::CompileOptions options;
                options.optimizationLevel = 1;
                const auto add = [&](const std::string &symbol, const std::string &spelled) {
                    const auto chunk = Deserializer{}.Deserialize(Luau::compile("return " + spelled + "(x)", options));
                    for (const auto &instruction : chunk && chunk->lpMainFunction ? chunk->lpMainFunction->instructions : std::vector<LuauInstruction>{})
                        if (instruction.GetOpCode() == LOP_FASTCALL || instruction.GetOpCode() == LOP_FASTCALL1) {
                            builtins.emplace(symbol, LUAU_INSN_A(instruction.instruction));
                            return;
                        }
                };
                lua_pushvalue(state, LUA_GLOBALSINDEX);
                for (lua_pushnil(state); lua_next(state, 1) != 0; lua_pop(state, 1)) {
                    const std::string name = lua_tostring(state, 2);
                    if (lua_isfunction(state, 3))
                        add("global s:" + name, name);
                    if (name != "_G" && lua_istable(state, 3))
                        for (lua_pushnil(state); lua_next(state, 3) != 0; lua_pop(state, 1))
                            if (lua_isfunction(state, 5))
                                add("global s:" + name + " s:" + lua_tostring(state, 4), name + "." + lua_tostring(state, 4));
                }
                return builtins;
            }();
            return known;
        }
        // a field of a library; the libraries can only be read
        std::optional<int> Field(State &state, int table, int key) {
            const Symbol &from = state.symbols[table];
            const auto &name = m_constants[static_cast<size_t>(state.symbols[key].constant)].key;
            const auto library =
                from.computed && from.parts.empty() && from.table.starts_with("global ") ? Library().find(from.table.substr(7)) : Library().end();
            if (library == Library().end() || !library->second || !name.starts_with("s:"))
                return std::nullopt;
            // optimized code holds these as numbers
            if (from.table == "global s:math" && (name == "s:huge" || name == "s:pi"))
                return Known(state, Number(name == "s:pi" ? std::numbers::pi : std::numeric_limits<double>::infinity()));
            return Compute(state, from.table + " " + name, {}, false);
        }

        int Global(State &state, const std::string &name) {
            return m_fixed.contains(name) ? Compute(state, "global " + name, {}, false) : Compute(state, "global " + name, {state.world}, false);
        }

        static void Put(std::string &key, int value) { key.append(reinterpret_cast<const char *>(&value), sizeof value); }

        // what a side holds on its way round a loop, for telling that it comes back the same
        std::string Around(const State &state, int which, int pc) {
            std::string key;
            const auto put = [&](int symbol) {
                const int constant = symbol < 0 ? 0 : state.symbols[symbol].constant;
                Put(key, constant ? -constant - 2 : symbol);
            };
            Put(key, pc);
            const Side &side = state.sides[which];
            Put(key, static_cast<int>(side.callers.size()));
            const auto &live = CodeOf(*side.function).live[static_cast<size_t>(pc)];
            for (size_t reg = 0; reg < side.registers.size(); ++reg)
                if (!side.registers[reg].shared && live[reg])
                    put(side.registers[reg].at);
            for (const Cell &cell : state.cells)
                put(cell.held[which]);
            return key;
        }

        static double Calculated(std::string_view op, double a, double b) {
            switch (op[0]) {
            case '+':
                return a + b;
            case '-':
                return a - b;
            case '*':
                return a * b;
            case '%':
                return a - std::floor(a / b) * b;
            case '^':
                return std::pow(a, b);
            default:
                return op.size() > 1 ? std::floor(a / b) : a / b;
            }
        }

        // What a call of a library function gives for constants, as the compiler works it out; it takes the library to be what it is.
        std::optional<int> Folded(State &state, int which, const Function &function, int pc) {
            if (const uint32_t insn = CodeOf(function).words[static_cast<size_t>(pc)]; LUAU_INSN_OP(insn) == LOP_CALL || LUAU_INSN_OP(insn) == LOP_CALLFB) {
                const int callee = Read(state, which, static_cast<int>(LUAU_INSN_A(insn)));
                const auto known = callee < 0 ? Builtins().end() : Builtins().find(state.symbols[callee].table);
                if (known == Builtins().end() || LUAU_INSN_B(insn) == 0)
                    return std::nullopt;
                std::vector<int> given;
                for (int at = 1; at < static_cast<int>(LUAU_INSN_B(insn)); ++at)
                    given.push_back(Read(state, which, static_cast<int>(LUAU_INSN_A(insn)) + at));
                return Folded(state, known->second, given);
            }
            const auto &words = CodeOf(function).words;
            const uint32_t insn = words[static_cast<size_t>(pc)];
            const auto call = static_cast<size_t>(pc) + 1 + LUAU_INSN_C(insn);
            const uint32_t aux = static_cast<size_t>(pc) + 1 < words.size() ? words[static_cast<size_t>(pc) + 1] : 0;
            if (call >= words.size() || (LUAU_INSN_OP(words[call]) != LOP_CALL && LUAU_INSN_OP(words[call]) != LOP_CALLFB))
                return std::nullopt;
            std::vector<int> given;
            const int first = LUAU_INSN_B(insn);
            switch (LUAU_INSN_OP(insn)) {
            case LOP_FASTCALL:
                if (LUAU_INSN_B(words[call]) == 0)
                    return std::nullopt;
                for (int at = 1; at < static_cast<int>(LUAU_INSN_B(words[call])); ++at)
                    given.push_back(Read(state, which, static_cast<int>(LUAU_INSN_A(words[call])) + at));
                break;
            case LOP_FASTCALL1:
                given = {Read(state, which, first)};
                break;
            case LOP_FASTCALL2:
                given = {Read(state, which, first), Read(state, which, static_cast<int>(aux & 0xFF))};
                break;
            case LOP_FASTCALL2K:
                given = {Read(state, which, first), Known(state, aux < CodeOf(function).constants.size() ? CodeOf(function).constants[aux] : 0)};
                break;
            case LOP_FASTCALL3:
                given = {Read(state, which, first), Read(state, which, static_cast<int>(aux & 0xFF)), Read(state, which, static_cast<int>(aux >> 8 & 0xFF))};
                break;
            default:
                return std::nullopt;
            }
            return Folded(state, LUAU_INSN_A(insn), given);
        }
        std::optional<int> Folded(State &state, int builtin, const std::vector<int> &given) {
            std::vector<Luau::Compile::Constant> constants;
            for (const int symbol : given) {
                const int id = state.symbols[static_cast<size_t>(symbol)].constant;
                const auto &facts = m_constants[static_cast<size_t>(id)];
                auto &constant = constants.emplace_back();
                if (id == m_nil) {
                    constant.type = Luau::Compile::Constant::Type_Nil;
                } else if (id == m_true || id == m_false) {
                    constant.type = Luau::Compile::Constant::Type_Boolean;
                    constant.valueBoolean = id == m_true;
                } else if (facts.number) {
                    constant.type = Luau::Compile::Constant::Type_Number;
                    constant.valueNumber = *facts.number;
                } else if (facts.key.starts_with("s:")) {
                    constant.type = Luau::Compile::Constant::Type_String;
                    constant.valueString = facts.key.c_str() + 2;
                    constant.stringLength = static_cast<unsigned>(facts.key.size() - 2);
                } else {
                    return std::nullopt;
                }
            }
            if (!m_names) {
                m_pages = std::make_unique<Luau::Allocator>();
                m_names = std::make_unique<Luau::AstNameTable>(*m_pages);
            }
            const auto result = Luau::Compile::foldBuiltin(*m_names, builtin, constants.data(), constants.size(), false);
            switch (result.type) {
            case Luau::Compile::Constant::Type_Nil:
                return Known(state, m_nil);
            case Luau::Compile::Constant::Type_Boolean:
                return Known(state, result.valueBoolean ? m_true : m_false);
            case Luau::Compile::Constant::Type_Number:
                return Known(state, Number(result.valueNumber));
            case Luau::Compile::Constant::Type_String:
                return Known(state, Text(std::string(result.valueString, result.stringLength)));
            default:
                return std::nullopt;
            }
        }

        // Takes a side to the next thing it does that can be noticed, or to a question about a value nothing is known of yet.
        std::optional<Step> Advance(State &state, int which) {
            Side &side = state.sides[which];
            std::set<std::string> passed;
            for (int steps = 0; steps < kSilentSteps; ++steps) {
                const Function &function = *side.function;
                const Code &written = CodeOf(function);
                const auto &code = written.words;
                if (side.pc < 0 || static_cast<size_t>(side.pc) >= code.size())
                    return std::nullopt;
                const uint32_t insn = code[side.pc];
                const uint32_t aux = static_cast<size_t>(side.pc) + 1 < code.size() ? code[side.pc + 1] : 0;
                const auto op = static_cast<LuauOpcode>(LUAU_INSN_OP(insn));
                const int a = LUAU_INSN_A(insn), b = LUAU_INSN_B(insn), c = LUAU_INSN_C(insn), d = LUAU_INSN_D(insn);
                const int next = side.pc + Luau::getOpLength(op), target = side.pc + 1 + d;
                const auto read = [&](int reg) { return Read(state, which, reg); };
                const auto write = [&](int reg, int symbol) { Write(state, which, reg, symbol); };
                const auto constant = [&](uint32_t index) { return index < written.constants.size() ? written.constants[index] : 0; };
                const auto known = [&](uint32_t index) { return Known(state, constant(index)); };
                const auto text = [&](uint32_t index) { return m_constants[static_cast<size_t>(constant(index))].key; };
                const auto number = [&](int symbol) { return NumberOf(state, symbol); };
                const auto ask = [&](int symbol, int about = 0) {
                    Step step;
                    step.kind = Step::Split;
                    step.asked = symbol;
                    step.constant = about;
                    return step;
                };
                const auto does = [&](Step::Kind kind, std::string key, std::vector<int> operands, bool runsCode = true) {
                    Step step;
                    step.kind = kind;
                    step.key = std::move(key);
                    step.operands = std::move(operands);
                    step.next = next;
                    step.runsCode = runsCode;
                    return step;
                };
                const auto gives = [&](std::string key, std::vector<int> operands, bool runsCode = true) {
                    auto step = does(Step::Value, std::move(key), std::move(operands), runsCode);
                    step.results = {{a, 0}};
                    return step;
                };
                const auto tests = [&](std::string key, std::vector<int> operands, int yes, int no, bool runsCode = true) {
                    auto step = does(Step::Test, std::move(key), std::move(operands), runsCode);
                    step.next = yes;
                    step.otherwise = no;
                    return step;
                };
                const auto range = [&](int from, int count) {
                    std::vector<int> values;
                    for (int at = 0; at < count; ++at)
                        values.push_back(read(from + at));
                    return values;
                };
                const bool openList = side.tailCount < 0;
                // the values from a register up to the open list and the list itself
                const auto open = [&](int from) {
                    auto values = range(from, side.tail - from + (std::max)(side.tailCount, 0));
                    if (openList)
                        values.push_back(side.tailValue);
                    return values;
                };
                const auto truth = [&](int symbol) { return state.symbols[symbol].truth; };
                // whether going there is going round for ever: nothing on the way made anything new
                const auto endless = [&](int to) {
                    const bool back = to <= side.pc;
                    side.turned |= back;
                    side.pc = to;
                    return back && steps > 40 && !passed.insert(Around(state, which, to)).second;
                };
                const auto hangs = [&] {
                    Step step;
                    step.kind = Step::Hang;
                    step.key = "an endless loop";
                    return step;
                };
                const auto calculates = [&](const int left, const int right) -> std::optional<Step> {
                    if (const auto x = number(left), y = number(right); x && y) {
                        write(a, Known(state, Number(Calculated(Arithmetic(op), *x, *y))));
                        return std::nullopt;
                    }
                    if (!state.symbols[left].number || !state.symbols[right].number)
                        return gives(Arithmetic(op), {left, right});
                    write(a, Compute(state, Arithmetic(op), {left, right}, true));
                    return std::nullopt;
                };
                // a test nobody can notice; one that a loop comes back to is a step all the same, for the states met there to be told apart
                const auto decides = [&](const char *key, const std::vector<int> &operands, int yes, int no) -> std::optional<Step> {
                    const int answer = Compute(state, key, operands, false);
                    if (truth(answer) < 0 && side.turned)
                        return tests(key, operands, yes, no, false);
                    if (truth(answer) < 0)
                        return ask(answer);
                    if (endless(truth(answer) == 1 ? yes : no))
                        return hangs();
                    return std::nullopt;
                };
                const auto compares = [&](const char *key, int left, int right, int yes, int no) -> std::optional<Step> {
                    if (const auto x = number(left), y = number(right); x && y) {
                        if (endless((key[1] ? *x <= *y : *x < *y) ? yes : no))
                            return hangs();
                        return std::nullopt;
                    }
                    if (state.symbols[left].number && state.symbols[right].number)
                        return decides(key, {left, right}, yes, no);
                    return tests(key, {left, right}, yes, no);
                };
                // puts something into a table nobody else has yet
                const auto fills = [&](int table, int key, int value) {
                    Symbol &into = state.symbols[table];
                    const auto &facts = m_constants[static_cast<size_t>(state.symbols[key].constant)];
                    if (!into.IsTable() || state.symbols[key].constant == 0 || facts.falsy || (facts.number && std::isnan(*facts.number)))
                        return false;
                    if (!facts.key.starts_with("s:") && Replaces(state, into, key, value))
                        return true;
                    if (facts.number && *facts.number >= 1 && *facts.number <= RoomOf(into) && std::floor(*facts.number) == *facts.number) {
                        Lists(into, static_cast<int>(*facts.number), {value}, false);
                        return true;
                    }
                    if (!facts.key.starts_with("s:")) {
                        into.table += " =";
                        into.runs.emplace_back(0, 2);
                        into.parts.insert(into.parts.end(), {key, value});
                        return true;
                    }
                    size_t at = 0;
                    while (at < into.fields && state.symbols[into.parts[at]].constant < state.symbols[key].constant)
                        at += 2;
                    const auto place = into.parts.begin() + static_cast<std::ptrdiff_t>(at);
                    const bool there = at < into.fields && state.symbols[into.parts[at]].constant == state.symbols[key].constant;
                    if (state.symbols[value].constant == m_nil) {
                        if (there)
                            into.parts.erase(place, place + 2), into.fields -= 2;
                    } else if (there) {
                        into.parts[at + 1] = value;
                    } else {
                        into.parts.insert(place, {key, value});
                        into.fields += 2;
                    }
                    return true;
                };
                if ((b == 0 && (op == LOP_CALL || op == LOP_CALLFB || op == LOP_RETURN)) || (c == 0 && op == LOP_SETLIST))
                    if (side.tail < 0)
                        return std::nullopt;

                if (Luau::isFastCall(op)) {
                    if (const auto folded = Folded(state, which, function, side.pc)) {
                        side.pc += 1 + c;
                        const uint32_t call = code[static_cast<size_t>(side.pc)];
                        const int into = LUAU_INSN_A(call), count = static_cast<int>(LUAU_INSN_C(call)) - 1;
                        if (count < 0)
                            side.tail = into, side.tailCount = 1, side.tailValue = -1;
                        for (int at = 0; at < (count < 0 ? 1 : count); ++at)
                            write(into + at, at == 0 ? *folded : Known(state, m_nil));
                        side.pc += Luau::getOpLength(static_cast<LuauOpcode>(LUAU_INSN_OP(call)));
                        continue;
                    }
                    side.pc = next;
                    continue;
                }
                switch (op) {
                case LOP_NOP:
                case LOP_FINCONSTRUCT: // the call after it does the same
                case LOP_PREPVARARGS:
                case LOP_COVERAGE:
                case LOP_NATIVECALL:
                    break;
                case LOP_LOADNIL:
                    write(a, Known(state, m_nil));
                    break;
                case LOP_LOADB:
                    write(a, Known(state, b ? m_true : m_false));
                    side.pc += 1 + c;
                    continue;
                case LOP_LOADN:
                    write(a, Known(state, Number(d)));
                    break;
                case LOP_LOADK:
                case LOP_LOADKX: {
                    const uint32_t index = op == LOP_LOADK ? static_cast<uint32_t>(d) : aux;
                    if (constant(index) == 0)
                        return std::nullopt;
                    write(a, known(index));
                    break;
                }
                case LOP_MOVE:
                    write(a, read(b));
                    break;
                case LOP_GETUPVAL: {
                    const auto &place = side.upvalues[static_cast<size_t>(b)];
                    write(a, place.shared ? state.cells[place.at].held[which] : place.at);
                    break;
                }
                case LOP_SETUPVAL: {
                    const auto &place = side.upvalues[static_cast<size_t>(b)];
                    if (!place.shared && place.at == read(a))
                        break;
                    if (!place.shared)
                        return std::nullopt;
                    Assign(state, which, place.at, read(a));
                    break;
                }
                case LOP_CLOSEUPVALS:
                    for (size_t reg = static_cast<size_t>(a); reg < side.registers.size(); ++reg)
                        if (side.registers[reg].shared)
                            side.registers[reg] = {false, read(static_cast<int>(reg))};
                    break;
                case LOP_JUMP:
                case LOP_JUMPBACK:
                case LOP_JUMPX:
                    if (endless(op == LOP_JUMPX ? side.pc + 1 + LUAU_INSN_E(insn) : target))
                        return hangs();
                    continue;
                case LOP_JUMPIF:
                case LOP_JUMPIFNOT:
                    if (truth(read(a)) < 0)
                        return ask(read(a));
                    if (endless((truth(read(a)) == 1) == (op == LOP_JUMPIF) ? target : next))
                        return hangs();
                    continue;
                case LOP_AND:
                case LOP_OR:
                case LOP_ANDK:
                case LOP_ORK: {
                    if (truth(read(b)) < 0)
                        return ask(read(b));
                    const bool first = (truth(read(b)) == 1) == (op == LOP_OR || op == LOP_ORK);
                    write(a, first ? read(b) : op == LOP_AND || op == LOP_OR ? read(c) : known(static_cast<uint32_t>(c)));
                    break;
                }
                case LOP_NOT:
                    if (truth(read(b)) < 0)
                        return ask(read(b));
                    write(a, Known(state, truth(read(b)) == 1 ? m_false : m_true));
                    break;
                case LOP_JUMPXEQKNIL:
                case LOP_JUMPXEQKB:
                case LOP_JUMPXEQKN:
                case LOP_JUMPXEQKS: {
                    const int about = op == LOP_JUMPXEQKNIL ? m_nil : op == LOP_JUMPXEQKB ? (aux & 1 ? m_true : m_false) : constant(aux & 0xFFFFFF);
                    if (about == 0)
                        return std::nullopt;
                    const auto equal = Equals(state, read(a), about);
                    if (!equal)
                        return ask(read(a), about);
                    if (endless(*equal != (aux >> 31 != 0) ? target : next))
                        return hangs();
                    continue;
                }
                case LOP_JUMPIFEQ:
                case LOP_JUMPIFNOTEQ: {
                    int left = read(a), right = read(static_cast<int>(aux & 0xFF));
                    if (state.symbols[left].constant != 0)
                        std::swap(left, right);
                    if (const int about = state.symbols[right].constant; about != 0 && !m_constants[static_cast<size_t>(about)].key.starts_with("v:")) {
                        const auto equal = Equals(state, left, about);
                        if (!equal)
                            return ask(left, about);
                        if (endless(*equal == (op == LOP_JUMPIFEQ) ? target : next))
                            return hangs();
                        continue;
                    }
                    if (left == right && state.symbols[left].real) {
                        if (endless(op == LOP_JUMPIFEQ ? target : next))
                            return hangs();
                        continue;
                    }
                    // a table nobody else has is equal to itself alone
                    if (const Symbol &x = state.symbols[left], &y = state.symbols[right];
                        x.IsTable() || y.IsTable() || (x.IsObject() && y.number) || (x.number && y.IsObject())) {
                        if (endless((left == right) == (op == LOP_JUMPIFEQ) ? target : next))
                            return hangs();
                        continue;
                    }
                    if (state.symbols[left].number || state.symbols[right].number) {
                        if (auto step = decides(
                                "==", {(std::min)(left, right), (std::max)(left, right)}, op == LOP_JUMPIFEQ ? target : next, op == LOP_JUMPIFEQ ? next : target
                            ))
                            return step;
                        continue;
                    }
                    return op == LOP_JUMPIFEQ ? tests("==", {left, right}, target, next) : tests("==", {left, right}, next, target);
                }
                case LOP_JUMPIFLT:
                case LOP_JUMPIFNOTLT:
                case LOP_JUMPIFLE:
                case LOP_JUMPIFNOTLE: {
                    const bool straight = op == LOP_JUMPIFLT || op == LOP_JUMPIFLE;
                    if (auto step = compares(
                            op == LOP_JUMPIFLT || op == LOP_JUMPIFNOTLT ? "<" : "<=", read(a), read(static_cast<int>(aux & 0xFF)), straight ? target : next,
                            straight ? next : target
                        ))
                        return step;
                    continue;
                }
                case LOP_GETVARARGS:
                    if (b == 0) {
                        side.tail = a;
                        side.tailValue = state.varargs[0];
                        side.tailCount = -1;
                    }
                    for (int at = 0; at < b - 1; ++at)
                        write(a + at, state.varargs[static_cast<size_t>(at) + 1]);
                    break;
                case LOP_GETGLOBAL:
                    write(a, Global(state, text(aux)));
                    break;
                case LOP_SETGLOBAL:
                    return does(Step::Value, "set global " + text(aux), {read(a)});
                case LOP_GETIMPORT: {
                    const int count = static_cast<int>(aux >> 30);
                    const uint32_t name = aux >> (20 - 10 * side.part) & 1023;
                    if (side.part == 0) {
                        const int value = Global(state, text(name));
                        if (count == 1) {
                            write(a, value);
                            break;
                        }
                        side.carried = value;
                        side.part = 1;
                        continue;
                    }
                    if (const auto field = Field(state, side.carried, known(name))) {
                        side.carried = *field;
                        if (++side.part < count)
                            continue;
                        write(a, *field);
                        side.part = 0;
                        side.carried = -1;
                        break;
                    }
                    auto step = gives("index", {side.carried, known(name)});
                    if (side.part + 1 < count) {
                        step.results.clear();
                        step.carries = true;
                        step.part = side.part + 1;
                        step.next = side.pc;
                    }
                    return step;
                }
                case LOP_GETTABLE:
                case LOP_GETTABLEKS:
                case LOP_GETTABLEN: {
                    const int key = op == LOP_GETTABLE ? read(c) : op == LOP_GETTABLEKS ? known(aux) : Known(state, Number(c + 1));
                    if (const auto held = Held(state, read(b), key)) {
                        write(a, *held);
                        break;
                    }
                    if (const auto field = Field(state, read(b), key)) {
                        write(a, *field);
                        break;
                    }
                    // whatever it is, nobody sees it read; it must not be another name for something known by its own
                    if (const Symbol from = state.symbols[read(b)];
                        from.IsTable() && std::ranges::none_of(from.parts, [&](const int part) { return state.symbols[part].IsOwn(); })) {
                        auto parts = from.parts;
                        parts.push_back(key);
                        write(a, Compute(state, std::format("in {} {}", from.table, from.fields), parts, false));
                        break;
                    }
                    return gives("index", {read(b), key});
                }
                case LOP_SETTABLE:
                case LOP_SETTABLEKS:
                case LOP_SETTABLEN: {
                    const int key = op == LOP_SETTABLE ? read(c) : op == LOP_SETTABLEKS ? known(aux) : Known(state, Number(c + 1));
                    const int value = read(a), table = read(b);
                    if (fills(table, key, value))
                        break;
                    // into a table nobody else has it can raise, and runs nothing
                    return does(Step::Value, "store", {value, table, key}, !state.symbols[static_cast<size_t>(table)].IsTable());
                }
                case LOP_NAMECALL: {
                    if (const auto held = Held(state, read(b), known(aux))) {
                        write(a + 1, read(b));
                        write(a, *held);
                        break;
                    }
                    auto step = gives("method", {read(b), known(aux)});
                    step.copies = read(b);
                    step.copiedTo = a + 1;
                    return step;
                }
                case LOP_CALL:
                case LOP_CALLFB: {
                    // of a list that a call walked into returns, as many values as its caller takes
                    int count = c - 1;
                    if (c == 0 && !side.callers.empty() && side.callers.back().count >= 0) {
                        auto returns = static_cast<size_t>(next);
                        while (returns < code.size() && LUAU_INSN_OP(code[returns]) == LOP_CLOSEUPVALS)
                            ++returns;
                        if (returns < code.size() && LUAU_INSN_OP(code[returns]) == LOP_RETURN && LUAU_INSN_B(code[returns]) == 0)
                            count = (std::max)(side.callers.back().count - (a - static_cast<int>(LUAU_INSN_A(code[returns]))), 0);
                    }
                    if (const auto folded = c == 0 ? std::nullopt : Folded(state, which, function, side.pc)) {
                        for (int at = 0; at < count; ++at)
                            write(a + at, at == 0 ? *folded : Known(state, m_nil));
                        break;
                    }
                    const Symbol &callee = state.symbols[read(a)];
                    const Function *body = callee.made ? callee.made : callee.calls;
                    const bool enterable = m_countsOut && body && !body->isvararg && side.callers.size() < kCalls;
                    if (std::exchange(side.enters, false) && enterable) {
                        auto lent = Lent(callee);
                        auto given = b == 0 ? open(a) : range(a, b);
                        if (b == 0 && openList) {
                            const int list = given.back();
                            given.pop_back();
                            for (int at = 0; given.size() <= body->numparams; ++at)
                                given.push_back(Item(state, list, at));
                        }
                        // the results are written before they are read
                        for (int at = 0; at < count; ++at)
                            if (Place &into = side.registers[static_cast<size_t>(a + at)]; !into.shared)
                                into.at = -1;
                        side.callers.push_back({&function, next, a, count, c == 0, std::move(side.registers), std::move(side.upvalues)});
                        side.function = body;
                        side.registers.assign(static_cast<size_t>(body->maxstacksize) + 4, {});
                        side.upvalues = std::move(lent);
                        for (size_t at = 0; at < body->numparams; ++at)
                            side.registers[at].at = at + 1 < given.size() ? given[at + 1] : Known(state, m_nil);
                        side.pc = 0;
                        side.tail = side.tailValue = side.tailCount = -1;
                        continue;
                    }
                    auto step = does(Step::Value, b == 0 && openList ? "call ..." : "call", b == 0 ? open(a) : range(a, b));
                    step.usesTail = b == 0;
                    step.gives = state.symbols[read(a)].gives;
                    // the compiler takes these to be what they are, too
                    if (const auto known = Builtins().find(state.symbols[read(a)].table); known != Builtins().end())
                        if (Luau::Compile::getBuiltinInfo(known->second).results == 1)
                            step.gives = 1;
                    step.known = enterable;
                    step.again = side.function == body || std::ranges::contains(side.callers, body, &Caller::function);
                    step.counted = count;
                    if (c == 0)
                        step.tail = a;
                    for (int at = 0; at < (count < 0 ? step.gives : count); ++at)
                        step.results.emplace_back(a + at, at);
                    return step;
                }
                case LOP_RETURN:
                    if (!side.callers.empty()) {
                        Caller caller = std::move(side.callers.back());
                        const bool list = b == 0 && openList;
                        const auto values = b == 0 ? open(a) : range(a, b - 1);
                        const int tailValue = list ? side.tailValue : -1, known = static_cast<int>(values.size()) - list;
                        if (list && caller.count > known)
                            return std::nullopt;
                        side.callers.pop_back();
                        side.function = caller.function;
                        side.registers = std::move(caller.registers);
                        side.upvalues = std::move(caller.upvalues);
                        side.pc = caller.next;
                        const int count = caller.count < 0 ? known : caller.count;
                        side.registers.resize((std::max)(side.registers.size(), static_cast<size_t>(caller.into + count)));
                        for (int at = 0; at < count; ++at)
                            write(caller.into + at, at < known ? values[static_cast<size_t>(at)] : Known(state, m_nil));
                        const bool goesOn = caller.count < 0 && list;
                        side.tail = !caller.open ? -1 : goesOn ? caller.into + known : caller.into;
                        side.tailValue = goesOn ? tailValue : -1;
                        side.tailCount = caller.open && !goesOn ? count : -1;
                        continue;
                    }
                    return does(Step::Return, b == 0 && openList ? "return ..." : "return", b == 0 ? open(a) : range(a, b - 1));
                case LOP_ADD:
                case LOP_SUB:
                case LOP_MUL:
                case LOP_DIV:
                case LOP_MOD:
                case LOP_POW:
                case LOP_IDIV:
                    if (auto step = calculates(read(b), read(c)))
                        return step;
                    break;
                case LOP_ADDK:
                case LOP_SUBK:
                case LOP_MULK:
                case LOP_DIVK:
                case LOP_MODK:
                case LOP_POWK:
                case LOP_IDIVK:
                    if (auto step = calculates(read(b), known(static_cast<uint32_t>(c))))
                        return step;
                    break;
                case LOP_SUBRK:
                case LOP_DIVRK:
                    if (auto step = calculates(known(static_cast<uint32_t>(b)), read(c)))
                        return step;
                    break;
                // puts the last two together first, as `a .. (b .. c)` does
                case LOP_CONCAT: {
                    if (side.part == 0)
                        side.carried = read(c);
                    const int left = read(c - 1 - side.part), right = side.carried;
                    const bool last = c - 1 - side.part == b;
                    // a loop that joins a text with itself doubles it on every turn
                    if (const auto first = TextOf(state, left), second = TextOf(state, right); first && second && first->size() + second->size() <= 4096) {
                        const int whole = Known(state, Text(*first + *second));
                        if (last) {
                            write(a, whole);
                            side.part = 0;
                            side.carried = -1;
                            break;
                        }
                        side.carried = whole;
                        ++side.part;
                        continue;
                    }
                    auto step = gives("..", {left, right});
                    if (!last) {
                        step.results.clear();
                        step.carries = true;
                        step.part = side.part + 1;
                        step.next = side.pc;
                    }
                    return step;
                }
                case LOP_MINUS: {
                    if (const auto value = number(read(b))) {
                        write(a, Known(state, Number(-*value)));
                        break;
                    }
                    if (!state.symbols[read(b)].number)
                        return gives("minus", {read(b)});
                    write(a, Compute(state, "minus", {read(b)}, true));
                    break;
                }
                case LOP_LENGTH:
                    if (const auto value = TextOf(state, read(b)); value && !number(read(b))) {
                        write(a, Known(state, Number(static_cast<double>(value->size()))));
                        break;
                    }
                    if (const Symbol of = state.symbols[read(b)]; of.IsTable()) {
                        write(a, Compute(state, "# " + of.table, {of.parts.begin() + static_cast<std::ptrdiff_t>(of.fields), of.parts.end()}, true));
                        break;
                    }
                    if (state.symbols[read(b)].plain) {
                        write(a, Compute(state, "# then", {read(b), state.world}, true));
                        break;
                    }
                    {
                        // `__len` has to give one as well
                        auto step = gives("#", {read(b)});
                        step.numbers = true;
                        return step;
                    }
                // the sizes a table starts with show in the order it is walked in
                case LOP_NEWTABLE:
                    write(a, Fresh(state, {.truth = 1, .table = std::format("table {} {}", b, aux), .plain = StaysPlain(function, side.pc)}));
                    break;
                case LOP_DUPTABLE:
                case LOP_CONSTRUCT: {
                    std::string key = "table of";
                    const size_t shapeAt = op == LOP_DUPTABLE                      ? static_cast<size_t>(d)
                                           : aux < function.constructShapes.size() ? function.constructShapes[aux]
                                                                                   : function.constants.size();
                    if (shapeAt >= function.constants.size())
                        return std::nullopt;
                    if (const auto &shape = function.constants[shapeAt]; std::holds_alternative<LuauTable>(shape.constantData)) {
                        const auto &table = std::get<LuauTable>(shape.constantData);
                        for (size_t at = 0; at < table.keys.size(); ++at) {
                            key += " " + (at < table.nonStringKeyConstants.size() && table.nonStringKeyConstants[at] >= 0
                                              ? text(static_cast<uint32_t>(table.nonStringKeyConstants[at]))
                                              : table.keys[at]);
                        }
                        const int made = Fresh(state, {.truth = 1, .table = std::move(key)});
                        for (size_t at = 0; at < table.valueConstantIndices.size(); ++at)
                            if (const int32_t given = table.valueConstantIndices[at]; given >= 0) {
                                const auto named = at < table.nonStringKeyConstants.size() ? table.nonStringKeyConstants[at] : -1;
                                const int field = named >= 0 ? known(static_cast<uint32_t>(named)) : Known(state, Text(table.keys[at]));
                                if (const int value = known(static_cast<uint32_t>(given)); !fills(made, field, value))
                                    return std::nullopt;
                            }
                        write(a, made);
                        break;
                    }
                    write(a, Fresh(state, {.truth = 1, .table = std::move(key)}));
                    break;
                }
                case LOP_SETLIST: {
                    std::vector<int> operands{read(a)};
                    const auto values = c == 0 ? open(b) : range(b, c - 1);
                    std::string key = std::format("list {}{}", aux, c == 0 && openList ? " ..." : "");
                    if (Symbol &into = state.symbols[operands[0]]; into.IsTable()) {
                        Lists(into, static_cast<int>(aux), values, c == 0 && openList);
                        if (c == 0)
                            side.tail = side.tailValue = side.tailCount = -1;
                        break;
                    }
                    operands.insert(operands.end(), values.begin(), values.end());
                    auto step = does(Step::Value, std::move(key), std::move(operands), false);
                    step.usesTail = c == 0;
                    return step;
                }
                case LOP_NEWCLOSURE:
                case LOP_DUPCLOSURE: {
                    // whether it is a new object or the one it gave before is up to the compiler
                    auto step = gives("function", {}, false);
                    step.kind = Step::Closure;
                    step.made = Made(function, insn);
                    if (!step.made)
                        return std::nullopt;
                    for (; static_cast<size_t>(step.next) < code.size() && LUAU_INSN_OP(code[step.next]) == LOP_CAPTURE; ++step.next)
                        step.captures.emplace_back(LUAU_INSN_A(code[step.next]), LUAU_INSN_B(code[step.next]));
                    if (!side.registers[static_cast<size_t>(a)].shared && !written.live[static_cast<size_t>(step.next)][static_cast<size_t>(a)]) {
                        if (static_cast<size_t>(step.next) < code.size() &&
                            (LUAU_INSN_OP(code[step.next]) == LOP_JUMPIF || LUAU_INSN_OP(code[step.next]) == LOP_JUMPIFNOT))
                            write(a, Fresh(state, {.truth = 1}));
                        side.pc = step.next;
                        continue;
                    }
                    std::vector<int> parts, cells;
                    constexpr int kItself = -2;
                    for (const auto &[kind, reg] : step.captures) {
                        if (!CodeOf(*step.made).uses.contains(static_cast<int>(parts.size()))) {
                            parts.push_back(Known(state, m_nil));
                            continue;
                        }
                        const bool changes = CodeOf(*step.made).writes.contains(static_cast<int>(parts.size()));
                        Place place = kind == LCT_UPVAL ? side.upvalues[static_cast<size_t>(reg)]
                                      : kind == LCT_REF ? side.registers[static_cast<size_t>(reg)]
                                                        : Place{};
                        if (kind == LCT_REF && !place.shared && !StaysAsItIs(function, side.pc, step.next, reg, *step.made, parts.size())) {
                            if (!side.takes || changes || reg == a)
                                return step;
                            const int value = read(reg);
                            place = {true, static_cast<int>(state.cells.size())};
                            state.cells.push_back({{value, value}, true});
                            side.registers[static_cast<size_t>(reg)] = place;
                        }
                        if (place.shared && (!side.takes || changes || !state.cells[place.at].fixed))
                            return step;
                        if (place.shared)
                            cells.push_back(place.at);
                        parts.push_back(
                            kind != LCT_UPVAL && reg == a ? kItself
                            : place.shared                ? state.cells[place.at].held[which]
                            : kind == LCT_UPVAL           ? place.at
                                                          : read(reg)
                        );
                    }
                    const int made =
                        Fresh(state, {.truth = 1, .gives = CodeOf(*step.made).gives, .made = step.made, .parts = std::move(parts), .cells = std::move(cells)});
                    std::ranges::replace(state.symbols[made].parts, kItself, made);
                    write(a, made);
                    side.takes = false;
                    side.pc = step.next;
                    continue;
                }
                case LOP_FORNPREP:
                case LOP_FORNLOOP: {
                    const bool enters = op == LOP_FORNPREP;
                    const int limit = read(a), by = read(a + 1), index = read(a + 2);
                    if (const auto last = number(limit), stride = number(by), first = number(index); m_countsOut && last && stride && first && side.part == 0) {
                        const double value = enters ? *first : *first + *stride;
                        const bool turns = *stride > 0 ? value <= *last : *last <= value;
                        if (!turns || !enters || (*last - value) / *stride < kTurns) {
                            if (!enters)
                                write(a + 2, Known(state, Number(value)));
                            side.pc = turns == enters ? next : target;
                            continue;
                        }
                    }
                    // of two numbers; entered with a string it makes one of that, where a comparison raises
                    const auto numeric = [&](int symbol) { return state.symbols[symbol].number; };
                    if (const auto stride = number(by); m_countsOut && stride && *stride != 0 && (side.part == 1 || (numeric(limit) && numeric(index)))) {
                        if (!enters && std::exchange(side.part, 1) == 0) {
                            const auto from = number(index);
                            write(a + 2, from ? Known(state, Number(*from + *stride)) : Compute(state, "+", {index, by}, true));
                        }
                        const int value = read(a + 2), last = read(a);
                        if (auto step = *stride > 0 ? compares("<=", value, last, enters ? next : target, enters ? target : next)
                                                    : compares("<=", last, value, enters ? next : target, enters ? target : next))
                            return step;
                        side.part = 0;
                        continue;
                    }
                    auto step = enters ? tests("for", {by, limit, index}, next, target, false) : tests("for again", {by, limit, index}, target, next, false);
                    step.numbers = true;
                    if (enters)
                        step.results = {{a, 0}, {a + 1, 1}, {a + 2, 2}};
                    else
                        step.results = {{a + 2, 0}};
                    return step;
                }
                case LOP_FORGPREP:
                case LOP_FORGPREP_INEXT:
                case LOP_FORGPREP_NEXT: {
                    auto step = does(Step::Value, "for in", range(a, 3));
                    step.results = {{a, 0}, {a + 1, 1}, {a + 2, 2}};
                    step.next = target;
                    return step;
                }
                case LOP_FORGLOOP: {
                    auto step = tests("for in again", range(a, 3), target, next);
                    step.results = {{a + 2, 0}};
                    for (int at = 0; at < static_cast<int>(aux & 0xFF); ++at)
                        step.results.emplace_back(a + 3 + at, 1 + at);
                    return step;
                }
                default:
                    return std::nullopt;
                }
                side.pc = next;
            }
            return std::nullopt;
        }

        static const char *Arithmetic(LuauOpcode op) {
            switch (op) {
            case LOP_ADD:
            case LOP_ADDK:
                return "+";
            case LOP_SUB:
            case LOP_SUBK:
            case LOP_SUBRK:
                return "-";
            case LOP_MUL:
            case LOP_MULK:
                return "*";
            case LOP_DIV:
            case LOP_DIVK:
            case LOP_DIVRK:
                return "/";
            case LOP_MOD:
            case LOP_MODK:
                return "%";
            case LOP_POW:
            case LOP_POWK:
                return "^";
            default:
                return "//";
            }
        }

        // The places of a state in a fixed order: the registers read from here on, then what the variables shared with closures hold.
        std::vector<int *> Slots(State &state, bool cells = true, int only = -1) {
            std::vector<int *> slots{&state.world};
            for (int &vararg : state.varargs)
                slots.push_back(&vararg);
            for (int which = 0; which < 2; ++which) {
                if (only == 1 - which)
                    continue;
                Side &side = state.sides[which];
                const auto hold = [&](const Function &function, int pc, std::vector<Place> &registers, std::vector<Place> &upvalues) {
                    const auto &live = CodeOf(function).live[static_cast<size_t>(pc)];
                    for (size_t reg = 0; reg < registers.size(); ++reg)
                        if (!registers[reg].shared && live[reg])
                            slots.push_back(&registers[reg].at);
                    for (auto &place : upvalues)
                        if (!place.shared)
                            slots.push_back(&place.at);
                };
                hold(*side.function, side.pc, side.registers, side.upvalues);
                for (Caller &caller : side.callers)
                    hold(*caller.function, caller.next, caller.registers, caller.upvalues);
                if (side.part > 0)
                    slots.push_back(&side.carried);
                if (side.tail >= 0 && side.tailCount < 0)
                    slots.push_back(&side.tailValue);
                for (int reg = side.tail; reg >= 0 && reg < side.tail + side.tailCount; ++reg)
                    if (Place &place = side.registers[static_cast<size_t>(reg)]; !place.shared)
                        slots.push_back(&place.at);
            }
            for (Cell &cell : cells ? std::span{state.cells} : std::span<Cell>{})
                for (int which = 0; which < 2; ++which)
                    if (only != 1 - which)
                        slots.push_back(&cell.held[which]);
            return slots;
        }

        // Drops the shared variables that no register is left in and no closure known has; false where others would find different values.
        bool SettleCells(State &state) {
            std::vector<int> renamed(state.cells.size(), -1);
            std::vector<size_t> order;
            std::vector<bool> reached(state.symbols.size(), false);
            std::vector<int> pending;
            const auto keep = [&](size_t cell) {
                if (renamed[cell] >= 0)
                    return;
                renamed[cell] = static_cast<int>(order.size());
                order.push_back(cell);
                pending.insert(pending.end(), state.cells[cell].held.begin(), state.cells[cell].held.end());
            };
            for (size_t cell = 0; cell < m_upvalueCells; ++cell)
                keep(cell);
            for (Side &side : state.sides)
                EachPlace(side, [&](const Place &place) {
                    if (place.shared)
                        keep(static_cast<size_t>(place.at));
                });
            for (const int *slot : Slots(state, false))
                pending.push_back(*slot);
            while (!pending.empty()) {
                const int at = pending.back();
                pending.pop_back();
                if (at < 0 || reached[static_cast<size_t>(at)])
                    continue;
                reached[static_cast<size_t>(at)] = true;
                const Symbol &symbol = state.symbols[at];
                pending.insert(pending.end(), symbol.parts.begin(), symbol.parts.end());
                for (const int cell : symbol.cells)
                    keep(static_cast<size_t>(cell));
                for (const Place &place : symbol.lent)
                    if (place.shared)
                        keep(static_cast<size_t>(place.at));
                    else
                        pending.push_back(place.at);
            }
            const auto rename = [&](Place &place) {
                if (place.shared)
                    place.at = renamed[place.at];
            };
            for (Side &side : state.sides)
                EachPlace(side, rename);
            for (size_t at = 0; at < reached.size(); ++at)
                if (Symbol &symbol = state.symbols[at]; reached[at]) {
                    std::ranges::for_each(symbol.lent, rename);
                } else if (!symbol.lent.empty()) {
                    symbol.calls = nullptr;
                    symbol.lent.clear();
                    symbol.alone = false;
                }
            for (size_t cell = 0; cell < state.cells.size(); ++cell)
                if (const auto &held = state.cells[cell].held;
                    renamed[cell] < 0 && state.cells[cell].given && !(Same(state, held[0], held[1]) && Unite(state, held[0], held[1]))) {
                    if (trace)
                        std::cout << "   &" << cell << " " << Told(state, held[0]) << " | " << Told(state, held[1]) << " and gone\n";
                    return false;
                }
            for (Symbol &symbol : state.symbols)
                for (int &cell : symbol.cells)
                    cell = renamed[cell];
            std::vector<Cell> kept;
            for (const size_t cell : order)
                kept.push_back(state.cells[cell]);
            state.cells = std::move(kept);
            return true;
        }

        // Numbers what is still held by where it is met; states told apart by nothing that is read later get one key.
        std::string Settle(State &state) {
            std::string key;
            const auto name = [&](const Function *function) { key.append(reinterpret_cast<const char *>(&function), sizeof function); };
            m_place.clear();
            for (Side &side : state.sides) {
                const size_t from = key.size();
                name(side.function);
                for (const int part : {side.pc, side.part, side.tail, side.tailCount})
                    Put(key, part);
                for (const Caller &caller : side.callers) {
                    name(caller.function);
                    for (const int part : {caller.next, caller.into, caller.count, static_cast<int>(caller.open)})
                        Put(key, part);
                }
                m_place.append(key, from);
                EachPlace(side, [&](const Place &place) { Put(key, place.shared ? place.at : -1); });
            }
            for (const Cell &cell : state.cells)
                Put(key, (cell.only + 1) * 8 + cell.given * 4 + cell.fixed * 2 + cell.written);
            Put(key, state.lone);
            const size_t shape = key.size();
            std::vector<int> renamed(state.symbols.size(), -1), numbers;
            std::vector<Symbol> kept;
            const auto slots = Slots(state);
            const auto number = [&](const int symbol) {
                if (symbol >= 0 && renamed[symbol] < 0) {
                    renamed[symbol] = static_cast<int>(kept.size());
                    kept.push_back(std::move(state.symbols[symbol]));
                }
                return symbol < 0 ? -1 : renamed[symbol];
            };
            for (const int *slot : slots) {
                numbers.push_back(number(*slot));
                Put(key, numbers.back());
            }
            for (size_t at = 0; at < kept.size(); ++at) {
                for (size_t part = 0; part < kept[at].parts.size(); ++part) {
                    const int renumbered = number(kept[at].parts[part]);
                    kept[at].parts[part] = renumbered;
                }
                Put(key, static_cast<int>(kept[at].lent.size()));
                for (size_t place = 0; place < kept[at].lent.size(); ++place) {
                    const Place lent = kept[at].lent[place];
                    const int renumbered = lent.shared ? lent.at : number(lent.at);
                    kept[at].lent[place].at = renumbered;
                    Put(key, 2 * renumbered + lent.shared);
                }
                const Symbol &symbol = kept[at];
                for (const int fact :
                     {symbol.constant, symbol.truth,
                      static_cast<int>(symbol.number) + 2 * static_cast<int>(symbol.object) + 4 * static_cast<int>(symbol.real) +
                          8 * static_cast<int>(symbol.plain) + 16 * static_cast<int>(symbol.alone),
                      symbol.gives, static_cast<int>(symbol.equals.size())})
                    Put(key, fact);
                for (const auto &[constant, holds] : symbol.equals)
                    Put(key, holds ? constant : -constant);
                name(symbol.calls);
                if (symbol.IsOwn() || symbol.computed) {
                    Put(key, static_cast<int>(symbol.fields));
                    name(symbol.made);
                    key += symbol.table;
                    for (const auto *held : {&symbol.parts, &symbol.cells})
                        for (const int part : *held)
                            Put(key, part);
                }
            }
            // the other registers are written before they are read
            for (Side &side : state.sides)
                EachPlace(side, [](Place &place) {
                    if (!place.shared)
                        place.at = -1;
                });
            for (size_t at = 0; at < slots.size(); ++at)
                *slots[at] = numbers[at];
            state.symbols = std::move(kept);
            m_shape = key.substr(0, shape);
            return key;
        }

        // which program has a symbol: 2 if both or neither
        std::vector<int> Owners(State &state) {
            std::vector<int> owners(state.symbols.size(), -1);
            const auto own = [&](const auto &self, int symbol, int which) -> void {
                if (symbol < 0 || owners[static_cast<size_t>(symbol)] == which || owners[static_cast<size_t>(symbol)] == 2)
                    return;
                owners[static_cast<size_t>(symbol)] = owners[static_cast<size_t>(symbol)] < 0 ? which : 2;
                for (const int part : state.symbols[static_cast<size_t>(symbol)].parts)
                    self(self, part, which);
            };
            for (int which = 0; which < 2; ++which)
                for (const int *slot : Slots(state, true, which))
                    own(own, *slot, which);
            std::ranges::replace(owners, -1, 2);
            return owners;
        }

        // What both states, met at the same places, agree on.
        State Meet(State &a, State &b) {
            State both = a;
            both.symbols.clear();
            const auto left = Slots(a), right = Slots(b), into = Slots(both);
            std::map<std::pair<int, int>, int> met;
            // Where one state has one value for both programs and the other has an object of each, the same but for whose it is, these are
            // one as well. No object is two of the other program's.
            const std::array<State *, 2> states{&a, &b};
            std::array<std::array<std::map<int, int>, 2>, 2> twins;
            const std::array<std::vector<int>, 2> owners{Owners(a), Owners(b)};
            std::array<std::vector<int>, 2> leading; // the first symbol of the same constant
            for (int which = 0; which < 2; ++which) {
                std::map<int, int> first;
                for (int at = 0; at < std::ssize(states[which]->symbols); ++at) {
                    const int constant = states[which]->symbols[at].constant;
                    leading[which].push_back(constant == 0 ? at : first.try_emplace(constant, at).first->second);
                }
            }
            const auto alike = [&](const Symbol &x, const Symbol &y) {
                if (x.computed != y.computed || x.made != y.made || x.table != y.table || x.fields != y.fields || x.parts.size() != y.parts.size() ||
                    x.cells != y.cells)
                    return false;
                for (size_t at = 0; at < x.fields; at += 2)
                    if (a.symbols[x.parts[at]].constant != b.symbols[y.parts[at]].constant)
                        return false;
                return true;
            };
            std::set<int> shared; // objects of both programs
            // Nor are a pair of objects told apart from the other program's when both states have them the same, and all that is known of them ends here.
            const auto counterpart = [&](const std::pair<int, int> &pair) -> std::optional<int> {
                const Symbol &x = a.symbols[pair.first], &y = b.symbols[pair.second];
                const int owner = owners[0][pair.first];
                if (!x.IsOwn() || !y.IsOwn() || owner > 1 || owners[1][pair.second] != owner || alike(x, y))
                    return std::nullopt;
                for (const auto &[other, one] : met) {
                    const std::array<int, 2> mine{pair.first, pair.second}, theirs{other.first, other.second};
                    if (theirs[0] < 0 || theirs[1] < 0 ||
                        !std::ranges::all_of(
                            std::array{0, 1},
                            [&](const int which) {
                                return states[which]->symbols[theirs[which]].IsOwn() && owners[which][theirs[which]] == 1 - owner &&
                                       !twins[which][owner].contains(mine[which]) && !twins[which][1 - owner].contains(theirs[which]) &&
                                       (owner == 0 ? Same(*states[which], mine[which], theirs[which]) : Same(*states[which], theirs[which], mine[which]));
                            }
                        ))
                        continue;
                    for (const int which : {0, 1}) {
                        twins[which][owner].emplace(mine[which], theirs[which]);
                        twins[which][1 - owner].emplace(theirs[which], mine[which]);
                    }
                    shared.insert(one);
                    return one;
                }
                return std::nullopt;
            };
            const auto twin = [&](const std::pair<int, int> &pair) -> std::optional<int> {
                for (int which = 0; which < 2; ++which) {
                    const auto told = [&](const std::pair<int, int> &one) { return which == 0 ? one.first : one.second; };
                    const auto common = [&](const std::pair<int, int> &one) { return which == 0 ? one.second : one.first; };
                    const int object = told(pair), owner = owners[which][object];
                    if (!states[which]->symbols[object].IsOwn() || owner > 1)
                        continue;
                    for (const auto &[other, one] : met) {
                        if (common(other) != common(pair) || told(other) == object || !states[which]->symbols[told(other)].IsOwn() ||
                            owners[which][told(other)] != 1 - owner)
                            continue;
                        auto &mine = twins[which][owner], &others = twins[which][1 - owner];
                        const auto known = mine.find(object), back = others.find(told(other));
                        if (known != mine.end() || back != others.end()
                                ? known == mine.end() || known->second != told(other)
                                : !(owner == 0 ? Same(*states[which], object, told(other)) : Same(*states[which], told(other), object)))
                            continue;
                        mine.emplace(object, told(other));
                        others.emplace(told(other), object);
                        return one;
                    }
                }
                return counterpart(pair);
            };
            const auto meet = [&](const auto &self, const int first, const int second) -> int {
                if (first < 0 || second < 0)
                    return -1;
                // one value known in two ways is one where the other state has another
                const auto pair =
                    a.symbols[first].constant == b.symbols[second].constant ? std::pair{first, second} : std::pair{leading[0][first], leading[1][second]};
                if (!met.contains(pair))
                    if (const auto one = twin(pair)) {
                        met.emplace(pair, *one);
                        return *one;
                    }
                const auto [found, fresh] = met.try_emplace(pair, static_cast<int>(both.symbols.size()));
                const int one = found->second;
                if (fresh) {
                    both.symbols.emplace_back();
                    const Symbol &x = a.symbols[first], &y = b.symbols[second];
                    Symbol symbol{
                        .constant = x.constant == y.constant ? x.constant : 0,
                        .truth = x.truth == y.truth ? x.truth : -1,
                        .number = x.number && y.number,
                        .real = x.real && y.real,
                        .gives = x.gives == y.gives ? x.gives : -1,
                        .calls = x.calls == y.calls ? x.calls : nullptr,
                        .object = x.IsObject() && y.IsObject(),
                        .plain = x.plain && y.plain
                    };
                    std::ranges::set_intersection(x.equals, y.equals, std::back_inserter(symbol.equals));
                    if (symbol.calls && !std::ranges::equal(x.lent, y.lent, [](const Place &one, const Place &other) {
                            return one.shared == other.shared && (!one.shared || one.at == other.at);
                        }))
                        symbol.calls = nullptr;
                    for (size_t place = 0; symbol.calls && place < x.lent.size(); ++place)
                        symbol.lent.push_back(x.lent[place].shared ? x.lent[place] : Place{false, self(self, x.lent[place].at, y.lent[place].at)});
                    if ((x.IsOwn() || x.computed) && alike(x, y)) {
                        symbol.computed = x.computed;
                        symbol.fields = x.fields;
                        symbol.made = x.made;
                        symbol.table = x.table;
                        symbol.runs = x.runs;
                        symbol.cells = x.cells;
                        for (size_t part = 0; part < x.parts.size(); ++part)
                            symbol.parts.push_back(self(self, x.parts[part], y.parts[part]));
                    }
                    both.symbols[static_cast<size_t>(one)] = std::move(symbol);
                }
                return one;
            };
            for (size_t at = 0; at < into.size(); ++at)
                *into[at] = meet(meet, *left[at], *right[at]);
            // One object of a state that is two of the other's is none of its own any more, nor is what an object holds that is not.
            std::array<std::map<int, std::vector<int>>, 2> becomes;
            for (const auto &[pair, one] : met)
                becomes[0][pair.first].push_back(one), becomes[1][pair.second].push_back(one);
            for (bool changed = true; changed;) {
                changed = false;
                for (const auto &[pair, one] : met) {
                    Symbol &symbol = both.symbols[static_cast<size_t>(one)];
                    if (symbol.IsOwn() && !shared.contains(one) && becomes[0][pair.first].size() == 1 && becomes[1][pair.second].size() == 1)
                        continue;
                    if (symbol.IsOwn()) {
                        symbol.made = nullptr;
                        symbol.table.clear();
                        symbol.parts.clear();
                        symbol.fields = 0;
                    }
                    for (int which = 0; which < 2; ++which) {
                        const int source = which == 0 ? pair.first : pair.second;
                        if (const Symbol &object = states[which]->symbols[source]; object.IsOwn())
                            for (const int part : object.parts)
                                if (states[which]->symbols[part].IsOwn())
                                    for (const int held : becomes[which][part])
                                        if (Symbol &inner = both.symbols[static_cast<size_t>(held)]; inner.IsOwn()) {
                                            inner.made = nullptr;
                                            inner.table.clear();
                                            inner.parts.clear();
                                            inner.fields = 0;
                                            changed = true;
                                        }
                    }
                }
            }
            // the variables of what is no longer known to hold them
            for (int which = 0; which < 2; ++which) {
                std::vector<int> dropped;
                for (const auto &[pair, one] : met) {
                    const int source = which == 0 ? pair.first : pair.second;
                    const Symbol &had = states[which]->symbols[static_cast<size_t>(source)], &has = both.symbols[static_cast<size_t>(one)];
                    if (shared.contains(one) || had.lent.size() != has.lent.size() || had.parts.size() != has.parts.size() || had.cells != has.cells)
                        dropped.push_back(source);
                }
                HandOut(*states[which], std::move(dropped));
                for (size_t at = 0; at < both.cells.size(); ++at)
                    both.cells[at].given |= states[which]->cells[at].given;
            }
            return both;
        }

        bool Fail(const State &state, std::string reason) {
            if (m_verdict.reason.empty())
                m_verdict = {
                    false, std::move(reason), {state.sides[0].function->bytecodeId, state.sides[1].function->bytecodeId}, {state.sides[0].pc, state.sides[1].pc}
                };
            return false;
        }

        // the same instructions on the same constants: they do the same if what they take along does, which is up to their makers
        bool SameCode(const Function &a, const Function &b) {
            const auto alike = [&](const LuauConstant &x, const LuauConstant &y) {
                if (x.kType != y.kType || x.constantData.index() != y.constantData.index() || x.IsClassShape())
                    return false;
                if (const auto *table = std::get_if<LuauTable>(&x.constantData)) {
                    const auto &other = std::get<LuauTable>(y.constantData);
                    return table->keys == other.keys && table->valueConstantIndices == other.valueConstantIndices &&
                           table->nonStringKeyConstants == other.nonStringKeyConstants;
                }
                const int known = ConstantOf(x);
                return known == ConstantOf(y) && (known != 0 || x.kType == LUA_TFUNCTION);
            };
            if (a.numparams != b.numparams || a.isvararg != b.isvararg || a.nups != b.nups || a.instructions.size() != b.instructions.size())
                return false;
            for (size_t at = 0; at < a.instructions.size();) {
                const auto &mine = a.instructions[at], &other = b.instructions[at];
                if (mine.instruction != other.instruction)
                    return false;
                const size_t end = (std::min)(at + static_cast<size_t>((std::max)(mine.GetOpCodeSize(), 1)), a.instructions.size());
                while (++at < end) {
                    const uint32_t x = a.instructions[at].instruction, y = b.instructions[at].instruction;
                    // of an import's path only the parts it has are read
                    const uint32_t unread = mine.GetOpCode() == LOP_GETIMPORT && x >> 30 != 0 ? 30 - 10 * (x >> 30) : 0;
                    if (x >> unread != y >> unread)
                        return false;
                }
            }
            return std::ranges::equal(a.constants, b.constants, alike);
        }

        // The functions made in two functions that are likely each other's counterparts: most stay in the order they are made in.
        std::vector<std::array<const Function *, 2>> Matched(const Function &a, const Function &b) {
            const auto &left = a.subfunctions, &right = b.subfunctions;
            // its own and those of all it makes: functions that only pass another one on look the same by themselves
            const auto texts = [](const Function &function) {
                std::set<std::string> found;
                std::set<const Function *> met{&function};
                for (std::vector<const Function *> left{&function}; !left.empty();) {
                    const auto &one = *left.back();
                    left.pop_back();
                    for (const auto &constant : one.constants)
                        if (const auto *text = std::get_if<LuauString>(&constant.constantData))
                            found.emplace(*text);
                    for (const auto *inner : one.subfunctions)
                        if (met.insert(inner).second)
                            left.push_back(inner);
                }
                return found;
            };
            std::array<std::vector<std::set<std::string>>, 2> said;
            for (const auto *function : left)
                said[0].push_back(texts(*function));
            for (const auto *function : right)
                said[1].push_back(texts(*function));
            const auto alike = [&](size_t x, size_t y) {
                const auto &mine = *left[x], &other = *right[y];
                if (mine.numparams != other.numparams || mine.isvararg != other.isvararg)
                    return 0.0;
                const auto common = std::ranges::count_if(said[0][x], [&](const auto &text) { return said[1][y].contains(text); });
                const auto all = said[0][x].size() + said[1][y].size() - static_cast<size_t>(common);
                const auto sizes = std::minmax({mine.instructions.size(), other.instructions.size()});
                return (SameCode(mine, other) ? 2.5 : 1) + 3 * (all == 0 ? 1.0 : static_cast<double>(common) / static_cast<double>(all)) +
                       (mine.subfunctions.size() == other.subfunctions.size()) +
                       static_cast<double>(sizes.first) / static_cast<double>((std::max)(sizes.second, size_t{1}));
            };
            const size_t wide = right.size() + 1;
            std::vector<double> best((left.size() + 1) * wide), scores(best.size());
            for (size_t x = left.size(); x-- > 0;)
                for (size_t y = right.size(); y-- > 0;) {
                    const size_t at = x * wide + y;
                    scores[at] = alike(x, y);
                    best[at] = (std::max)({best[at + wide], best[at + 1], scores[at] > 0 ? scores[at] + best[at + wide + 1] : 0.0});
                }
            std::vector<std::array<const Function *, 2>> found;
            std::vector<size_t> alone, others;
            for (size_t x = 0, y = 0; x < left.size() || y < right.size();) {
                const size_t at = x * wide + y;
                if (x < left.size() && y < right.size() && scores[at] > 0 && best[at] == scores[at] + best[at + wide + 1])
                    found.push_back({left[x++], right[y++]});
                else if (y == right.size() || (x < left.size() && best[at] == best[at + wide]))
                    alone.push_back(x++);
                else
                    others.push_back(y++);
            }
            for (const size_t x : alone) {
                const auto like = std::ranges::max_element(others, {}, [&](const size_t y) { return scores[x * wide + y]; });
                if (like == others.end() || scores[x * wide + *like] <= 0)
                    continue;
                found.push_back({left[x], right[*like]});
                others.erase(like);
            }
            return found;
        }

        // what `maker` hands a function where it makes it, by kind and register
        std::vector<std::pair<int, int>> Handed(const Function &maker, const Function &made) {
            const auto &words = CodeOf(maker).words;
            std::vector<std::pair<int, int>> captures;
            for (const int32_t start : ssa_oracle::OperationStarts(words)) {
                const uint32_t word = words[static_cast<size_t>(start)];
                if (LUAU_INSN_OP(word) == LOP_CAPTURE && !captures.empty() && captures.front().first < 0)
                    captures.emplace_back(static_cast<int>(LUAU_INSN_A(word)), static_cast<int>(LUAU_INSN_B(word)));
                else if (!captures.empty())
                    break;
                else if (Made(maker, word) == &made)
                    captures.emplace_back(-1, 0);
            }
            if (!captures.empty())
                captures.erase(captures.begin());
            return captures;
        }
        // What a pair takes along where nothing is known of it: both use their variables in one order.
        Given Unknown(const std::vector<Pair> &pairs, const std::vector<size_t> &makers, size_t pair) {
            Given given;
            if (pair == 0)
                return given;
            const auto shared = [&](const auto &self, size_t at, size_t which, size_t upvalue) -> bool {
                if (at == 0)
                    return false;
                const auto captures = Handed(*pairs[makers[at]].functions[which], *pairs[at].functions[which]);
                if (upvalue >= captures.size())
                    return false;
                const auto &[kind, reg] = captures[upvalue];
                return kind == LCT_REF || (kind == LCT_UPVAL && self(self, makers[at], which, static_cast<size_t>(reg)));
            };
            const std::array orders{CodeOf(*pairs[pair].functions[0]).order, CodeOf(*pairs[pair].functions[1]).order};
            for (size_t which = 0; which < 2; ++which) {
                for (size_t at = 0; at < pairs[pair].functions[which]->nups; ++at)
                    given.values[which].push_back({.id = static_cast<int>(1000 * (which + 1) + at)});
                for (size_t at = 0; at < (std::min)(orders[0].size(), orders[1].size()); ++at) {
                    const std::array upvalues{static_cast<size_t>(orders[0][at]), static_cast<size_t>(orders[1][at])};
                    if (upvalues[which] < given.values[which].size())
                        given.values[which][upvalues[which]] = {
                            .shared = shared(shared, pair, 0, upvalues[0]) && shared(shared, pair, 1, upvalues[1]), .id = static_cast<int>(at) + 1
                        };
                }
            }
            return given;
        }
        // Walks a pair told about by itself, in every way there is; what comes of it is kept, and the pair taken for the same.
        void Tell(const std::array<const Function *, 2> &pair, const Given &given) {
            Verdict before = std::exchange(m_verdict, {}), found;
            bool proven = Walk(given);
            found = std::exchange(m_verdict, {});
            const std::array ways{m_countsOut, m_entersAll, m_anyRoom};
            for (bool *way : {&m_countsOut, &m_entersAll, &m_anyRoom}) {
                if (proven || std::exchange(*way, true))
                    continue;
                std::erase_if(m_proven, [](const auto &one) { return !one.second; });
                m_comparing.clear();
                m_compared.clear();
                proven = Walk(given);
                auto other = std::exchange(m_verdict, {});
                if (proven && m_anyRoom)
                    found.reason = kRoom, proven = false;
                else if (!proven && (found.reason == kTooLarge || way == &m_entersAll) && other.reason != kTooLarge)
                    found = std::move(other);
                if (found.reason == kRoom)
                    break;
            }
            m_countsOut = ways[0], m_entersAll = ways[1], m_anyRoom = ways[2];
            m_verdict = std::move(before);
            if (auto &told = m_told[pair]; !told || told->proven)
                told = proven ? Verdict{true} : std::move(found);
        }

        // What is given without which constants it holds; one constant stays one value.
        static Given Loosened(Given given) {
            std::map<int, int> named;
            const auto loosen = [&](const auto &self, typename Given::One &one) -> void {
                if (const int constant = std::exchange(one.constant, 0); constant && !one.shared)
                    one.id = 1000 + named.try_emplace(constant, static_cast<int>(named.size())).first->second;
                for (auto &inner : one.lent)
                    self(self, inner);
            };
            for (auto &side : given.values)
                for (auto &one : side)
                    loosen(loosen, one);
            return given;
        }

        bool Functions(const Function &a, const Function &b, const Given &asked) {
            // a function that makes itself again with a number one higher each time (`go(at + 1)`) is proven for any number
            const auto inside = std::ranges::count_if(m_open, [&](const auto &open) { return std::get<0>(open) == &a && std::get<1>(open) == &b; });
            const Given given = inside >= 2 ? Loosened(asked) : asked;
            const std::tuple place{&a, &b, given};
            if (const auto met = m_proven.find(place); met != m_proven.end())
                return met->second;
            // met again inside its own proof, it does the same if the rest of that proof holds
            if (std::ranges::contains(m_open, place)) {
                m_assumed = true;
                return true;
            }
            m_open.push_back(place);
            const auto functions = std::exchange(m_functions, std::array<const Function *, 2>{&a, &b});
            const auto comparing = std::exchange(m_comparing, {});
            auto compared = std::exchange(m_compared, {});
            const auto upvalueCells = m_upvalueCells;
            const bool told = m_told.contains({&a, &b});
            if (told)
                Tell({&a, &b}, given);
            const bool proven = told || Walk(given);
            m_functions = functions;
            m_comparing = comparing;
            m_compared = std::move(compared);
            m_upvalueCells = upvalueCells;
            m_open.pop_back();
            // what was proven inside took this one for proven
            if (!proven && std::exchange(m_assumed, false))
                m_proven.clear();
            m_proven.emplace(place, proven);
            return proven;
        }

        State Entry(const Given &given) {
            State state;
            state.world = Fresh(state);
            const int parameters = m_functions[0]->numparams;
            std::vector<int> passed;
            for (int at = 0; at < parameters; ++at)
                passed.push_back(Fresh(state));
            size_t varargs = 1;
            for (const auto *function : m_functions)
                for (const uint32_t word : CodeOf(*function).words)
                    if (LUAU_INSN_OP(word) == LOP_GETVARARGS)
                        varargs = (std::max)(varargs, static_cast<size_t>(LUAU_INSN_B(word)));
            for (size_t at = 0; at < varargs; ++at)
                state.varargs.push_back(Fresh(state));
            std::map<int, int> shared, held;
            const auto value = [&](const typename Given::One &one) {
                return one.constant ? Known(state, one.constant)
                                    : Fresh(
                                          state, {.truth = one.truth,
                                                  .number = one.number,
                                                  .real = one.real,
                                                  .gives = one.gives,
                                                  .calls = one.calls,
                                                  .object = one.object,
                                                  .plain = one.plain}
                                      );
            };
            const auto put = [&](const auto &self, const typename Given::One &one) -> Place {
                if (!one.shared && one.constant)
                    return {false, value(one)};
                auto &known = one.shared ? shared : held;
                const auto [place, fresh] = known.try_emplace(one.id, one.shared ? static_cast<int>(state.cells.size()) : 0);
                const int at = one.shared ? place->second : fresh ? value(one) : place->second;
                place->second = at;
                if (fresh) {
                    const int symbol = !one.shared ? at : one.fixed ? value(one) : Fresh(state);
                    if (one.shared)
                        state.cells.push_back({{symbol, symbol}, one.fixed, !one.fixed, true});
                    std::vector<Place> lent;
                    for (const auto &taken : one.lent)
                        lent.push_back(self(self, taken));
                    state.symbols[symbol].lent = std::move(lent);
                }
                return {one.shared, at};
            };
            for (int which = 0; which < 2; ++which) {
                Side &side = state.sides[which];
                side.function = m_functions[which];
                side.registers.resize((std::max)(static_cast<size_t>(m_functions[which]->maxstacksize), static_cast<size_t>(parameters)) + 4);
                for (int at = 0; at < parameters; ++at)
                    side.registers[static_cast<size_t>(at)].at = passed[static_cast<size_t>(at)];
                for (const auto &one : given.values[which])
                    side.upvalues.push_back(put(put, one));
            }
            m_upvalueCells = state.cells.size();
            return state;
        }

        // The capture of the first program's function each of the second's is likely the counterpart of: both use them in one order.
        std::vector<size_t> Counterparts(const std::array<Step, 2> &steps) {
            const auto &mine = CodeOf(*steps[0].made).order, &others = CodeOf(*steps[1].made).order;
            std::vector<size_t> found(steps[1].captures.size(), steps[0].captures.size());
            for (size_t at = 0; at < (std::min)(mine.size(), others.size()); ++at)
                if (static_cast<size_t>(others[at]) < found.size() && static_cast<size_t>(mine[at]) < steps[0].captures.size())
                    found[static_cast<size_t>(others[at])] = static_cast<size_t>(mine[at]);
            return found;
        }

        // Marks the variables other code can get at through what it is given now, or was before.
        static void HandOut(State &state, std::vector<int> pending) {
            std::vector<bool> reached(state.symbols.size());
            const auto give = [&](Cell &cell) {
                cell.given = true;
                pending.insert(pending.end(), cell.held.begin(), cell.held.end());
            };
            for (Cell &cell : state.cells)
                if (cell.given)
                    give(cell);
            while (!pending.empty()) {
                const int at = pending.back();
                pending.pop_back();
                if (at < 0 || reached[static_cast<size_t>(at)])
                    continue;
                reached[static_cast<size_t>(at)] = true;
                const Symbol &symbol = state.symbols[at];
                pending.insert(pending.end(), symbol.parts.begin(), symbol.parts.end());
                for (const int cell : symbol.cells)
                    if (!state.cells[cell].given)
                        give(state.cells[cell]);
                for (const Place &place : symbol.lent)
                    if (!place.shared)
                        pending.push_back(place.at);
                    else if (Cell &cell = state.cells[place.at]; !cell.given)
                        give(cell);
            }
        }

        // What calling the functions both programs have does is known no more, so that a loop making ever more of them ends.
        void ForgetCalls(State &state) {
            for (int at = 0; at < std::ssize(state.symbols); ++at) {
                if (!state.symbols[at].calls || state.symbols[at].alone || state.symbols[at].lent.empty())
                    continue;
                if (!std::ranges::all_of(state.symbols[at].lent, [&](const Place &place) {
                        return !place.shared || Same(state, state.cells[place.at].held[0], state.cells[place.at].held[1]);
                    }))
                    continue;
                HandOut(state, {at});
                state.symbols[at].calls = nullptr;
                state.symbols[at].lent.clear();
            }
        }

        // Puts the variables the functions made next take by reference where both programs find them.
        bool Share(State &state, const std::array<Step, 2> &steps) {
            // what the functions do nothing with is no matter
            std::array<std::vector<std::pair<int, int>>, 2> needed;
            std::array<std::vector<size_t>, 2> from;
            for (int which = 0; which < 2; ++which)
                for (size_t at = 0; at < steps[which].captures.size(); ++at)
                    if (CodeOf(*steps[which].made).uses.contains(static_cast<int>(at)))
                        needed[which].push_back(steps[which].captures[at]), from[which].push_back(at);
            const auto &left = needed[0], &right = needed[1];
            const auto shares = [&](int which, const std::pair<int, int> &capture) {
                return capture.first == LCT_REF && !state.sides[which].registers[static_cast<size_t>(capture.second)].shared;
            };
            const auto open = [&](int a, int b, bool first, bool second) {
                Cell cell{{a < 0 ? -1 : Read(state, 0, a), b < 0 ? -1 : Read(state, 1, b)}, first != second, false, first != second};
                for (int which = 0; which < 2; ++which)
                    if (cell.held[which] < 0)
                        cell.held[which] = cell.held[1 - which];
                const Place place{true, static_cast<int>(state.cells.size())};
                if (first)
                    state.sides[0].registers[static_cast<size_t>(a)] = place;
                if (second)
                    state.sides[1].registers[static_cast<size_t>(b)] = place;
                state.cells.push_back(cell);
            };
            const auto place = [&](int which, const std::pair<int, int> &capture) {
                return capture.first == LCT_VAL
                           ? Place{}
                           : (capture.first == LCT_UPVAL ? state.sides[which].upvalues : state.sides[which].registers)[static_cast<size_t>(capture.second)];
            };
            const auto value = [&](int which, const std::pair<int, int> &capture) {
                const Place from = place(which, capture);
                return from.shared ? state.cells[from.at].held[which] : capture.first == LCT_UPVAL ? from.at : Read(state, which, capture.second);
            };
            const auto alone = [&](int which, const std::pair<int, int> &capture) {
                const Place from = place(which, capture);
                return from.shared && state.cells[from.at].only == which;
            };
            // a variable one program shared before the other did: from here on both have it
            const auto join = [&](const std::pair<int, int> &mine, const std::pair<int, int> &others) {
                const std::array captures{mine, others};
                const int which = alone(0, mine) ? 0 : 1;
                const Place kept = place(which, captures[static_cast<size_t>(which)]);
                const auto &other = captures[static_cast<size_t>(1 - which)];
                Cell &cell = state.cells[kept.at];
                if (alone(1 - which, other)) {
                    const int gone = place(1 - which, other).at;
                    cell.held[1 - which] = state.cells[gone].held[1 - which];
                    cell.written |= state.cells[gone].written;
                    const auto move = [&](Place &from) {
                        if (from.shared && from.at == gone)
                            from.at = kept.at;
                    };
                    EachPlace(state.sides[1 - which], move);
                    for (Symbol &symbol : state.symbols)
                        std::ranges::for_each(symbol.lent, move), Changes(symbol, gone);
                } else if (shares(1 - which, other)) {
                    cell.held[1 - which] = Read(state, 1 - which, other.second);
                    state.sides[1 - which].registers[static_cast<size_t>(other.second)] = kept;
                } else {
                    return false;
                }
                for (Symbol &symbol : state.symbols)
                    Changes(symbol, kept.at);
                cell.only = -1;
                cell.fixed = false;
                return true;
            };
            if (left.size() == right.size()) {
                // the programs may name them in another order
                std::vector<size_t> order(left.size(), left.size());
                std::vector<uint8_t> taken(left.size());
                const auto pairs = [&](size_t one, size_t other) {
                    if (one == left.size() || order[one] != left.size())
                        return false;
                    const Place first = place(0, left[one]), second = place(1, right[other]);
                    const bool lone = alone(0, left[one]) || alone(1, right[other]);
                    if (taken[other] || (first.shared && second.shared && first.at != second.at && !(alone(0, left[one]) && alone(1, right[other]))) ||
                        (left[one].first != LCT_VAL && right[other].first != LCT_VAL && first.shared != second.shared && !lone) ||
                        !Same(state, value(0, left[one]), value(1, right[other])))
                        return false;
                    order[one] = other;
                    return static_cast<bool>(taken[other] = 1);
                };
                const auto counterparts = Counterparts(steps);
                for (size_t at = 0; at < right.size(); ++at)
                    pairs(static_cast<size_t>(std::ranges::find(from[0], counterparts[from[1][at]]) - from[0].begin()), at);
                for (size_t at = 0; at < left.size(); ++at)
                    pairs(at, at);
                for (size_t at = 0; at < left.size(); ++at)
                    for (size_t other = 0; order[at] == left.size() && other < right.size(); ++other)
                        pairs(at, other);
                for (size_t &other : order)
                    if (other == left.size()) {
                        other = static_cast<size_t>(std::ranges::find(taken, uint8_t{0}) - taken.begin());
                        taken[other] = 1;
                    }
                for (size_t at = 0; at < left.size(); ++at) {
                    const auto &mine = left[at], &others = right[order[at]];
                    const bool first = shares(0, mine), second = shares(1, others);
                    if (mine.first != LCT_VAL && others.first != LCT_VAL && (alone(0, mine) || alone(1, others))) {
                        if (!join(mine, others))
                            return false;
                        continue;
                    }
                    if (first != second && (first ? others : mine).first != LCT_VAL)
                        return false;
                    if (first || second)
                        open(mine.second, others.second, first, second);
                }
                return true;
            }
            // One takes what the other does not need or has as a constant: the rest is told by its value, and what is left over may not change.
            for (int which = 0; which < 2; ++which)
                for (const auto &capture : needed[which]) {
                    if (!shares(which, capture) && (which == 1 || !alone(which, capture)))
                        continue;
                    const Place from = place(which, capture);
                    const int value = from.shared ? state.cells[from.at].held[which] : Read(state, which, capture.second);
                    const auto lone = std::ranges::find_if(needed[1 - which], [&](const std::pair<int, int> &other) {
                        if (other.first == LCT_VAL || !(alone(1 - which, other) || (from.shared && shares(1 - which, other))))
                            return false;
                        const Place there = place(1 - which, other);
                        const int held = there.shared ? state.cells[there.at].held[1 - which] : Read(state, 1 - which, other.second);
                        return which == 0 ? Same(state, value, held) : Same(state, held, value);
                    });
                    if (lone != needed[1 - which].end() && (which == 0 ? join(capture, *lone) : join(*lone, capture)))
                        continue;
                    if (from.shared)
                        continue;
                    int paired = -1;
                    bool both = false;
                    for (const auto &other : needed[1 - which]) {
                        const bool shared = shares(1 - which, other);
                        if (both || (!shared && (other.first != LCT_VAL || paired >= 0)))
                            continue;
                        if (const int held = Read(state, 1 - which, other.second); which == 0 ? Same(state, value, held) : Same(state, held, value)) {
                            paired = other.second;
                            both = shared;
                        }
                    }
                    which == 0 ? open(capture.second, paired, true, both) : open(paired, capture.second, both, true);
                }
            return true;
        }

        // how much one of the functions a program makes after this step has of the names in `other`
        double LikenessAhead(const Side &side, const Step &step, const Function &other) {
            const auto names = [&](const Function &function) -> const std::set<std::string> & {
                const auto [found, fresh] = m_names_of.try_emplace(&function);
                for (size_t at = 0; fresh && at < function.constants.size(); ++at)
                    if (const auto *name = std::get_if<LuauString>(&function.constants[at].constantData))
                        found->second.insert(*name);
                return found->second;
            };
            const auto &words = CodeOf(*side.function).words;
            const auto &wanted = names(other);
            double best = 0;
            for (const int32_t start : ssa_oracle::OperationStarts(words))
                if (const Function *made = start >= step.next ? Made(*side.function, words[static_cast<size_t>(start)]) : nullptr;
                    made && made->numparams == other.numparams) {
                    const auto &has = names(*made);
                    const auto common = std::ranges::count_if(wanted, [&](const std::string &name) { return has.contains(name); });
                    best = (std::max)(best,
                                      (1.0 + static_cast<double>(common)) / static_cast<double>(1 + wanted.size() + has.size() - static_cast<size_t>(common)));
                }
            return best;
        }
        // whether all that is ever done with the table made at `pc` is reading it and storing into it, so that it gets no metatable
        bool StaysPlain(const Function &function, int pc) {
            const auto [known, fresh] = m_plain.try_emplace({&function, pc}, false);
            if (!fresh)
                return known->second;
            std::set<std::tuple<const Function *, int, int>> met;
            const bool plain = OnlyIndexed(function, pc + Luau::getOpLength(LOP_NEWTABLE), LUAU_INSN_A(CodeOf(function).words[static_cast<size_t>(pc)]), met);
            return m_plain[{&function, pc}] = plain;
        }
        bool OnlyIndexed(const Function &function, int32_t from, int reg, std::set<std::tuple<const Function *, int, int>> &met) {
            if (!met.emplace(&function, from, reg).second)
                return true;
            if (met.size() > 64)
                return false;
            const auto words = CodeOf(function).words;
            const auto starts = ssa_oracle::OperationStarts(words);
            std::vector<uint8_t> seen(words.size());
            for (std::vector<int32_t> pending{from}; !pending.empty();) {
                const int32_t at = pending.back();
                pending.pop_back();
                if (at < 0 || static_cast<size_t>(at) >= words.size() || std::exchange(seen[static_cast<size_t>(at)], uint8_t{1}))
                    continue;
                const uint32_t word = words[static_cast<size_t>(at)];
                const auto operation = ssa_oracle::Describe(words, starts, static_cast<size_t>(std::ranges::lower_bound(starts, at) - starts.begin()));
                if (operation.tailUnknown)
                    return false;
                if (std::ranges::contains(operation.reads, reg)) {
                    const int a = LUAU_INSN_A(word), b = LUAU_INSN_B(word), c = LUAU_INSN_C(word);
                    switch (LUAU_INSN_OP(word)) {
                    case LOP_GETTABLEKS:
                    case LOP_GETTABLEN:
                    case LOP_LENGTH:
                    case LOP_JUMPIF:
                    case LOP_JUMPIFNOT:
                        break;
                    case LOP_GETTABLE:
                        if (c == reg)
                            return false;
                        break;
                    case LOP_SETTABLE:
                    case LOP_SETTABLEKS:
                    case LOP_SETTABLEN:
                        if (a == reg || b != reg || (LUAU_INSN_OP(word) == LOP_SETTABLE && c == reg))
                            return false;
                        break;
                    case LOP_SETLIST:
                        if (a != reg || std::ranges::count(operation.reads, reg) != 1)
                            return false;
                        break;
                    case LOP_MOVE:
                        if (!OnlyIndexed(function, at + 1, a, met))
                            return false;
                        break;
                    case LOP_CAPTURE: {
                        int32_t maker = at;
                        while (maker > 0 && LUAU_INSN_OP(words[static_cast<size_t>(maker)]) == LOP_CAPTURE)
                            --maker;
                        const Function *made = Made(function, words[static_cast<size_t>(maker)]);
                        if (!made || !OnlyIndexedThere(*made, at - maker - 1, met))
                            return false;
                        break;
                    }
                    default:
                        return false;
                    }
                }
                if (std::ranges::contains(operation.writes, reg))
                    continue;
                for (const int32_t to : ssa_oracle::Successors(words, at))
                    pending.push_back(to);
            }
            return true;
        }
        // the same of a function that has it for an upvalue
        bool OnlyIndexedThere(const Function &function, int upvalue, std::set<std::tuple<const Function *, int, int>> &met) {
            if (!met.emplace(&function, -1, upvalue).second)
                return true;
            const auto words = CodeOf(function).words;
            const auto starts = ssa_oracle::OperationStarts(words);
            return std::ranges::all_of(starts, [&](const int32_t start) {
                const uint32_t word = words[static_cast<size_t>(start)];
                if (static_cast<int>(LUAU_INSN_B(word)) != upvalue)
                    return true;
                if (LUAU_INSN_OP(word) == LOP_CAPTURE && LUAU_INSN_A(word) == LCT_UPVAL) {
                    int32_t maker = start;
                    while (maker > 0 && LUAU_INSN_OP(words[static_cast<size_t>(maker)]) == LOP_CAPTURE)
                        --maker;
                    const Function *made = Made(function, words[static_cast<size_t>(maker)]);
                    return made && OnlyIndexedThere(*made, start - maker - 1, met);
                }
                return LUAU_INSN_OP(word) != LOP_GETUPVAL || OnlyIndexed(function, start + 1, LUAU_INSN_A(word), met);
            });
        }

        // whether all that is done with the function a step makes is calling it, there or in functions that take it along
        bool OnlyCalled(const Side &side, const Step &step) {
            std::set<std::pair<const Function *, int>> met;
            return OnlyCalled(*side.function, step.next, step.results.front().first, met);
        }
        bool OnlyCalled(const Function &function, int32_t from, int reg, std::set<std::pair<const Function *, int>> &met) {
            const auto &words = CodeOf(function).words;
            const auto starts = ssa_oracle::OperationStarts(words);
            const auto described = [&](int32_t at) {
                return ssa_oracle::Describe(words, starts, static_cast<size_t>(std::ranges::lower_bound(starts, at) - starts.begin()));
            };
            const auto calls = [](uint32_t word, int callee) {
                return (LUAU_INSN_OP(word) == LOP_CALL || LUAU_INSN_OP(word) == LOP_CALLFB) && static_cast<int>(LUAU_INSN_A(word)) == callee;
            };
            std::vector<uint8_t> seen(words.size());
            for (std::vector<int32_t> pending{from}; !pending.empty();) {
                const int32_t at = pending.back();
                pending.pop_back();
                if (at < 0 || static_cast<size_t>(at) >= words.size() || std::exchange(seen[static_cast<size_t>(at)], uint8_t{1}))
                    continue;
                const uint32_t word = words[static_cast<size_t>(at)];
                const auto operation = described(at);
                if (LUAU_INSN_OP(word) == LOP_CAPTURE && std::ranges::contains(operation.reads, reg)) {
                    if (!OnlyCalledWhereTaken(function, at, met))
                        return false;
                } else if (std::ranges::contains(operation.reads, reg) && !calls(word, reg)) {
                    if (LUAU_INSN_OP(word) != LOP_MOVE)
                        return false;
                    const int callee = LUAU_INSN_A(word);
                    auto next = std::ranges::upper_bound(starts, at);
                    while (next != starts.end() && !std::ranges::contains(described(*next).reads, callee))
                        ++next;
                    if (next == starts.end() || !calls(words[static_cast<size_t>(*next)], callee))
                        return false;
                }
                if (std::ranges::contains(operation.writes, reg))
                    continue;
                for (const int32_t to : ssa_oracle::Successors(words, at))
                    pending.push_back(to);
            }
            return true;
        }
        // the same of what the capture at `at` takes along
        bool OnlyCalledWhereTaken(const Function &function, int32_t at, std::set<std::pair<const Function *, int>> &met) {
            const auto &words = CodeOf(function).words;
            int32_t maker = at;
            while (maker > 0 && LUAU_INSN_OP(words[static_cast<size_t>(maker)]) == LOP_CAPTURE)
                --maker;
            const Function *made = Made(function, words[static_cast<size_t>(maker)]);
            const int upvalue = at - maker - 1;
            if (!made)
                return false;
            if (!met.emplace(made, upvalue).second)
                return true;
            const auto &inner = CodeOf(*made).words;
            return std::ranges::all_of(ssa_oracle::OperationStarts(inner), [&](const int32_t start) {
                const uint32_t word = inner[static_cast<size_t>(start)];
                if (static_cast<int>(LUAU_INSN_B(word)) != upvalue)
                    return true;
                if (LUAU_INSN_OP(word) == LOP_CAPTURE && LUAU_INSN_A(word) == LCT_UPVAL)
                    return OnlyCalledWhereTaken(*made, start, met);
                return LUAU_INSN_OP(word) != LOP_SETUPVAL && (LUAU_INSN_OP(word) != LOP_GETUPVAL || OnlyCalled(*made, start + 1, LUAU_INSN_A(word), met));
            });
        }
        // Gives one side a function the other does not make. It can be gone into, but not handed out: nothing there is the same.
        void MakeAlone(State &state, int which, const Step &step) {
            const auto &code = CodeOf(*step.made);
            const int made = Fresh(state, {.truth = 1, .gives = code.gives, .calls = step.made, .object = true, .alone = true});
            Write(state, which, step.results.front().first, made);
            std::vector<Place> lent;
            for (const auto &[kind, from] : step.captures) {
                Side &side = state.sides[which];
                if (!code.uses.contains(static_cast<int>(lent.size()))) {
                    lent.push_back({false, Known(state, m_nil)});
                    continue;
                }
                Place place = kind == LCT_UPVAL ? side.upvalues[static_cast<size_t>(from)] : Place{false, Read(state, which, from)};
                if (kind == LCT_REF) {
                    if (Place &held = side.registers[static_cast<size_t>(from)];
                        !held.shared && !StaysAsItIs(*side.function, side.pc, step.next, from, *step.made, lent.size())) {
                        held = {true, static_cast<int>(state.cells.size())};
                        state.cells.push_back({{place.at, place.at}, true, false, false, which});
                    }
                    if (side.registers[static_cast<size_t>(from)].shared)
                        place = side.registers[static_cast<size_t>(from)];
                }
                if (place.shared && code.writes.contains(static_cast<int>(lent.size())))
                    state.cells[static_cast<size_t>(place.at)].written = true;
                lent.push_back(place);
            }
            state.symbols[made].lent = std::move(lent);
        }

        // Gives both sides the function they make next, once the functions themselves are proven to do the same.
        bool Closures(State &state, const std::array<Step, 2> &steps) {
            const int gives = CodeOf(*steps[0].made).gives;
            const int made = Fresh(state, {.truth = 1, .gives = gives == CodeOf(*steps[1].made).gives ? gives : -1, .object = true});
            for (int which = 0; which < 2; ++which)
                Write(state, which, steps[which].results.front().first, made);
            if (!Share(state, steps))
                return Fail(state, "closures share different variables");
            const auto found = [&](int which, const std::pair<int, int> &capture) {
                const Side &side = state.sides[which];
                const auto at = static_cast<size_t>(capture.second);
                return capture.first == LCT_UPVAL ? side.upvalues[at]
                       : capture.first == LCT_REF ? side.registers[at]
                                                  : Place{false, Read(state, which, capture.second)};
            };
            for (int which = 0; which < 2; ++which)
                for (const int written : CodeOf(*steps[which].made).writes)
                    if (static_cast<size_t>(written) < steps[which].captures.size())
                        if (const Place place = found(which, steps[which].captures[static_cast<size_t>(written)]); place.shared)
                            state.cells[place.at].written = true;
            for (int which = 0; which < 2; ++which)
                for (const auto &capture : steps[which].captures)
                    if (const Place place = found(which, capture); place.shared && state.cells[place.at].fixed)
                        state.cells[place.at].given = true, state.cells[place.at].only = -1;
            Given given;
            std::map<std::pair<bool, int>, int> ids;
            std::vector<std::pair<int, int>> handed;
            const auto counterparts = Counterparts(steps);
            using One = typename Given::One;
            const auto tell = [&](const auto &self, int which, Place source, const std::optional<Place> &counterpart, int depth) -> One {
                One one{.shared = source.shared};
                one.fixed = source.shared && state.cells[source.at].fixed;
                if (!source.shared || one.fixed) {
                    const Symbol &symbol = state.symbols[source.shared ? state.cells[source.at].held[which] : source.at];
                    one.constant = symbol.constant;
                    one.truth = symbol.truth;
                    one.gives = symbol.gives;
                    one.number = symbol.number;
                    one.real = symbol.real;
                    one.object = symbol.IsObject();
                    one.plain = symbol.plain;
                    one.calls = Called(symbol);
                }
                bool first = false;
                if (one.shared || one.constant == 0) {
                    const auto [id, fresh] = ids.try_emplace({source.shared, source.at}, static_cast<int>(ids.size()));
                    if (fresh && which == 1 && !source.shared) {
                        const auto pairs = [&](const std::pair<const std::pair<bool, int>, int> &known) {
                            const auto &[other, number] = known;
                            if (other.first || other.second == source.at || !Same(state, other.second, source.at) ||
                                ((state.symbols[source.at].IsOwn() || state.symbols[source.at].alone) &&
                                 std::ranges::contains(handed, other.second, &std::pair<int, int>::first)))
                                return false;
                            id->second = number;
                            handed.emplace_back(other.second, source.at);
                            return true;
                        };
                        const auto likely = counterpart ? ids.find({false, counterpart->at}) : ids.end();
                        if (likely == ids.end() || !pairs(*likely))
                            for (const auto &known : ids)
                                if (pairs(known))
                                    break;
                    }
                    first = fresh && id->second == static_cast<int>(ids.size()) - 1;
                    one.id = id->second;
                }
                // a function goes with what it takes along itself, so that it can be gone into there
                if ((!one.shared || one.fixed) && one.constant == 0 && first && depth < 3 && ids.size() < 24) {
                    const Symbol &symbol = state.symbols[source.shared ? state.cells[source.at].held[which] : source.at];
                    if (const Function *body = symbol.made ? symbol.made : symbol.calls; body && !one.calls) {
                        one.calls = body;
                        for (const Place &place : Lent(symbol))
                            one.lent.push_back(self(self, which, place, std::nullopt, depth + 1));
                    }
                }
                return one;
            };
            for (int which = 0; which < 2; ++which)
                for (size_t at = 0; at < steps[which].captures.size(); ++at) {
                    Place source = found(which, steps[which].captures[at]);
                    for (size_t other = 0; !source.shared && other < steps[1 - which].captures.size(); ++other)
                        if (const Place place = found(1 - which, steps[1 - which].captures[other]);
                            place.shared && state.cells[place.at].fixed && Same(state, source.at, state.cells[place.at].held[which]))
                            source = place;
                    std::optional<Place> counterpart;
                    if (which == 1 && counterparts[at] < steps[0].captures.size())
                        counterpart = found(0, steps[0].captures[counterparts[at]]);
                    given.values[which].push_back(tell(tell, which, source, counterpart, 0));
                }
            if (trace) {
                const auto print = [](const auto &self, const One &one) -> void {
                    std::cout << " " << (one.shared ? "&" : "#") << one.id << (one.calls ? "()" : "") << (one.constant ? "=" : "");
                    if (one.lent.empty())
                        return;
                    std::cout << "[";
                    for (const One &inner : one.lent)
                        self(self, inner);
                    std::cout << " ]";
                };
                for (const auto &side : given.values) {
                    std::cout << "   given";
                    for (const One &one : side)
                        print(print, one);
                }
                std::cout << "\n";
            }
            if (!Functions(*steps[0].made, *steps[1].made, given))
                return Fail(state, "different functions");
            // either program's body does, since both do the same
            std::vector<Place> lent;
            for (const auto &capture : steps[0].captures)
                lent.push_back(found(0, capture));
            state.symbols[made].lent = std::move(lent);
            state.symbols[made].calls = steps[0].made;
            std::vector<int> taken;
            for (const auto &[first, second] : handed)
                taken.insert(taken.end(), {first, second});
            HandOut(state, std::move(taken));
            for (auto &[first, second] : handed)
                m_alsoHeld.insert(m_alsoHeld.end(), {&first, &second});
            const bool united = std::ranges::all_of(handed, [&](const std::pair<int, int> &both) { return Unite(state, both.first, both.second); });
            m_alsoHeld.clear();
            return united || Fail(state, "one object against two");
        }

        bool Walk(const Given &given) {
            const auto &[a, b] = m_functions;
            State start = Entry(given);
            if (a->numparams != b->numparams || a->isvararg != b->isvararg)
                return Fail(start, "different parameters");
            struct Met {
                std::unordered_set<std::string> keys;
                std::optional<State> merged;
            };
            std::unordered_map<std::string, Met> met;
            std::unordered_map<std::string, std::unordered_set<std::string>> shapes;
            size_t told = 0;
            std::vector<State> pending;
            pending.push_back(std::move(start));
            for (int walked = 0; !pending.empty(); ++walked) {
                State state = std::move(pending.back());
                pending.pop_back();
                if (walked > kSteps)
                    return Fail(state, kTooLarge);
                std::array<Step, 2> steps;
                const auto advance = [&]() -> std::optional<bool> {
                    for (int which = 0; which < 2; ++which) {
                        auto step = Advance(state, which);
                        if (!step) {
                            const auto &words = CodeOf(*state.sides[which].function).words;
                            const auto at = static_cast<size_t>(state.sides[which].pc);
                            Fail(state, std::format("opcode {} is not followed", at < words.size() ? LUAU_INSN_OP(words[at]) : 0u));
                            return std::nullopt;
                        }
                        if (step->kind == Step::Split) {
                            if (trace)
                                std::cout << std::format(
                                    "-- program {} at {}: is #{} ({}) {}\n", which + 1, state.sides[which].pc, step->asked, state.symbols[step->asked].table,
                                    step->constant ? m_constants[static_cast<size_t>(step->constant)].key : "true"
                                );
                            State other = state;
                            if (Learn(state, step->asked, step->constant, false))
                                pending.push_back(std::move(state));
                            if (Learn(other, step->asked, step->constant, true))
                                pending.push_back(std::move(other));
                            return false;
                        }
                        steps[which] = std::move(*step);
                    }
                    return true;
                };
                auto ready = advance();
                if (!ready)
                    return false;
                if (!*ready || (steps[0].kind == Step::Hang && steps[1].kind == Step::Hang))
                    continue;
                if (const bool second = steps[1].kind == Step::Closure; steps[0].kind != steps[1].kind && (second || steps[0].kind == Step::Closure)) {
                    if (Side &maker = state.sides[second]; !std::exchange(maker.takes, true)) {
                        pending.push_back(std::move(state));
                        continue;
                    } else if (steps[!second].known) {
                        state.sides[!second].enters = true;
                        maker.takes = false;
                        pending.push_back(std::move(state));
                        continue;
                    } else if (state.lone < kLoneFunctions) {
                        // one that nobody gets to see: the other program has nothing it is the same as
                        MakeAlone(state, second, steps[second]);
                        maker.pc = steps[second].next;
                        maker.part = 0;
                        maker.takes = maker.turned = false;
                        ++state.lone;
                        pending.push_back(std::move(state));
                        continue;
                    }
                }
                PutConstantsLast(state);
                if (m_entersAll && steps[0].known && steps[1].known && !steps[0].again && !steps[1].again) {
                    for (Side &side : state.sides)
                        side.enters = true;
                    pending.push_back(std::move(state));
                    continue;
                }
                // a call of a function that is known is gone into where the other program does not make it
                if (steps[0].known || steps[1].known) {
                    const auto verdict = m_verdict;
                    if (!Agree(state, steps)) {
                        m_verdict = verdict;
                        const bool second = !steps[0].known || (steps[1].known && state.sides[1].callers.size() < state.sides[0].callers.size());
                        state.sides[second].enters = true;
                        pending.push_back(std::move(state));
                        continue;
                    }
                }
                // nobody notices a comparison of numbers the other program does not make, whichever way it goes
                const auto silent = [](const Step &step) { return step.kind == Step::Test && !step.runsCode && step.key.starts_with('<'); };
                if ((silent(steps[0]) || silent(steps[1])) && state.lone < kLoneTests && !Agree(state, steps)) {
                    const int which = !silent(steps[0]);
                    ++state.lone;
                    State other = state;
                    other.sides[which].pc = steps[which].otherwise;
                    state.sides[which].pc = steps[which].next;
                    for (State *way : {&state, &other})
                        way->sides[which].part = 0, way->sides[which].turned = false;
                    pending.push_back(std::move(other));
                    pending.push_back(std::move(state));
                    continue;
                }
                if (!SettleCells(state))
                    return Fail(state, "a variable closures share is left with different values");
                std::string key = Settle(state);
                auto &forms = shapes[m_place];
                forms.insert(m_shape);
                if (forms.size() > kShapes) {
                    ForgetCalls(state);
                    if (!SettleCells(state))
                        return Fail(state, "a variable closures share is left with different values");
                    key = Settle(state);
                }
                told += key.size();
                if (forms.size() > kMostShapes || told > kMostTold)
                    return Fail(state, kTooLarge);
                if (!std::exchange(state.settled, false)) {
                    Met &here = met[m_shape];
                    if (!here.keys.insert(key).second)
                        continue;
                    if (here.keys.size() > States()) {
                        State merged = here.merged ? Meet(*here.merged, state) : std::move(state);
                        const std::string agreed = Settle(merged);
                        const bool known = here.merged && agreed != key && here.keys.contains(agreed);
                        here.keys.insert(agreed);
                        here.merged = merged;
                        if (known)
                            continue;
                        merged.settled = true;
                        pending.push_back(std::move(merged));
                        continue;
                    }
                }
                // the steps name the symbols by number, which have changed
                if (ready = advance(); !ready || !*ready)
                    return Fail(state, "not where it was");
                if (trace)
                    Print(state, steps);
                if (steps[0].kind != Step::Closure) {
                    auto given = steps[0].operands;
                    given.insert(given.end(), steps[1].operands.begin(), steps[1].operands.end());
                    HandOut(state, std::move(given));
                }
                if (!Matches(state, steps))
                    return false;
                for (Side &side : state.sides)
                    side.turned = false;
                state.lone = 0;
                if (steps[0].runsCode)
                    state.world = Fresh(state);
                if (steps[0].runsCode || steps[0].kind == Step::Return)
                    for (Cell &cell : state.cells) {
                        if (!cell.given)
                            continue;
                        if (trace)
                            std::cout << "   &" << &cell - state.cells.data() << " " << Told(state, cell.held[0]) << " | " << Told(state, cell.held[1]) << "\n";
                        if (!Same(state, cell.held[0], cell.held[1]) || !Unite(state, cell.held[0], cell.held[1]))
                            return Fail(state, "a variable closures share holds different values");
                        if (cell.fixed || !cell.written)
                            continue;
                        const int value = Fresh(state);
                        cell.held = {value, value};
                    }
                if (steps[0].kind == Step::Return)
                    continue;
                if (steps[0].kind == Step::Closure) {
                    const auto verdict = m_verdict;
                    State before = state;
                    if (!Closures(state, steps)) {
                        // one may be a function the other program has written out where it is called
                        const std::array called{OnlyCalled(before.sides[0], steps[0]), OnlyCalled(before.sides[1], steps[1])};
                        if ((!called[0] && !called[1]) || before.lone >= kLoneFunctions)
                            return false;
                        m_verdict = verdict;
                        const int which = called[0] && called[1] ? LikenessAhead(before.sides[1], steps[1], *steps[0].made) >
                                                                       LikenessAhead(before.sides[0], steps[0], *steps[1].made)
                                                                 : !called[0];
                        MakeAlone(before, which, steps[which]);
                        Side &maker = before.sides[which];
                        maker.pc = steps[which].next;
                        maker.part = 0;
                        maker.takes = maker.turned = false;
                        ++before.lone;
                        pending.push_back(std::move(before));
                        continue;
                    }
                } else {
                    Give(state, steps);
                }
                if (steps[0].kind == Step::Test) {
                    // whatever a number can be compared with is one; anything else raises
                    if (const auto &sides = steps[0].operands;
                        steps[0].key.starts_with('<') && (state.symbols[sides[0]].number || state.symbols[sides[1]].number)) {
                        bool raises = false;
                        for (const auto &step : steps)
                            for (const int operand : step.operands) {
                                Symbol &symbol = state.symbols[operand];
                                raises |= !symbol.number && (symbol.constant != 0 || symbol.IsObject() || symbol.truth == 0);
                                symbol.number = true;
                                symbol.truth = 1;
                            }
                        if (raises)
                            continue;
                    }
                    State other = state;
                    if (steps[0].key.starts_with('<'))
                        for (const auto &step : steps)
                            for (const int operand : step.operands)
                                state.symbols[operand].real |= state.symbols[operand].number;
                    for (int which = 0; which < 2; ++which) {
                        other.sides[which].pc = steps[which].otherwise;
                        other.sides[which].part = 0;
                    }
                    pending.push_back(std::move(other));
                }
                for (int which = 0; which < 2; ++which) {
                    state.sides[which].pc = steps[which].next;
                    state.sides[which].part = steps[which].part;
                }
                pending.push_back(std::move(state));
            }
            return true;
        }

        std::string Told(const State &state, int symbol, int depth = 0) const {
            if (symbol < 0)
                return "-";
            const Symbol &known = state.symbols[symbol];
            std::string text = known.constant ? m_constants[static_cast<size_t>(known.constant)].key : std::format("#{}", symbol);
            if (known.truth >= 0 && !known.constant)
                text += known.truth ? "+" : "-";
            if ((known.IsOwn() || known.computed) && depth < 8) {
                text += std::format("[{}", known.made ? "function" : known.table);
                for (const int part : known.parts)
                    text += " " + Told(state, part, depth + 1);
                text += "]";
            }
            return text;
        }
        void Print(const State &state, const std::array<Step, 2> &steps) const {
            for (int which = 0; which < 2; ++which) {
                std::cout << (which ? "   | " : state.settled ? "== " : "-- ") << state.sides[which].pc << " " << steps[which].key;
                for (const int operand : steps[which].operands)
                    std::cout << " " << Told(state, operand);
                std::cout << " {";
                const auto &registers = state.sides[which].registers;
                for (size_t at = 0; at < registers.size(); ++at)
                    if (registers[at].shared || registers[at].at >= 0)
                        std::cout << " r" << at << "=" << (registers[at].shared ? "&" + std::to_string(registers[at].at) : Told(state, registers[at].at));
                std::cout << " }";
            }
            std::cout << "\n";
        }
        bool Agree(const State &state, const std::array<Step, 2> &steps) {
            return steps[0].kind == steps[1].kind && steps[0].key == steps[1].key &&
                   std::ranges::equal(steps[0].operands, steps[1].operands, [&](const int left, const int right) { return Same(state, left, right); });
        }
        bool Matches(State &state, std::array<Step, 2> &steps) {
            auto &[a, b] = steps;
            if (a.kind != b.kind || a.key != b.key || a.operands.size() != b.operands.size())
                return Fail(state, std::format("`{}` against `{}`", a.key, b.key));
            for (size_t at = 0; at < a.operands.size(); ++at)
                if (!Same(state, a.operands[at], b.operands[at]))
                    return Fail(state, std::format("`{}` of different values", a.key));
            for (Step *step : {&a, &b}) {
                m_alsoHeld.push_back(&step->copies);
                for (int &operand : step->operands)
                    m_alsoHeld.push_back(&operand);
            }
            bool united = true;
            for (size_t at = 0; united && at < a.operands.size(); ++at)
                united = Unite(state, a.operands[at], b.operands[at]);
            m_alsoHeld.clear();
            return united || Fail(state, "one object against two");
        }

        void Give(State &state, const std::array<Step, 2> &steps) const {
            std::map<int, int> results;
            // one program can have for a list what the other takes single values of
            const bool list = steps[0].gives < 0 && std::ranges::any_of(steps, [](const Step &step) { return step.tail >= 0 && step.counted < 0; });
            const auto result = [&](const auto &self, int index) -> int {
                const auto [found, fresh] = results.try_emplace(index, 0);
                if (fresh)
                    found->second =
                        steps[0].gives >= 0 && index >= steps[0].gives ? Known(state, m_nil)
                        : list && index >= 0
                            ? Item(state, self(self, -1), index)
                            : Fresh(
                                  state,
                                  {.truth = steps[0].truthy || steps[0].numbers ? 1 : -1, .number = steps[0].numbers, .real = steps[0].key.starts_with("for")}
                              );
                return found->second;
            };
            for (int which = 0; which < 2; ++which) {
                const Step &step = steps[which];
                Side &side = state.sides[which];
                if (step.usesTail)
                    side.tail = side.tailValue = side.tailCount = -1;
                for (const auto &[reg, index] : step.results)
                    Write(state, which, reg, result(result, index));
                if (step.tail >= 0) {
                    side.tail = step.tail;
                    side.tailCount = step.counted >= 0 ? step.counted : step.gives;
                    side.tailValue = side.tailCount < 0 ? result(result, -1) : -1;
                }
                side.carried = step.carries ? result(result, 0) : -1;
                if (step.copies >= 0)
                    Write(state, which, step.copiedTo, step.copies);
            }
        }

        Verdict m_verdict;
        std::string m_shape, m_place; // of the state settled last
        bool m_countsOut = false, m_entersAll = false, m_anyRoom = false;
        std::set<std::string> m_fixed; // see FixGlobals
        std::vector<int *> m_alsoHeld; // symbols in hand while objects are united
        std::vector<std::pair<int, int>> m_comparing;
        std::map<std::pair<int, int>, bool> m_compared; // the answers found below the first of m_comparing
        size_t m_leansOn = 0;                           // the first of m_comparing an answer took for granted
        std::vector<Constant> m_constants;
        std::unordered_map<std::string, int> m_constantIds;
        int m_nil = 0, m_false = 0, m_true = 0;
        std::unordered_map<const Function *, Code> m_code;
        std::unique_ptr<Luau::Allocator> m_pages;
        std::unique_ptr<Luau::AstNameTable> m_names;
        std::array<const Function *, 2> m_functions{};
        std::map<std::tuple<const Function *, int, int>, bool> m_stays;
        std::map<std::pair<const Function *, int>, bool> m_plain;
        std::unordered_map<const Function *, std::set<std::string>> m_names_of;
        std::map<std::tuple<const Function *, const Function *, Given>, bool> m_proven;
        std::map<std::array<const Function *, 2>, std::optional<Verdict>> m_told; // see Each
        // the pairs being proven, outermost first, and whether one met itself inside
        std::vector<std::tuple<const Function *, const Function *, Given>> m_open;
        bool m_assumed = false;
        size_t m_upvalueCells = 0;
    };
} // namespace fuzz
