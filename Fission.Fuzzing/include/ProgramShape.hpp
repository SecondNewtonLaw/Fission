//
// Created by Dottik on 25/12/2026.
//
// Takes a program apart into what has to be proven of it: how the instructions of a block that feed each other or follow each other
// noticeably act together, how the blocks that share a register act on each other through it, and how each block is jumped to and from.
// A program whose parts are all proven needs no proof of its own.
#pragma once

#include "Deserializer.hpp"
#include "SSAOracle.hpp"

#include <algorithm>
#include <array>
#include <bitset>
#include <cstddef>
#include <cstdint>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace fuzz {
    class ProgramParts {
      public:
        // a number for each part; `setting` tells apart how the program was compiled
        static std::vector<size_t> Of(const DeserializedBytecode &chunk, size_t setting) {
            std::vector<size_t> parts;
            std::vector<const DeserializedFunction *> left;
            if (chunk.lpMainFunction)
                left.push_back(chunk.lpMainFunction);
            while (!left.empty()) {
                const auto *function = left.back();
                left.pop_back();
                ProgramParts taken{*function, setting};
                taken.Jumps(parts);
                taken.Registers(parts);
                parts.insert(parts.end(), taken.m_contents.begin(), taken.m_contents.end());
                left.insert(left.end(), function->subfunctions.rbegin(), function->subfunctions.rend());
            }
            std::ranges::sort(parts);
            const auto [from, to] = std::ranges::unique(parts);
            parts.erase(from, to);
            return parts;
        }

      private:
        struct Hash {
            size_t value;
            void Put(size_t part) { value = (value ^ (part + 0x9E3779B97F4A7C15u)) * 1099511628211u + (value >> 29); }
        };
        // where a value comes from decides whether it is printed where it is made or where it is read
        enum Source : uint8_t { None, Constant, Copy, Result, Function, Table, Computed };
        static Source SourceOf(LuauOpcode op) {
            switch (op) {
            case LOP_LOADNIL:
            case LOP_LOADB:
            case LOP_LOADN:
            case LOP_LOADK:
            case LOP_LOADKX:
                return Constant;
            case LOP_MOVE:
            case LOP_GETUPVAL:
                return Copy;
            case LOP_CALL:
            case LOP_CALLFB:
            case LOP_GETVARARGS:
                return Result;
            case LOP_NEWCLOSURE:
            case LOP_DUPCLOSURE:
                return Function;
            case LOP_NEWTABLE:
            case LOP_DUPTABLE:
            case LOP_CONSTRUCT:
                return Table;
            default:
                return Computed;
            }
        }
        // what a block does with a register that another block shares with it
        struct Role {
            uint8_t takes = 0; // reads what it is left with: once, or more often
            bool tests = false;
            Source gives = None;
            bool shared = false;  // that is a copy of a register another block shares too
            uint8_t captured = 0; // a bit for each kind of capture
            bool closes = false;
            auto operator<=>(const Role &) const = default;
        };
        struct Operation {
            LuauOpcode op;
            std::vector<int> made{};    // by which operation of the block each operand is, -1 if from outside
            std::vector<int> between{}; // how many noticeable things happen until it is read: none, one or more
            int reads = 0;
            bool kept = false, noticed = false;
        };
        static bool IsNoticed(LuauOpcode op) {
            switch (op) {
            case LOP_CALL:
            case LOP_CALLFB:
            case LOP_SETTABLE:
            case LOP_SETTABLEKS:
            case LOP_SETTABLEN:
            case LOP_SETGLOBAL:
            case LOP_SETUPVAL:
            case LOP_SETLIST:
            case LOP_RETURN:
            case LOP_NAMECALL:
            case LOP_GETTABLE:
            case LOP_GETTABLEKS:
            case LOP_GETTABLEN:
            case LOP_CONCAT:
                return true;
            default:
                return false;
            }
        }
        struct Block {
            std::vector<int> next;
            std::map<int, Role> roles; // by register
            int exit = 0;              // the operation that ends it
        };

        ProgramParts(const DeserializedFunction &function, size_t setting) : m_setting(setting) {
            std::vector<uint32_t> words;
            for (const auto &instruction : function.instructions)
                words.push_back(instruction.instruction);
            const auto starts = ssa_oracle::OperationStarts(words);
            const auto live = ssa_oracle::LiveBefore(words, starts);
            std::map<int, int> blockAt{{0, 0}};
            for (const int32_t pc : starts) {
                const auto next = ssa_oracle::Successors(words, pc);
                const int32_t follows = pc + Luau::getOpLength(static_cast<LuauOpcode>(LUAU_INSN_OP(words[pc])));
                if (next.size() == 1 && next[0] == follows)
                    continue;
                for (const int32_t to : next)
                    blockAt.emplace(to, 0);
                blockAt.emplace(follows, 0);
            }
            for (int number = 0; auto &[pc, block] : blockAt)
                block = number++;
            for (size_t at = 0; at < starts.size();) {
                size_t end = at + 1;
                while (end < starts.size() && !blockAt.contains(starts[end]))
                    ++end;
                Block block;
                std::bitset<256> after, written;
                const int32_t last = starts[end - 1];
                for (const int32_t to : ssa_oracle::Successors(words, last))
                    if (to >= 0 && static_cast<size_t>(to) < words.size()) {
                        after |= live[static_cast<size_t>(to)];
                        block.next.push_back(blockAt.at(to));
                    }
                block.exit = static_cast<int>(LUAU_INSN_OP(words[static_cast<size_t>(last)]));
                std::vector<Operation> operations;
                std::map<int, int> makers;
                int noticed = 0;
                std::vector<int> noticedBefore;
                for (; at < end; ++at) {
                    const uint32_t word = words[static_cast<size_t>(starts[at])];
                    const auto op = static_cast<LuauOpcode>(LUAU_INSN_OP(word));
                    const auto access = ssa_oracle::Describe(words, starts, at);
                    Operation operation{.op = op, .noticed = IsNoticed(op)};
                    noticedBefore.push_back(noticed);
                    for (const int reg : access.reads) {
                        const auto maker = makers.find(reg);
                        operation.made.push_back(maker == makers.end() ? -1 : maker->second);
                        operation.between.push_back(maker == makers.end() ? 0 : (std::min)(noticed - noticedBefore[static_cast<size_t>(maker->second)], 2));
                        if (maker != makers.end())
                            ++operations[static_cast<size_t>(maker->second)].reads;
                        if (written.test(static_cast<size_t>(reg) & 0xFF))
                            continue;
                        Role &role = block.roles[reg];
                        role.takes = role.takes == 0 ? 1 : 2;
                        role.tests |= at + 1 == end && block.next.size() > 1;
                    }
                    for (const int reg : access.writes) {
                        written.set(static_cast<size_t>(reg) & 0xFF);
                        makers[reg] = static_cast<int>(operations.size());
                        const bool kept = after.test(static_cast<size_t>(reg) & 0xFF);
                        operation.kept |= kept;
                        if (!kept)
                            continue;
                        Role &role = block.roles[reg];
                        role.gives = SourceOf(op);
                        role.shared = op == LOP_MOVE && block.roles.contains(static_cast<int>(LUAU_INSN_B(word)));
                    }
                    noticed += operation.noticed;
                    operations.push_back(std::move(operation));
                    if (op == LOP_CAPTURE && LUAU_INSN_A(word) != LCT_UPVAL)
                        block.roles[static_cast<int>(LUAU_INSN_B(word))].captured |= static_cast<uint8_t>(1u << LUAU_INSN_A(word));
                    if (op == LOP_CLOSEUPVALS)
                        block.roles[static_cast<int>(LUAU_INSN_A(word))].closes = true;
                }
                Links(operations);
                m_blocks.push_back(std::move(block));
            }
        }

        // one link at a time: which operation feeds which operand of which, how often it is read and what happens until then; and which
        // noticeable operation follows which
        void Links(const std::vector<Operation> &operations) {
            const auto kind = [&](const Operation &operation) {
                return static_cast<size_t>(operation.op) * 8 + static_cast<size_t>((std::min)(operation.reads, 2)) * 2 + operation.kept;
            };
            const Operation *previous = nullptr;
            for (const Operation &operation : operations) {
                Hash alone{m_setting + 1};
                alone.Put(kind(operation));
                m_contents.push_back(alone.value);
                for (size_t operand = 0; operand < operation.made.size(); ++operand)
                    if (operation.made[operand] >= 0) {
                        Hash link{m_setting + 4};
                        for (const size_t part :
                             {kind(operations[static_cast<size_t>(operation.made[operand])]), kind(operation), operand,
                              static_cast<size_t>(operation.between[operand])})
                            link.Put(part);
                        m_contents.push_back(link.value);
                    }
                if (!operation.noticed)
                    continue;
                if (previous) {
                    Hash order{m_setting + 5};
                    order.Put(previous->op);
                    order.Put(operation.op);
                    m_contents.push_back(order.value);
                }
                previous = &operation;
            }
        }

        // each block with those it is jumped to and from
        void Jumps(std::vector<size_t> &parts) const {
            std::vector<std::vector<int>> before(m_blocks.size());
            for (size_t block = 0; block < m_blocks.size(); ++block)
                for (const int next : m_blocks[block].next)
                    before[static_cast<size_t>(next)].push_back(static_cast<int>(block));
            std::vector<size_t> seen(m_blocks.size());
            for (size_t block = 0; block < m_blocks.size(); ++block)
                seen[block] = static_cast<size_t>(m_blocks[block].exit) * 64 + before[block].size();
            for (int round = 0; round < 1; ++round) {
                std::vector<size_t> wider;
                for (size_t block = 0; block < m_blocks.size(); ++block) {
                    Hash hash{m_setting + 2};
                    hash.Put(seen[block]);
                    for (const int next : m_blocks[block].next) {
                        hash.Put(static_cast<size_t>(next) <= block);
                        hash.Put(seen[static_cast<size_t>(next)]);
                    }
                    hash.Put(1000);
                    for (const int previous : before[block]) {
                        hash.Put(static_cast<size_t>(previous) >= block);
                        hash.Put(seen[static_cast<size_t>(previous)]);
                    }
                    wider.push_back(hash.value);
                }
                seen = std::move(wider);
            }
            parts.insert(parts.end(), seen.begin(), seen.end());
        }

        static size_t Of(const Role &role) {
            return static_cast<size_t>(role.takes) | static_cast<size_t>(role.tests) << 2 | static_cast<size_t>(role.closes) << 3 |
                   static_cast<size_t>(role.captured) << 4 | static_cast<size_t>(role.gives) << 8 | static_cast<size_t>(role.shared) << 12;
        }

        // Blocks act on each other only through a register one leaves something in and another one finds it in: each block that finds a
        // value with all that may have left it, each that leaves one with all that find it, and the same for variables closures hold.
        void Registers(std::vector<size_t> &parts) const {
            // which loops a block lies in, told by the jumps back
            std::vector<std::vector<int>> loops(m_blocks.size());
            for (size_t block = 0; block < m_blocks.size(); ++block)
                for (const int next : m_blocks[block].next)
                    for (int inside = next; inside <= static_cast<int>(block); ++inside)
                        loops[static_cast<size_t>(inside)].push_back(next);
            for (auto &around : loops) {
                std::ranges::sort(around);
                const auto [from, to] = std::ranges::unique(around);
                around.erase(from, to);
            }
            std::set<int> registers;
            for (const Block &block : m_blocks)
                for (const auto &[reg, role] : block.roles)
                    registers.insert(reg);
            const auto roleOf = [&](int block, int reg) -> const Role * {
                const auto &roles = m_blocks[static_cast<size_t>(block)].roles;
                const auto found = roles.find(reg);
                return found == roles.end() ? nullptr : &found->second;
            };
            const auto nesting = [&](int from, int to) {
                const auto &outer = loops[static_cast<size_t>(from)], &inner = loops[static_cast<size_t>(to)];
                return static_cast<size_t>(std::ranges::includes(inner, outer)) * 2 + std::ranges::includes(outer, inner);
            };
            for (const int reg : registers) {
                std::map<int, std::set<size_t>> found, left, held;
                // every way on from a block, up to where `ends` says; whether it went back to get there
                const auto follow = [&](int from, const auto &visit) {
                    std::set<std::pair<int, bool>> seen;
                    std::vector<std::pair<int, bool>> pending;
                    const auto enter = [&](int block, bool back) {
                        if (seen.emplace(block, back).second)
                            pending.emplace_back(block, back);
                    };
                    if (from < 0)
                        enter(0, false);
                    else
                        for (const int next : m_blocks[static_cast<size_t>(from)].next)
                            enter(next, next <= from);
                    while (!pending.empty()) {
                        const auto [at, back] = pending.back();
                        pending.pop_back();
                        if (visit(at, back))
                            for (const int next : m_blocks[static_cast<size_t>(at)].next)
                                enter(next, back || next <= at);
                    }
                };
                for (int from = -1; from < static_cast<int>(m_blocks.size()); ++from) {
                    const Role *giver = from < 0 ? nullptr : roleOf(from, reg);
                    if (from < 0 || (giver && giver->gives != None))
                        follow(from, [&](int at, bool back) {
                            const Role *role = roleOf(at, reg);
                            if (role && role->takes > 0) {
                                const size_t way = from < 0 ? 0 : (nesting(from, at) * 2 + back) * 2 + 1;
                                found[at].insert((from < 0 ? 0 : Of(*giver)) * 16 + way);
                                left[from].insert(Of(*role) * 16 + way);
                            }
                            return !role || role->gives == None;
                        });
                    if (giver && giver->captured != 0 && !giver->closes)
                        follow(from, [&](int at, bool back) {
                            const Role *role = roleOf(at, reg);
                            if (role)
                                held[at].insert((static_cast<size_t>(giver->captured) * 4 + nesting(from, at)) * 2 + back);
                            return !role || !role->closes;
                        });
                }
                for (const auto &[kind, sets] : {std::pair{size_t{3}, &found}, {size_t{6}, &left}, {size_t{7}, &held}})
                    for (const auto &[block, others] : *sets) {
                        Hash hash{m_setting + kind};
                        hash.Put(block < 0 ? 0 : Of(*roleOf(block, reg)) + 1);
                        for (const size_t other : others)
                            hash.Put(other);
                        parts.push_back(hash.value);
                    }
            }
        }

        size_t m_setting;
        std::vector<Block> m_blocks;
        std::vector<size_t> m_contents;
    };
} // namespace fuzz
