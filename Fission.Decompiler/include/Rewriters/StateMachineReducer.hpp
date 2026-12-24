//
// Created by Dottik on 22/12/2026.
//

// `while s ~= done do if s == 1 then .. elseif s == 2 then .. end end`, where only these tests read `s`: a state that does nothing but
// name the next one is passed over, the first one moves into the declaration of `s` where it only chooses, and unnamed states go.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/LiteralValues.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/ScopedRewriter.hpp"

#include <algorithm>
#include <cstddef>
#include <memory>
#include <optional>
#include <ranges>
#include <set>
#include <utility>
#include <vector>

class StateMachineReducer : public Fission::ScopedRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 1; i < stmts.size(); ++i) {
            auto *const loop = NodeAs<WhileStatementNode>(stmts[i]);
            auto *const start = NodeAs<VariableDeclarationNode>(stmts[i - 1]);
            if (!loop || !loop->body || !start || !start->value)
                continue;
            if (auto machine = Read(*loop, *start))
                Reduce(*loop, *start, *machine);
        }
    }

  private:
    using Slot = std::shared_ptr<Expression> *;
    struct State {
        double key;
        std::shared_ptr<IfStatementNode> test;
        std::vector<Slot> next;
    };
    struct Machine {
        double done = 0;
        std::vector<State> states;
        // what runs in a state no test names
        std::shared_ptr<BlockStatementNode> other;
        std::vector<Slot> otherNext;
    };

    static std::optional<double> Number(const std::shared_ptr<Expression> &expression) {
        const auto number = AsLiteral<NumberLiteralNode>(expression);
        return number && number->value == number->value ? std::optional{number->value} : std::nullopt;
    }

    std::optional<double> TestOf(const std::shared_ptr<Expression> &condition, const char *op, uint32_t state) const {
        const auto test = NodeCast<BinaryExpressionNode>(condition);
        return test && test->op == op && Scopes().Of(test->left) == state ? Number(test->right) : std::nullopt;
    }

    // The literals `slot` chooses between; false when it may be anything else.
    static bool Choices(std::shared_ptr<Expression> &slot, std::vector<Slot> &choices) {
        if (Number(slot)) {
            choices.push_back(&slot);
            return true;
        }
        if (const auto branch = NodeCast<IfExpressionNode>(slot))
            return Choices(branch->thenExpr, choices) && Choices(branch->elseExpr, choices);
        const auto either = Fission::Conditions::AsLogical(slot, "or");
        const auto first = either ? Fission::Conditions::AsLogical(either->left, "and") : nullptr;
        if (!first || !Number(first->right))
            return false;
        choices.push_back(&first->right);
        return Choices(either->right, choices);
    }

    // Collects what the block stores in the state, wherever it does.
    bool Stores(std::vector<std::shared_ptr<Statement>> &body, uint32_t state, std::vector<Slot> &choices, uint32_t &count) const {
        return std::ranges::all_of(body, [&](const std::shared_ptr<Statement> &statement) {
            if (auto *store = NodeAs<AssignmentStatementNode>(statement); store && store->extraLeft.empty() && Scopes().Of(store->left) == state)
                return ++count, Choices(store->right, choices);
            bool known = true;
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { known = known && Stores(nested, state, choices, count); });
            return known;
        });
    }

    std::optional<Machine> Read(WhileStatementNode &loop, VariableDeclarationNode &start) const {
        const uint32_t state = Scopes().Of(start.identifier);
        if (state == Fission::ScopeMap::kNone || !Scopes().IsPrivate(state) || start.bConst || start.bExported)
            return std::nullopt;
        Machine machine;
        const auto done = TestOf(loop.condition, "~=", state);
        if (!done)
            return std::nullopt;
        machine.done = *done;
        uint32_t stores = 0;
        for (auto block = loop.body; block; block = machine.states.back().test->elseBranch) {
            const auto test = block->body.size() == 1 ? NodeCast<IfStatementNode>(block->body.front()) : nullptr;
            const auto key = test && test->thenBranch ? TestOf(test->condition, "==", state) : std::nullopt;
            if (!key) {
                if (machine.states.empty())
                    return std::nullopt;
                machine.other = block;
                if (!Stores(block->body, state, machine.otherNext, stores))
                    return std::nullopt;
                break;
            }
            if (*key == machine.done || std::ranges::any_of(machine.states, [&](const State &known) { return known.key == *key; }))
                return std::nullopt;
            machine.states.push_back({*key, test, {}});
            if (!Stores(test->thenBranch->body, state, machine.states.back().next, stores))
                return std::nullopt;
        }
        // nothing else reads or sets it
        const auto &variable = Scopes().Bindings()[state];
        if (variable.reads != machine.states.size() + 1 || variable.writes != stores)
            return std::nullopt;
        return machine;
    }

    static void Reduce(WhileStatementNode &loop, VariableDeclarationNode &start, Machine &machine) {
        std::vector<Slot> first;
        if (!Choices(start.value, first))
            return;
        const auto named = [&](double key) { return std::ranges::find(machine.states, key, &State::key); };
        const auto only = [](const State &state) -> AssignmentStatementNode * {
            const auto &body = state.test->thenBranch->body;
            return body.size() == 1 && !state.next.empty() ? NodeAs<AssignmentStatementNode>(body.front()) : nullptr;
        };
        bool reduced = false;
        const auto pass = [&](const std::vector<Slot> &slots) {
            for (const Slot slot : slots) {
                double key = *Number(*slot);
                for (size_t hops = 0; hops < machine.states.size(); ++hops) {
                    const auto state = named(key);
                    if (state == machine.states.end() || !only(*state) || !Number(only(*state)->right))
                        break;
                    key = *Number(only(*state)->right);
                }
                if (key != *Number(*slot)) {
                    *slot = Fission::MakeShared<NumberLiteralNode>(key);
                    reduced = true;
                }
            }
        };
        pass(first);
        for (const auto &state : machine.states)
            pass(state.next);
        pass(machine.otherNext);

        const auto names = [](const std::vector<Slot> &slots, double key) { return std::ranges::any_of(slots, [&](Slot slot) { return *Number(*slot) == key; }); };
        for (size_t hops = 0; hops < machine.states.size() && first.size() == 1; ++hops) {
            const double key = *Number(*first.front());
            const auto state = named(key);
            if (state == machine.states.end() || !only(*state) || names(machine.otherNext, key) ||
                std::ranges::any_of(machine.states, [&](const State &other) { return names(other.next, key); }))
                break;
            start.value = std::move(only(*state)->right);
            machine.states.erase(state);
            first.clear();
            if (!Choices(start.value, first))
                return;
            reduced = true;
        }
        if (!reduced)
            return;

        std::set<double> live;
        bool elsewhere = false;
        const auto reach = [&](const auto &self, const std::vector<Slot> &slots) -> void {
            for (const Slot slot : slots) {
                const double key = *Number(*slot);
                if (key == machine.done || !live.insert(key).second)
                    continue;
                if (const auto state = named(key); state != machine.states.end())
                    self(self, state->next);
                else if (!std::exchange(elsewhere, true))
                    self(self, machine.otherNext);
            }
        };
        reach(reach, first);
        std::erase_if(machine.states, [&](const State &state) { return !live.contains(state.key); });
        auto last = elsewhere ? machine.other : nullptr;
        if (!elsewhere && !machine.states.empty()) {
            last = machine.states.back().test->thenBranch;
            machine.states.pop_back();
        }
        for (auto &state : machine.states | std::views::reverse) {
            state.test->elseBranch = std::move(last);
            last = Fission::MakeShared<BlockStatementNode>();
            last->body.push_back(state.test);
        }
        loop.body = last ? std::move(last) : Fission::MakeShared<BlockStatementNode>();
    }
};
