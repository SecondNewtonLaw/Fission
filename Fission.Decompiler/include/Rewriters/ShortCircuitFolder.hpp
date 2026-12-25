//
// Created by Dottik on 2/6/2026.
//

// Folds a store and the test that may replace it, `v = x; if v then v = y end`, and collapses short-circuit diamonds whose copies of
// one tail render identically.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "Rewriters/TailValueRewriter.hpp"

#include <algorithm>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

class ShortCircuitFolder : public Fission::TailValueRewriter {
  public:
    // `constantOperands`: the chunk was compiled at O1+, where `x or K` takes ORK
    explicit ShortCircuitFolder(bool constantOperands = true) : m_constantOperands(constantOperands) {}

  protected:
    using Expr = std::shared_ptr<Expression>;
    using Block = std::shared_ptr<BlockStatementNode>;

    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        ForgetText();
        for (size_t i = 0; i < stmts.size();)
            if (FoldTemporary(stmts, i) || TryFoldSharedTailIf(stmts, i) || TryFoldFallback(stmts, i) || FoldTail(stmts, i, TailFold::Results) ||
                TryFoldGuardedValue(stmts, i) || TryFoldPresetBoolean(stmts, i))
                ForgetText();
            else
                ++i;
    }

    // `v = X; if v then v = Y end` is `v = X and Y`; with `if not v` it is `v = X or Y`
    bool TryFoldGuardedValue(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        const auto *guard = LoneGuard(stmts, i + 1);
        if (!guard)
            return false;
        const auto second = Fission::AsVariableStore(guard->thenBranch->body.front());
        const auto operand = Fission::Conditions::NotOperand(guard->condition);
        const auto tested = operand ? operand : guard->condition;
        if (!second || second->declares || !SameVariable(tested, second->target))
            return false;
        const auto first = Fission::AsVariableStore(stmts[i]);
        if (!first || !SameVariable(first->target, tested) || (first->declares && second->fromCallTemp) ||
            !StoreMayWaitFor(first->target, second->value, first->declares))
            return false;
        Store(stmts, i, *first, Fission::MakeShared<BinaryExpressionNode>(operand ? "or" : "and", first->value, second->value));
        return true;
    }

    // `v = false; if K then v = E end` is `v = K and E`, and `v = true; if K then v = E end` is `v = not K or E`, when K
    // can only be true or false: the preset is exactly what the skipped test leaves behind
    bool TryFoldPresetBoolean(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        const auto *guard = LoneGuard(stmts, i + 1);
        if (!guard || !Fission::Conditions::IsFalseWhenFalsy(guard->condition))
            return false;
        const auto first = Fission::AsVariableStore(stmts[i]);
        const auto preset = first && !first->call ? AsLiteral<BooleanLiteralNode>(first->value) : nullptr;
        if (preset && preset->value && !Fission::Conditions::IsBoolean(guard->condition))
            return false;
        const auto second = preset ? Fission::AsVariableStore(guard->thenBranch->body.front()) : std::nullopt;
        if (!second || second->declares || second->fromCallTemp || !SameVariable(first->target, second->target) ||
            !StoreMayWaitFor(first->target, guard->condition, first->declares) || !StoreMayWaitFor(first->target, second->value, first->declares))
            return false;
        const auto value = WithoutBooleanChoice(second->value);
        // two literals: a test storing its outcome fills the variable in both arms, so this is the source's own `if`
        if (AsLiteral<BooleanLiteralNode>(value))
            return false;
        const auto passed = Fission::Conditions::NotOperand(guard->condition);
        const auto tested = !preset->value                                            ? guard->condition
                            : passed && Fission::Conditions::IsTrueWhenTruthy(passed) ? passed
                                                                                      : Fission::Conditions::Negated(guard->condition);
        // a left side that is no condition over a local or constant compiles to an operand select, not the source's test
        if (!IsConditionFast(tested) && (IsRegisterLocal(value) || (m_constantOperands && FoldedConstant(value) != ConstantKind::None)))
            return false;
        Store(stmts, i, *first, Fission::MakeShared<BinaryExpressionNode>(preset->value ? "or" : "and", tested, value));
        return true;
    }

    // an `if` with one statement and no `else`, unless the source put the store ahead of it on a line of its own
    static const IfStatementNode *LoneGuard(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at) {
        const auto *guard = at < stmts.size() && stmts[at - 1]->linesBehind <= 0 ? NodeAs<IfStatementNode>(stmts[at]) : nullptr;
        const bool lone = guard && guard->thenBranch && guard->thenBranch->body.size() == 1 && (!guard->elseBranch || guard->elseBranch->body.empty());
        return lone ? guard : nullptr;
    }

  private:
    bool m_constantOperands;

    // `X and true or false` over a boolean X is X itself
    static Expr WithoutBooleanChoice(const Expr &value) {
        const auto either = Fission::Conditions::AsLogical(value, "or");
        const auto both = either ? Fission::Conditions::AsLogical(either->left, "and") : nullptr;
        const auto yes = both ? AsLiteral<BooleanLiteralNode>(both->right) : nullptr;
        const auto no = both ? AsLiteral<BooleanLiteralNode>(either->right) : nullptr;
        return yes && no && yes->value && !no->value && Fission::Conditions::IsBoolean(both->left) ? both->left : value;
    }

  protected:
    // puts `value` in the store at `i` and drops the guard after it
    static void Store(std::vector<std::shared_ptr<Statement>> &stmts, size_t i, const Fission::VariableStore &store, const Expr &value) {
        int32_t behind = -1;
        for (const auto *guard = NodeAs<IfStatementNode>(stmts[i + 1]); guard; guard = NodeAs<IfStatementNode>(guard->thenBranch->body.back()))
            behind = guard->thenBranch->body.back()->linesBehind;
        const auto declaration = NodeCast<VariableDeclarationNode>(stmts[i]);
        if (declaration) {
            declaration->value = value;
        } else {
            // the variable is no longer the temporary its flags describe
            auto *target = NodeAs<IdentifierExpressionNode>(store.target);
            const auto written = target->identifier;
            target->identifier = Fission::MakeShared<Identifier>(written->name);
            target->identifier->bCopiedMerge = written->bCopiedMerge;
            target->identifier->outlivedLoops = written->outlivedLoops;
            if (store.declares)
                stmts[i] = StandingFor(stmts[i], Fission::MakeShared<VariableDeclarationNode>(store.target, value));
            else
                stmts[i] = StandingFor(stmts[i], Fission::MakeShared<AssignmentStatementNode>(store.target, value));
        }
        stmts[i]->linesBehind = behind;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1);
    }

  private:
    static bool IsConstantLiteral(const Expr &expr) {
        return expr && expr->nodeKind == ASTNodeKind::LiteralValue && expr->literalKind != LiteralNodeKind::Table &&
               expr->literalKind != LiteralNodeKind::Vector && expr->literalKind != LiteralNodeKind::Unknown;
    }

    // Whether every path through `body` stores to the variable before anything can see what it held.
    bool EveryPathStoresFirst(const std::vector<std::shared_ptr<Statement>> &body, const Expr &variable) {
        if (body.empty())
            return false;
        if (const auto *nested = NodeAs<IfStatementNode>(body.front()))
            return nested->thenBranch && nested->elseBranch && StoreMayWaitFor(variable, nested->condition) &&
                   EveryPathStoresFirst(nested->thenBranch->body, variable) && EveryPathStoresFirst(nested->elseBranch->body, variable);
        const auto store = Fission::AsVariableStore(body.front());
        return store && !store->declares && SameVariable(store->target, variable) && StoreMayWaitFor(variable, store->value);
    }

    // `if C1 then v = K; if not C2 then T end else T end`, or with `not C1` and the arms swapped, is `if C1 and C2 then v = K else T end`
    // when T first stores to v on every path. An and/or chain repeats its tail once per level of these.
    bool TryFoldSharedTailIf(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        auto *outer = NodeAs<IfStatementNode>(stmts[i]);
        if (!outer || !outer->thenBranch || !outer->elseBranch)
            return false;
        return TryFoldArm(stmts, i, outer->condition, outer->thenBranch, outer->elseBranch) ||
               TryFoldArm(stmts, i, Fission::Conditions::Inverted(outer->condition), outer->elseBranch, outer->thenBranch);
    }

    // the arms by value: a fold replaces the branches they come from
    bool TryFoldArm(std::vector<std::shared_ptr<Statement>> &stmts, size_t i, const Expr condition, const Block action, const Block tail) {
        if (action->body.size() != 2)
            return false;
        const auto store = Fission::AsVariableStore(action->body[0]);
        if (!store || store->declares || !IsConstantLiteral(store->value) || !EveryPathStoresFirst(tail->body, store->target))
            return false;
        // T is behind one test, or behind several that store K again in between: `C1 and (C2 or C3) or T`
        Expr passed, through;
        for (const auto *arm = action.get();;) {
            const auto *guard = NodeAs<IfStatementNode>(arm->body[1]);
            if (!guard || !guard->thenBranch || guard->elseBranch || !StoreMayWaitFor(store->target, guard->condition))
                return false;
            const auto test = Fission::Conditions::Inverted(guard->condition);
            passed = passed ? Fission::MakeShared<BinaryExpressionNode>("or", passed, test) : test;
            through = through ? Fission::MakeShared<BinaryExpressionNode>("and", through, guard->condition) : guard->condition;
            arm = guard->thenBranch.get();
            if (SameText(tail->body, arm->body))
                break;
            const auto again = arm->body.size() == 2 ? StoreTo(store->target, arm->body[0]) : std::nullopt;
            if (!again || !Fission::Conditions::SameArm(again->value, store->value))
                return false;
        }
        const auto both = Fission::MakeShared<BinaryExpressionNode>("and", condition, passed);
        // with `true` for K it is the value `C1 and C2 or T`, with `false` the value `(not C1 or not C2) and T`
        const auto preset = AsLiteral<BooleanLiteralNode>(store->value);
        if (preset && Fission::Conditions::IsBoolean(preset->value ? passed : through)) {
            const auto either = preset->value ? both : Fission::MakeShared<BinaryExpressionNode>("or", Fission::Conditions::Inverted(condition), through);
            if (const auto last = tail->body.size() == 1 ? Fission::AsVariableStore(tail->body.front()) : std::nullopt) {
                const auto value = Fission::MakeShared<BinaryExpressionNode>(preset->value ? "or" : "and", either, last->value);
                stmts[i] = StandingFor(stmts[i], Fission::MakeShared<AssignmentStatementNode>(store->target, value));
                return true;
            }
            // the store goes ahead of the first test
            if (StoreMayWaitFor(store->target, condition)) {
                const auto rest = Fission::MakeShared<IfStatementNode>();
                rest->thenBranch = tail;
                rest->condition = preset->value ? std::shared_ptr<Expression>(Fission::MakeShared<UnaryExpressionNode>("not ", either)) : either;
                stmts[i] = StandingFor(stmts[i], action->body[0]);
                stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1, rest);
                return true;
            }
        }
        auto &outer = *NodeAs<IfStatementNode>(stmts[i]);
        auto stored = Fission::MakeShared<BlockStatementNode>();
        stored->body = {action->body[0]};
        outer.condition = both;
        outer.elseBranch = tail;
        outer.thenBranch = std::move(stored);
        return true;
    }

    // `local v; if not C then v = F else v = P or F end` is `local v; v = C and P or F`, and so is an else arm of `v = P; v = v or F`
    bool TryFoldFallback(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        const auto *bare = NodeAs<VariableDeclarationNode>(stmts[i]);
        const auto *branch = i + 1 < stmts.size() ? NodeAs<IfStatementNode>(stmts[i + 1]) : nullptr;
        const auto condition = branch && branch->thenBranch && branch->elseBranch ? Fission::Conditions::Inverted(branch->condition) : nullptr;
        if (!bare || bare->value || !bare->extraIdentifiers.empty() || !condition || branch->thenBranch->body.size() != 1)
            return false;
        const auto &chosen = branch->elseBranch->body;
        if (chosen.empty() || chosen.size() > 2)
            return false;
        const auto fallback = StoreTo(bare->identifier, branch->thenBranch->body.front());
        const auto last = StoreTo(bare->identifier, chosen.back());
        const auto either = fallback && last ? Fission::Conditions::AsLogical(last->value, "or") : nullptr;
        if (!either || !Fission::Conditions::SameArm(either->right, fallback->value))
            return false;
        auto primary = either->left;
        if (chosen.size() == 2) {
            const auto first = StoreTo(bare->identifier, chosen.front());
            const bool plain = IsConstantLiteral(fallback->value) || NodeAs<IdentifierExpressionNode>(fallback->value);
            if (!first || !plain || !SameVariable(either->left, bare->identifier) || !StoreMayWaitFor(bare->identifier, fallback->value))
                return false;
            primary = first->value;
        }
        const auto value =
            Fission::MakeShared<BinaryExpressionNode>("or", Fission::MakeShared<BinaryExpressionNode>("and", condition, primary), fallback->value);
        stmts[i + 1] = StandingFor(stmts[i + 1], Fission::MakeShared<AssignmentStatementNode>(bare->identifier, value));
        return true;
    }

  protected:
    std::optional<Fission::VariableStore> StoreTo(const Expr &variable, const std::shared_ptr<Statement> &stmt) const {
        auto store = Fission::AsVariableStore(stmt);
        return store && !store->declares && SameVariable(store->target, variable) ? store : std::nullopt;
    }
};

// Folds guarded values again once fusion has merged the split `local v` / `v = X` they need.
class GuardedValueFolder : public ShortCircuitFolder {
  public:
    using ShortCircuitFolder::ShortCircuitFolder;

    [[nodiscard]] bool Changed() const { return m_changed; }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 0; i + 1 < stmts.size();)
            if (TryFoldGuardedValue(stmts, i) || TryFoldPresetBoolean(stmts, i) || TryFoldRepeatedPreset(stmts, i))
                m_changed = true;
            else
                ++i;
    }

  private:
    bool m_changed = false;

    // `v = true; if A then v = true; if B then v = E end end`: no statement stores a second time what is there, so it is `not A or not B or E`
    bool TryFoldRepeatedPreset(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        const auto *outer = stmts[i]->linesBehind <= 0 ? NodeAs<IfStatementNode>(stmts[i + 1]) : nullptr;
        const auto *arm = outer && (!outer->elseBranch || outer->elseBranch->body.empty()) ? outer->thenBranch.get() : nullptr;
        const auto first = arm && arm->body.size() == 2 ? Fission::AsVariableStore(stmts[i]) : std::nullopt;
        const auto preset = first && !first->call ? AsLiteral<BooleanLiteralNode>(first->value) : nullptr;
        const auto again = preset && preset->value ? StoreTo(first->target, arm->body.front()) : std::nullopt;
        const auto repeated = again && !again->call ? AsLiteral<BooleanLiteralNode>(again->value) : nullptr;
        const auto *inner = repeated && repeated->value ? LoneGuard(arm->body, 1) : nullptr;
        const auto last = inner ? StoreTo(first->target, inner->thenBranch->body.front()) : std::nullopt;
        if (!last || last->fromCallTemp)
            return false;
        auto value = last->value;
        for (const auto &test : {inner->condition, outer->condition}) {
            if (!StoreMayWaitFor(first->target, test, first->declares))
                return false;
            const auto passed = Fission::Conditions::NotOperand(test);
            value = Fission::MakeShared<BinaryExpressionNode>(
                "or", passed && Fission::Conditions::IsTrueWhenTruthy(passed) ? passed : Fission::Conditions::Negated(test), value
            );
        }
        if (!StoreMayWaitFor(first->target, last->value, first->declares))
            return false;
        Store(stmts, i, *first, value);
        return true;
    }
};
