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
            if (FoldTemporary(stmts, i) || TryFoldSharedTailIf(stmts[i]) || TryFoldFallback(stmts, i) || FoldTail(stmts, i, TailFold::Results) ||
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
        if (!guard || !Fission::Conditions::IsBoolean(guard->condition))
            return false;
        const auto first = Fission::AsVariableStore(stmts[i]);
        const auto preset = first && !first->call ? AsLiteral<BooleanLiteralNode>(first->value) : nullptr;
        const auto second = preset ? Fission::AsVariableStore(guard->thenBranch->body.front()) : std::nullopt;
        if (!second || second->declares || second->fromCallTemp || !SameVariable(first->target, second->target) ||
            !StoreMayWaitFor(first->target, guard->condition, first->declares) || !StoreMayWaitFor(first->target, second->value, first->declares))
            return false;
        const auto value = WithoutBooleanChoice(second->value);
        // two literals: a test storing its outcome fills the variable in both arms, so this is the source's own `if`
        if (AsLiteral<BooleanLiteralNode>(value))
            return false;
        const auto tested = preset->value ? Fission::Conditions::Negated(guard->condition) : guard->condition;
        // a left side that is no condition over a local or constant compiles to an operand select, not the source's test
        if (!IsConditionFast(tested) && (IsRegisterLocal(value) || (m_constantOperands && FoldedConstant(value) != ConstantKind::None)))
            return false;
        Store(stmts, i, *first, Fission::MakeShared<BinaryExpressionNode>(preset->value ? "or" : "and", tested, value));
        return true;
    }

  private:
    bool m_constantOperands;

    // an `if` with one statement and no `else`
    static const IfStatementNode *LoneGuard(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at) {
        const auto *guard = at < stmts.size() ? NodeAs<IfStatementNode>(stmts[at]) : nullptr;
        const bool lone = guard && guard->thenBranch && guard->thenBranch->body.size() == 1 && (!guard->elseBranch || guard->elseBranch->body.empty());
        return lone ? guard : nullptr;
    }

    // `X and true or false` over a boolean X is X itself
    static Expr WithoutBooleanChoice(const Expr &value) {
        const auto either = Fission::Conditions::AsLogical(value, "or");
        const auto both = either ? Fission::Conditions::AsLogical(either->left, "and") : nullptr;
        const auto yes = both ? AsLiteral<BooleanLiteralNode>(both->right) : nullptr;
        const auto no = both ? AsLiteral<BooleanLiteralNode>(either->right) : nullptr;
        return yes && no && yes->value && !no->value && Fission::Conditions::IsBoolean(both->left) ? both->left : value;
    }

    // puts `value` in the store at `i` and drops the guard after it
    static void Store(std::vector<std::shared_ptr<Statement>> &stmts, size_t i, const Fission::VariableStore &store, const Expr &value) {
        const auto declaration = NodeCast<VariableDeclarationNode>(stmts[i]);
        if (declaration) {
            declaration->value = value;
        } else {
            // the variable is no longer the temporary its flags describe
            auto *target = NodeAs<IdentifierExpressionNode>(store.target);
            const bool copied = target->identifier->bCopiedMerge;
            target->identifier = Fission::MakeShared<Identifier>(target->identifier->name);
            target->identifier->bCopiedMerge = copied;
            if (store.declares)
                stmts[i] = StandingFor(stmts[i], Fission::MakeShared<VariableDeclarationNode>(store.target, value));
            else
                stmts[i] = StandingFor(stmts[i], Fission::MakeShared<AssignmentStatementNode>(store.target, value));
        }
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1);
    }

    static bool IsConstantLiteral(const Expr &expr) {
        return expr && expr->nodeKind == ASTNodeKind::LiteralValue && expr->literalKind != LiteralNodeKind::Table &&
               expr->literalKind != LiteralNodeKind::Vector && expr->literalKind != LiteralNodeKind::Unknown;
    }

    // Whether every path through `body` stores a constant in the variable before anything can see what it held.
    bool EveryPathStoresFirst(const std::vector<std::shared_ptr<Statement>> &body, const Expr &variable) {
        if (body.empty())
            return false;
        if (const auto *nested = NodeAs<IfStatementNode>(body.front()))
            return nested->thenBranch && nested->elseBranch && StoreMayWaitFor(variable, nested->condition) &&
                   EveryPathStoresFirst(nested->thenBranch->body, variable) && EveryPathStoresFirst(nested->elseBranch->body, variable);
        const auto store = Fission::AsVariableStore(body.front());
        return store && !store->declares && SameVariable(store->target, variable) && IsConstantLiteral(store->value);
    }

    // `if C1 then v = K; if not C2 then T end else T end`, or with `not C1` and the arms swapped, is `if C1 and C2 then v = K else T end`
    // when T first stores to v on every path. An and/or chain repeats its tail once per level of these.
    bool TryFoldSharedTailIf(const std::shared_ptr<Statement> &stmt) {
        auto *outer = NodeAs<IfStatementNode>(stmt);
        if (!outer || !outer->thenBranch || !outer->elseBranch)
            return false;
        const auto operand = Fission::Conditions::NotOperand(outer->condition);
        return TryFoldArm(*outer, outer->condition, outer->thenBranch, outer->elseBranch) ||
               (operand && TryFoldArm(*outer, operand, outer->elseBranch, outer->thenBranch));
    }

    // the arms by value: a fold replaces the branches they come from
    bool TryFoldArm(IfStatementNode &outer, const Expr condition, const Block action, const Block tail) {
        if (action->body.size() != 2)
            return false;
        const auto store = Fission::AsVariableStore(action->body[0]);
        const auto *guard = NodeAs<IfStatementNode>(action->body[1]);
        const auto passed = guard && !guard->elseBranch && guard->thenBranch ? Fission::Conditions::NotOperand(guard->condition) : nullptr;
        if (!store || store->declares || !IsConstantLiteral(store->value) || !passed || !StoreMayWaitFor(store->target, passed) ||
            !EveryPathStoresFirst(tail->body, store->target) || !SameText(tail->body, guard->thenBranch->body))
            return false;
        auto stored = Fission::MakeShared<BlockStatementNode>();
        stored->body = {action->body[0]};
        outer.condition = Fission::MakeShared<BinaryExpressionNode>("and", condition, passed);
        outer.elseBranch = guard->thenBranch;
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

    std::optional<Fission::VariableStore> StoreTo(const Expr &variable, const std::shared_ptr<Statement> &stmt) const {
        auto store = Fission::AsVariableStore(stmt);
        return store && !store->declares && SameVariable(store->target, variable) ? store : std::nullopt;
    }
};

// Folds guarded values again once fusion has merged the split `local v` / `v = X` they need.
class GuardedValueFolder : public ShortCircuitFolder {
  public:
    using ShortCircuitFolder::ShortCircuitFolder;

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 0; i + 1 < stmts.size();)
            if (!TryFoldGuardedValue(stmts, i) && !TryFoldPresetBoolean(stmts, i))
                ++i;
    }
};
