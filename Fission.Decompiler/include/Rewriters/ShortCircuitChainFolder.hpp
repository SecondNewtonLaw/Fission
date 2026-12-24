//
// Created by Dottik on 23/9/2026.
//

// Folds the statement shapes short-circuit lowering leaves behind: `x = a; x = x or b`, guarded assignments, chains whose every term
// goes on to one shared use, and `x = x` residue.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "Rewriters/TailValueRewriter.hpp"

#include <memory>
#include <optional>
#include <vector>

// Runs before names are declared.
class ShortCircuitChainFolder : public Fission::TailValueRewriter {
  public:
    // `constantOperands`: the chunk was compiled at O1+, where `x or K` takes ORK
    explicit ShortCircuitChainFolder(bool constantOperands = true) : TailValueRewriter(false), m_constantOperands(constantOperands) {}

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        ForgetText();
        for (size_t i = 0; i < stmts.size(); ++i)
            if (const auto folded = AsLogicalStore(stmts[i]); folded && !KeepsGuard(stmts, i, *folded))
                stmts[i] = folded;
        std::erase_if(stmts, IsTriviallyDeadIf);
        for (size_t i = 0; i < stmts.size(); ++i)
            while (MergeAt(stmts, i))
                ;
        for (size_t i = 0; i < stmts.size();)
            if (FoldTail(stmts, i, TailFold::Stores))
                ForgetText();
            else
                ++i;
        std::erase_if(stmts, [&](const auto &stmt) { return IsSelfAssign(stmt); });
    }

  private:
    bool m_constantOperands;

    // `if not x then x = y end` as `x = x or y`, and `if x then x = y end` as `x = x and y`; null for anything else
    std::shared_ptr<AssignmentStatementNode> AsLogicalStore(const std::shared_ptr<Statement> &stmt) const {
        const auto *guard = NodeAs<IfStatementNode>(stmt);
        if (!guard || !guard->thenBranch || guard->elseBranch)
            return nullptr;
        std::shared_ptr<AssignmentStatementNode> store;
        for (const auto &inner : guard->thenBranch->body) {
            // the lifter annotates moves
            if (NodeCast<CommentNode>(inner))
                continue;
            if (store)
                return nullptr;
            store = NodeCast<AssignmentStatementNode>(inner);
            if (!store)
                return nullptr;
        }
        const auto operand = Fission::Conditions::NotOperand(guard->condition);
        const auto tested = operand ? operand : guard->condition;
        if (!store || !Fission::AsVariableStore(store) || !SameVariable(tested, store->left))
            return nullptr;
        auto folded = Fission::MakeShared<AssignmentStatementNode>(
            store->left, Fission::MakeShared<BinaryExpressionNode>(operand ? "or" : "and", tested, store->right)
        );
        folded->bFromCallTemp = store->bFromCallTemp;
        return folded;
    }

    // whether the source wrote the guard at `at` out, or a later pass folds it with the statement before
    bool KeepsGuard(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at, const AssignmentStatementNode &folded) const {
        const auto previous = at > 0 ? Fission::AsVariableStore(stmts[at - 1]) : std::nullopt;
        const bool chained = previous && SameVariable(previous->target, folded.left);
        if (chained && (previous->call || CallsLate(*previous, folded)))
            return true;
        if (ContinuesShortCircuitChain(stmts, *LocalName(folded.left)))
            return false;
        // a lone `x = x or y` over a plain x and a register or constant y is Luau's OR/ORK, never a test and a copy;
        // inside a chain the left side is itself a condition and keeps the jumps
        const auto &operand = std::static_pointer_cast<BinaryExpressionNode>(folded.right)->right;
        if (!IsRegisterLocal(operand) && !(m_constantOperands && FoldedConstant(operand) != ConstantKind::None))
            return false;
        const auto next = at + 1 < stmts.size() ? AsLogicalStore(stmts[at + 1]) : nullptr;
        return !(next && SameVariable(next->left, folded.left)) && !(chained && IsConditionFast(previous->value));
    }

    // `local v = X or f()` calls straight into v; a call moved from its temporary was a later assignment
    static bool CallsLate(const Fission::VariableStore &first, const AssignmentStatementNode &second) { return first.declares && second.bFromCallTemp; }

    // `x = a; x = x or b` as `x = a or b`
    bool MergeAt(std::vector<std::shared_ptr<Statement>> &stmts, size_t at) {
        const auto second = at + 1 < stmts.size() ? NodeCast<AssignmentStatementNode>(stmts[at + 1]) : nullptr;
        const auto *select = second && Fission::AsVariableStore(second) ? NodeAs<BinaryExpressionNode>(second->right) : nullptr;
        if (!select || (select->op != "or" && select->op != "and") || !SameVariable(select->left, second->left))
            return false;
        const auto first = Fission::AsVariableStore(stmts[at]);
        if (!first || first->call || !SameVariable(first->target, second->left) || CallsLate(*first, *second) ||
            !StoreMayWaitFor(first->target, select->right, first->declares))
            return false;
        const auto value = Fission::MakeShared<BinaryExpressionNode>(select->op, first->value, select->right);
        if (first->declares)
            stmts[at] = StandingFor(stmts[at], Fission::MakeShared<VariableDeclarationNode>(first->target, value));
        else
            stmts[at] = StandingFor(stmts[at], Fission::MakeShared<AssignmentStatementNode>(first->target, value));
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at) + 1);
        return true;
    }

    bool IsSelfAssign(const std::shared_ptr<Statement> &stmt) const {
        const auto *assign = NodeAs<AssignmentStatementNode>(stmt);
        return assign && assign->extraLeft.empty() && assign->extraRight.empty() && SameVariable(assign->left, assign->right);
    }

    static bool ReadsInSilence(const std::shared_ptr<Expression> &expr) {
        if (LocalName(expr) || FoldedConstant(expr) != ConstantKind::None)
            return true;
        const auto operand = Fission::Conditions::NotOperand(expr);
        return operand && ReadsInSilence(operand);
    }

    // the empty `if` an earlier fold leaves
    static bool IsTriviallyDeadIf(const std::shared_ptr<Statement> &stmt) {
        const auto *branch = NodeAs<IfStatementNode>(stmt);
        const auto empty = [](const std::shared_ptr<BlockStatementNode> &arm) { return !arm || arm->body.empty(); };
        return branch && empty(branch->thenBranch) && empty(branch->elseBranch) && (!branch->condition || ReadsInSilence(branch->condition));
    }
};

// Folds the and-chains later passes expose by flattening guarded arms.
class AndChainFolder : public Fission::TailValueRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        ForgetText();
        for (size_t i = 0; i < stmts.size(); ++i)
            if (FoldTail(stmts, i, TailFold::Conjunctions))
                ForgetText();
    }
};
