// Rewrites value-shaped if-expressions whose then arm is a truthy constant into `C and A or B`.
// Flattened state machines are left alone: their reference source spells the branches out and the
// and/or form loses measurable similarity there.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "SourceGenerator/Generator.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

class IfExpressionToLogical : public ASTRewriter {
  public:
    // `logical` also rewrites value arms into `C and A or B`; the boolean folds are exact and always run.
    void Run(std::vector<std::shared_ptr<Statement>> &statements, const bool logical = true) {
        m_logical = logical;
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &statement : stmts) {
            FoldBooleanBranch(statement);
            if (m_logical)
                FoldAssignmentBranch(statement);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                Transform(const_cast<std::shared_ptr<Expression> &>(expression), m_logical);
            });
        }
    }

  private:
    bool m_logical = true;

    // `if c then x = false else x = true end` is the compiler's shape for `x = not c`: the test runs before the store either way
    static void FoldBooleanBranch(std::shared_ptr<Statement> &statement) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || !branch->elseBranch || branch->thenBranch->body.size() != 1 || branch->elseBranch->body.size() != 1)
            return;
        const auto first = NodeCast<AssignmentStatementNode>(branch->thenBranch->body.front());
        const auto second = NodeCast<AssignmentStatementNode>(branch->elseBranch->body.front());
        bool thenValue = false, elseValue = false;
        if (!first || !second || IdentifierName(first->left).empty() || IdentifierName(first->left) != IdentifierName(second->left) ||
            !BooleanValue(first->right, thenValue) || !BooleanValue(second->right, elseValue) || thenValue == elseValue)
            return;
        std::shared_ptr<Expression> value = Fission::MakeShared<IfExpressionNode>(branch->condition, first->right, second->right);
        Transform(value, false);
        if (!NodeCast<IfExpressionNode>(value))
            statement = Fission::MakeShared<AssignmentStatementNode>(first->left, value);
    }

    static bool ExtractAssignmentValue(const std::shared_ptr<Statement> &statement, std::shared_ptr<Expression> &target,
                                       std::shared_ptr<Expression> &value) {
        if (!statement)
            return false;
        if (const auto block = NodeCast<BlockStatementNode>(statement))
            return block->body.size() == 1 && ExtractAssignmentValue(block->body.front(), target, value);
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            if (!assignment->extraLeft.empty() || !assignment->extraRight.empty() || IdentifierName(assignment->left).empty())
                return false;
            if (target && IdentifierName(target) != IdentifierName(assignment->left))
                return false;
            if (!target)
                target = assignment->left;
            value = assignment->right;
            return value != nullptr;
        }
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || !branch->elseBranch)
            return false;
        std::shared_ptr<Expression> thenTarget, elseTarget, thenValue, elseValue;
        if (!ExtractAssignmentValue(branch->thenBranch, thenTarget, thenValue) || !ExtractAssignmentValue(branch->elseBranch, elseTarget, elseValue))
            return false;
        if (IdentifierName(thenTarget) != IdentifierName(elseTarget) || (target && IdentifierName(target) != IdentifierName(thenTarget)))
            return false;
        if (!IsTruthyConstant(thenValue))
            return false;
        if (!target)
            target = thenTarget;
        value = Fission::MakeShared<BinaryExpressionNode>(
            "or", Fission::MakeShared<BinaryExpressionNode>("and", branch->condition, thenValue), elseValue
        );
        return true;
    }

    static void FoldAssignmentBranch(std::shared_ptr<Statement> &statement) {
        if (!NodeCast<IfStatementNode>(statement))
            return;
        std::shared_ptr<Expression> target, value;
        if (!ExtractAssignmentValue(statement, target, value))
            return;
        statement = Fission::MakeShared<AssignmentStatementNode>(target, value);
    }

    static std::string IdentifierName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier ? identifier->identifier->name : std::string{};
    }

    static bool HasFlattenedStateMachine(const std::vector<std::shared_ptr<Statement>> &stmts) {
        for (const auto &statement : stmts) {
            if (!statement)
                continue;
            if (const auto loop = NodeCast<WhileStatementNode>(statement)) {
                if (const auto binary = NodeCast<BinaryExpressionNode>(loop->condition);
                    binary && binary->op == "~=" && (!IdentifierName(binary->left).empty() || !IdentifierName(binary->right).empty()))
                    return true;
            }
            bool found = false;
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { found = found || HasFlattenedStateMachine(body); });
            if (found)
                return true;
        }
        return false;
    }

    // A truthy compile-time constant: only then does `C and A or B` compile to the if-expression's own jumps; any other
    // middle value gets a truthiness test of its own
    static bool IsTruthyConstant(const std::shared_ptr<Expression> &expression) {
        if (const auto boolean = AsLiteral<BooleanLiteralNode>(expression))
            return boolean->value;
        const auto kind = FoldedConstant(expression);
        if (kind == ConstantKind::Number || kind == ConstantKind::String)
            return true;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression)) {
            if (binary->op == "or")
                return IsTruthyConstant(binary->right) || IsTruthyConstant(binary->left);
            if (binary->op == "and")
                return IsTruthyConstant(binary->left) && IsTruthyConstant(binary->right);
        }
        if (const auto conditional = NodeCast<IfExpressionNode>(expression))
            return IsTruthyConstant(conditional->thenExpr) && IsTruthyConstant(conditional->elseExpr);
        return false;
    }

    // Exact negation: `==`/`~=` swap, every other test keeps its expression under `not` so NaN and
    // comparison errors behave the same; `not x` sheds its `not` only over a value that is already a boolean.
    static std::shared_ptr<Expression> Negate(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ") {
            const auto inner = NodeCast<UnaryExpressionNode>(unary->operand);
            const auto compare = NodeCast<BinaryExpressionNode>(unary->operand);
            if ((inner && inner->op == "not ") ||
                (compare && (compare->op == "==" || compare->op == "~=" || compare->op == "<" || compare->op == "<=" || compare->op == ">" || compare->op == ">=")))
                return unary->operand;
        }
        if (const auto binary = NodeCast<BinaryExpressionNode>(condition); binary && (binary->op == "==" || binary->op == "~="))
            return Fission::MakeShared<BinaryExpressionNode>(binary->op == "==" ? "~=" : "==", binary->left, binary->right);
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    static std::string Render(const std::shared_ptr<Expression> &expression) {
        SourceGenerator generator;
        expression->Accept(&generator);
        return generator.buffer.str();
    }

    static bool BooleanValue(const std::shared_ptr<Expression> &expression, bool &value) {
        const auto literal = AsLiteral<BooleanLiteralNode>(expression);
        if (!literal)
            return false;
        value = literal->value;
        return true;
    }

    static void Transform(std::shared_ptr<Expression> &slot, const bool logical) {
        if (!slot)
            return;
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) { Transform(const_cast<std::shared_ptr<Expression> &>(child), logical); });

        auto conditional = NodeCast<IfExpressionNode>(slot);
        if (!conditional)
            return;

        // `if c then false else true` is exactly `not c`; and the value is a real boolean either way.
        bool thenValue = false, elseValue = false;
        if (conditional->thenExpr && conditional->elseExpr && !NodeCast<IfExpressionNode>(conditional->elseExpr) &&
            BooleanValue(conditional->thenExpr, thenValue) && BooleanValue(conditional->elseExpr, elseValue) && !thenValue && elseValue) {
            slot = Negate(conditional->condition);
            return;
        }
        // a comparison or `not` read as a value is already the boolean `if c then true else false` picks
        const auto compare = NodeCast<BinaryExpressionNode>(conditional->condition);
        const auto negation = NodeCast<UnaryExpressionNode>(conditional->condition);
        if (conditional->thenExpr && conditional->elseExpr && BooleanValue(conditional->thenExpr, thenValue) &&
            BooleanValue(conditional->elseExpr, elseValue) && thenValue && !elseValue &&
            ((negation && negation->op == "not ") ||
             (compare && (compare->op == "==" || compare->op == "~=" || compare->op == "<" || compare->op == "<=" || compare->op == ">" || compare->op == ">=")))) {
            slot = conditional->condition;
            return;
        }

        if (!logical)
            return;

        // `if c then a or b else b` is `c and a or b` for any `a`
        if (const auto either = NodeCast<BinaryExpressionNode>(conditional->thenExpr);
            either && either->op == "or" && conditional->elseExpr && Render(either->right) == Render(conditional->elseExpr)) {
            slot = Fission::MakeShared<BinaryExpressionNode>(
                "or", Fission::MakeShared<BinaryExpressionNode>("and", conditional->condition, either->left), conditional->elseExpr
            );
            return;
        }

        std::vector<std::pair<std::shared_ptr<Expression>, std::shared_ptr<Expression>>> arms;
        auto cursor = conditional;
        while (cursor) {
            if (!IsTruthyConstant(cursor->thenExpr))
                return;
            arms.emplace_back(cursor->condition, cursor->thenExpr);
            cursor = NodeCast<IfExpressionNode>(cursor->elseExpr);
        }
        auto tail = conditional;
        while (const auto next = NodeCast<IfExpressionNode>(tail->elseExpr))
            tail = next;
        std::shared_ptr<Expression> result = tail->elseExpr;
        for (auto it = arms.rbegin(); it != arms.rend(); ++it)
            result = Fission::MakeShared<BinaryExpressionNode>("or", Fission::MakeShared<BinaryExpressionNode>("and", it->first, it->second), result);
        slot = result;
    }
};
