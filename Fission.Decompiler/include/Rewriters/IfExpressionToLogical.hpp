// Rewrites value-shaped if-expressions whose then arm is provably truthy into `C and A or B`.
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
        m_logical = logical && !HasFlattenedStateMachine(statements);
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &statement : stmts) {
            FoldBooleanBranch(statement);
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

    // A value that is guaranteed non-nil/non-false, so `C and A or B` can never fall through A.
    static bool IsTruthyValue(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue:
            if (const auto boolean = AsLiteral<BooleanLiteralNode>(expression))
                return boolean->value;
            return !AsLiteral<NilLiteralNode>(expression);
        case ASTNodeKind::UnaryExpression: {
            const auto unary = std::static_pointer_cast<UnaryExpressionNode>(expression);
            return unary->op != "not ";
        }
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
            return binary->op == ".." || binary->op == "+" || binary->op == "-" || binary->op == "*" || binary->op == "/" || binary->op == "%" ||
                   binary->op == "^" || binary->op == "//";
        }
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expression);
            return IdentifierName(member->table) == "Enum";
        }
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(expression);
            if (const std::string name = IdentifierName(call->callee);
                name == "tostring" || name == "type" || name == "typeof" || name == "rawlen" || name == "newproxy")
                return true;
            const auto member = NodeCast<MemberExpressionNode>(call->callee);
            if (!member)
                return false;
            const std::string library = IdentifierName(member->table);
            return library == "Vector3" || library == "Vector2" || library == "CFrame" || library == "Color3" || library == "UDim" || library == "UDim2" ||
                   library == "Instance" || library == "Random" || library == "TweenInfo";
        }
        default:
            return false;
        }
    }

    // Exact negation: `==`/`~=` swap, every other test keeps its expression under `not` so NaN and
    // comparison errors behave the same.
    static std::shared_ptr<Expression> Negate(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ")
            return unary->operand;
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
            if (!IsTruthyValue(cursor->thenExpr))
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
