// Rewrites value-shaped if-expressions whose then arm is provably truthy into `C and A or B`.
// Flattened state machines are left alone: their reference source spells the branches out and the
// and/or form loses measurable similarity there.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

class IfExpressionToLogical : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        if (HasFlattenedStateMachine(statements))
            return;
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &statement : stmts)
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                Transform(const_cast<std::shared_ptr<Expression> &>(expression));
            });
    }

  private:
    static std::string IdentifierName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier ? identifier->identifier->name : std::string{};
    }

    static bool HasFlattenedStateMachine(const std::vector<std::shared_ptr<Statement>> &stmts) {
        for (const auto &statement : stmts) {
            if (!statement)
                continue;
            if (const auto loop = std::dynamic_pointer_cast<WhileStatementNode>(statement)) {
                if (const auto binary = std::dynamic_pointer_cast<BinaryExpressionNode>(loop->condition);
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
            const auto member = std::dynamic_pointer_cast<MemberExpressionNode>(call->callee);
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

    static void Transform(std::shared_ptr<Expression> &slot) {
        if (!slot)
            return;
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) { Transform(const_cast<std::shared_ptr<Expression> &>(child)); });

        auto conditional = std::dynamic_pointer_cast<IfExpressionNode>(slot);
        if (!conditional)
            return;

        std::vector<std::pair<std::shared_ptr<Expression>, std::shared_ptr<Expression>>> arms;
        auto cursor = conditional;
        while (cursor) {
            if (!IsTruthyValue(cursor->thenExpr))
                return;
            arms.emplace_back(cursor->condition, cursor->thenExpr);
            cursor = std::dynamic_pointer_cast<IfExpressionNode>(cursor->elseExpr);
        }
        auto tail = conditional;
        while (const auto next = std::dynamic_pointer_cast<IfExpressionNode>(tail->elseExpr))
            tail = next;
        std::shared_ptr<Expression> result = tail->elseExpr;
        for (auto it = arms.rbegin(); it != arms.rend(); ++it)
            result = Fission::MakeShared<BinaryExpressionNode>("or", Fission::MakeShared<BinaryExpressionNode>("and", it->first, it->second), result);
        slot = result;
    }
};
