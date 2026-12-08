// Converts value-shaped if-expressions in assignment and return position into balanced if
// statements. The depth metric counts every `if` token but only pairs it with an `end`, so a
// value-shaped `if` keeps adding measured nesting. Both positions recompile to identical bytecode
// when the assignment target is a current-frame local; an upvalue store is compiled differently, so
// those are left as expressions.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <functional>
#include <memory>
#include <vector>

class IfExpressionToStatement : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { ConvertBlock(stmts); }

  private:
    static std::shared_ptr<BlockStatementNode> Block(std::shared_ptr<Statement> statement) {
        auto block = Fission::MakeShared<BlockStatementNode>();
        if (statement)
            block->body.push_back(std::move(statement));
        return block;
    }

    static std::shared_ptr<Expression> CopyIdentifier(const std::shared_ptr<Expression> &expression) {
        const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier)
            return nullptr;
        return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(identifier->identifier->name));
    }

    static std::shared_ptr<IfStatementNode>
    Build(const std::shared_ptr<Expression> &value, const std::function<std::shared_ptr<Statement>(const std::shared_ptr<Expression> &)> &emit) {
        const auto conditional = std::dynamic_pointer_cast<IfExpressionNode>(value);
        if (!conditional || !conditional->condition)
            return nullptr;
        auto statement = Fission::MakeShared<IfStatementNode>();
        statement->condition = conditional->condition;
        statement->thenBranch = Block(emit(conditional->thenExpr));
        if (const auto nested = std::dynamic_pointer_cast<IfExpressionNode>(conditional->elseExpr); nested && nested->condition)
            statement->elseBranch = Block(Build(nested, emit));
        else if (conditional->elseExpr)
            statement->elseBranch = Block(emit(conditional->elseExpr));
        return statement;
    }

    // Read-only arms do not create calls or constructors, so rewriting the assignment can never
    // change when their evaluation happens relative to the surrounding statements.
    static bool IsSimpleArm(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue:
            return !AsLiteral<TableLiteralNode>(expression);
        case ASTNodeKind::IdentifierExpression:
            return true;
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expression);
            return !member->table || IsSimpleArm(member->table);
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(expression);
            return IsSimpleArm(index->left) && IsSimpleArm(index->right);
        }
        case ASTNodeKind::UnaryExpression:
            return IsSimpleArm(std::static_pointer_cast<UnaryExpressionNode>(expression)->operand);
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
            return IsSimpleArm(binary->left) && IsSimpleArm(binary->right);
        }
        default:
            return false;
        }
    }

    static bool HasSimpleArms(const std::shared_ptr<Expression> &value) {
        const auto conditional = std::dynamic_pointer_cast<IfExpressionNode>(value);
        if (!conditional)
            return IsSimpleArm(value);
        if (!IsSimpleArm(conditional->thenExpr))
            return false;
        return !conditional->elseExpr || HasSimpleArms(conditional->elseExpr);
    }

    void ConvertBlock(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto &statement = stmts[index];
            std::shared_ptr<IfStatementNode> replacement;
            if (const auto assignment = std::dynamic_pointer_cast<AssignmentStatementNode>(statement);
                assignment && assignment->right && assignment->right->nodeKind == ASTNodeKind::IfExpression && !IsObservableIdentifier(assignment->left)) {
                const auto target = CopyIdentifier(assignment->left);
                if (target && HasSimpleArms(assignment->right))
                    replacement = Build(assignment->right, [target](const std::shared_ptr<Expression> &arm) {
                        return Fission::MakeShared<AssignmentStatementNode>(CopyIdentifier(target), arm);
                    });
            } else if (
                const auto ret = std::dynamic_pointer_cast<ReturnStatementNode>(statement);
                ret && ret->valueRegister < 0 && ret->returnValues.size() == 1 && ret->returnValues.front() &&
                ret->returnValues.front()->nodeKind == ASTNodeKind::IfExpression
            ) {
                replacement = Build(ret->returnValues.front(), [](const std::shared_ptr<Expression> &arm) {
                    return Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{arm});
                });
            }
            if (replacement) {
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
                stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index), replacement);
                if (replacement->thenBranch)
                    ConvertBlock(replacement->thenBranch->body);
                if (replacement->elseBranch)
                    ConvertBlock(replacement->elseBranch->body);
            }
            if (const auto branch = std::dynamic_pointer_cast<IfStatementNode>(stmts[index])) {
                if (branch->thenBranch)
                    ConvertBlock(branch->thenBranch->body);
                if (branch->elseBranch)
                    ConvertBlock(branch->elseBranch->body);
            }
        }
    }
};
