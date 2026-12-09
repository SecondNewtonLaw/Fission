//
// Created by Dottik on 9/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <boost/unordered/unordered_flat_set.hpp>
#include <memory>
#include <string>
#include <vector>

// Drops every store to a local name nothing reads, when each store's value is a literal, a local or a logical mix of
// them: a state variable left behind once its dispatcher is gone. Names are matched across scopes, so one read of a
// name anywhere keeps all of its stores.
class WriteOnlyLocalEliminator {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        if (!Collect(statements) || m_opaque)
            return;
        for (const auto &name : m_written)
            if (!m_read.contains(name) && !m_kept.contains(name))
                m_dead.insert(name);
        if (!m_dead.empty())
            Remove(statements);
    }

  private:
    boost::unordered_flat_set<std::string> m_read, m_written, m_kept, m_dead;
    // a closure held a statement kind the walk cannot account for
    bool m_opaque = false;

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        const auto id =
            expression && expression->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(expression) : nullptr;
        return id && id->identifier && !id->identifier->bIsGlobal ? &id->identifier->name : nullptr;
    }

    // evaluating it runs nothing and cannot raise
    static bool Pure(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return true;
        if (expression->nodeKind == ASTNodeKind::LiteralValue)
            return AsLiteral<TableLiteralNode>(expression) == nullptr && AsLiteral<VectorNode>(expression) == nullptr;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return NameOf(expression) != nullptr;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "not " && Pure(unary->operand);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression)
            return (binary->op == "and" || binary->op == "or") && Pure(binary->left) && Pure(binary->right);
        return false;
    }

    // a store that disappears with its name: one local target and a value with no effects
    static const std::string *Store(const std::shared_ptr<Statement> &statement) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement); declaration && !declaration->bExported && !declaration->bRetain)
            return Pure(declaration->value) ? NameOf(declaration->identifier) : nullptr;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement))
            return Pure(assignment->right) ? NameOf(assignment->left) : nullptr;
        return nullptr;
    }

    // every name a binding or target introduces that no removable store covers
    void Keep(const std::shared_ptr<Expression> &target) {
        if (const auto *name = NameOf(target)) {
            m_kept.insert(*name);
            return;
        }
        ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) { Keep(child); });
    }

    void Read(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            m_read.insert(*name);
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            m_opaque = m_opaque || !CollectFunction(*function);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Read(child); });
    }

    bool CollectFunction(FunctionDeclarationNode &function) {
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                Keep(argument->argumentName);
        for (const auto &captured : function.capturedNames)
            m_read.insert(captured);
        return !function.lpFunctionBody || Collect(function.lpFunctionBody->body);
    }

    // false when a statement kind it cannot account for appears
    bool Collect(const std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements) {
            Fission::CheckDecompileDeadline();
            if (!statement)
                continue;
            if (const auto *name = Store(statement)) {
                m_written.insert(*name);
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) {
                    if (NameOf(slot) != name)
                        Read(slot);
                });
                continue;
            }
            switch (statement->nodeKind) {
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
                Keep(declaration->identifier);
                Read(declaration->value);
                break;
            }
            case ASTNodeKind::AssignmentStatement: {
                const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
                if (NameOf(assignment->left))
                    Keep(assignment->left);
                else
                    Read(assignment->left);
                Read(assignment->right);
                break;
            }
            case ASTNodeKind::CompoundAssignment:
            case ASTNodeKind::ExpressionStatement:
            case ASTNodeKind::ReturnExpression:
            case ASTNodeKind::IfStatement:
            case ASTNodeKind::WhileStatement:
            case ASTNodeKind::RepeatStatement:
            case ASTNodeKind::BlockStatement:
            case ASTNodeKind::BreakStatement:
            case ASTNodeKind::ContinueStatement:
            case ASTNodeKind::Comment:
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { Read(slot); });
                break;
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
                Keep(loop->loopVariable);
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { Read(slot); });
                break;
            }
            case ASTNodeKind::ForGeneral: {
                const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
                for (const auto &variable : loop->loopVariables)
                    Keep(variable);
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { Read(slot); });
                break;
            }
            case ASTNodeKind::CallExpression:
            case ASTNodeKind::MethodCallExpression: {
                const auto &rets = statement->nodeKind == ASTNodeKind::CallExpression ? std::static_pointer_cast<CallExpressionNode>(statement)->rets
                                                                                      : std::static_pointer_cast<NameCallExpressionNode>(statement)->rets;
                for (const auto &ret : rets)
                    Keep(ret);
                Read(std::static_pointer_cast<Expression>(statement));
                break;
            }
            case ASTNodeKind::FunctionDeclarationNode: {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                m_kept.insert(function->functionName);
                m_read.insert(function->functionName);
                if (!CollectFunction(*function))
                    return false;
                break;
            }
            default:
                return false;
            }
            bool known = true;
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { known = known && Collect(nested); });
            if (!known)
                return false;
        }
        return true;
    }

    void RemoveIn(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                Remove(function->lpFunctionBody->body);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { RemoveIn(child); });
    }

    void Remove(std::vector<std::shared_ptr<Statement>> &statements) {
        std::erase_if(statements, [&](const std::shared_ptr<Statement> &statement) {
            const auto *name = Store(statement);
            return name && m_dead.contains(*name);
        });
        for (const auto &statement : statements) {
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { RemoveIn(slot); });
            if (const auto expression = AsExpression(statement))
                RemoveIn(expression);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { Remove(nested); });
        }
    }
};
