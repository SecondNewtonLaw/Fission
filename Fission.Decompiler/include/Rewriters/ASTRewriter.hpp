//
// Created by Dottik on 2/6/2026.
//

// Structural passes own statement vectors because visitors cannot replace parent children.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <memory>
#include <vector>

class ASTRewriter {
  public:
    virtual ~ASTRewriter() = default;

    void Run(std::vector<std::shared_ptr<Statement>> &statements) { RewriteBlock(statements); }

  protected:
    // Runs post-order after nested blocks.
    virtual void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) = 0;
    virtual void RewriteLoopStatements(std::vector<std::shared_ptr<Statement>> &) {}
    // a loop body before its children are rewritten
    virtual void PrepareLoopStatements(std::vector<std::shared_ptr<Statement>> &) {}

    // A repeat condition shares its body's scope and must participate in use analysis.
    std::shared_ptr<Expression> m_tailScopeExpr;

    // Enclosing function declarations, innermost last. Used to tell a local read from an upvalue read:
    // a metamethod can mutate an upvalue but not another frame's local.
    std::vector<const FunctionDeclarationNode *> m_functionStack;

    bool IsObservableIdentifier(const std::shared_ptr<Expression> &expression) const {
        const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier)
            return false;
        if (identifier->identifier->bIsGlobal)
            return true;
        return std::ranges::any_of(m_functionStack, [&](const FunctionDeclarationNode *function) {
            return function && function->capturedNames.contains(identifier->identifier->name);
        });
    }

    void RewriteBlock(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &tailScope = nullptr) {
        for (auto &stmt : stmts) {
            Fission::CheckDecompileDeadline();
            if (auto fn = stmt && stmt->nodeKind == ASTNodeKind::FunctionDeclarationNode ? std::static_pointer_cast<FunctionDeclarationNode>(stmt) : nullptr;
                fn && fn->lpFunctionBody) {
                m_functionStack.push_back(fn.get());
                RewriteBlock(fn->lpFunctionBody->body);
                m_functionStack.pop_back();
                continue;
            }
            ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { RewriteExpression(expr); });
            const auto repeat = stmt && stmt->nodeKind == ASTNodeKind::RepeatStatement ? std::static_pointer_cast<RepeatStatementNode>(stmt) : nullptr;
            const bool loop = IsLoopStatement(stmt);
            ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) {
                if (loop) {
                    const auto saved = m_tailScopeExpr;
                    m_tailScopeExpr = repeat ? repeat->condition : nullptr;
                    PrepareLoopStatements(body);
                    m_tailScopeExpr = saved;
                }
                RewriteBlock(body, repeat ? repeat->condition : nullptr);
                if (loop) {
                    const auto saved = m_tailScopeExpr;
                    m_tailScopeExpr = repeat ? repeat->condition : nullptr;
                    RewriteLoopStatements(body);
                    m_tailScopeExpr = saved;
                }
            });
        }
        const auto saved = m_tailScopeExpr;
        m_tailScopeExpr = tailScope;
        RewriteStatements(stmts);
        m_tailScopeExpr = saved;
    }

    // descend into function bodies reachable through expressions (closures, methods, inline call-arg closures).
    void RewriteExpression(const std::shared_ptr<Expression> &expr) {
        if (!expr)
            return;
        if (auto fn = expr->nodeKind == ASTNodeKind::FunctionDeclarationNode ? std::static_pointer_cast<FunctionDeclarationNode>(expr) : nullptr;
            fn && fn->lpFunctionBody) {
            m_functionStack.push_back(fn.get());
            RewriteBlock(fn->lpFunctionBody->body);
            m_functionStack.pop_back();
        } else
            ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { RewriteExpression(child); });
    }
};
