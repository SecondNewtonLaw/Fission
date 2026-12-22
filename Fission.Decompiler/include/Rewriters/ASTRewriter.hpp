//
// Created by Dottik on 2/6/2026.
//

// Structural passes own statement vectors because visitors cannot replace parent children.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <memory>
#include <string>
#include <utility>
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
    // the repeat whose body RewriteLoopStatements is given, if it is one
    RepeatStatementNode *m_loopRepeat = nullptr;

    // Enclosing function declarations, innermost last. Used to tell a local read from an upvalue read:
    // a metamethod can mutate an upvalue but not another frame's local.
    std::vector<const FunctionDeclarationNode *> m_functionStack;

    // no closure is left to find in the function being rewritten
    bool m_holdsNoFunction = false;

    // the statement owning the block being rewritten; null at a function's top level
    const Statement *m_enclosingStatement = nullptr;

    // the block is the then-arm of a test of `name`, or one arm of an if whose other arm also ends assigning it: one more term of a
    // short-circuit chain
    bool ContinuesShortCircuitChain(const std::vector<std::shared_ptr<Statement>> &stmts, const std::string &name) const {
        const auto *guard = m_enclosingStatement && m_enclosingStatement->nodeKind == ASTNodeKind::IfStatement
                                ? static_cast<const IfStatementNode *>(m_enclosingStatement)
                                : nullptr;
        if (!guard)
            return false;
        const bool inThen = guard->thenBranch && &guard->thenBranch->body == &stmts;
        const bool inElse = guard->elseBranch && &guard->elseBranch->body == &stmts;
        if (!inThen && !inElse)
            return false;
        const auto named = [&](const std::shared_ptr<Expression> &expression) {
            const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
            return identifier && identifier->identifier && identifier->identifier->name == name;
        };
        auto tested = guard->condition;
        if (const auto negated = NodeCast<UnaryExpressionNode>(tested); negated && negated->op == "not ")
            tested = negated->operand;
        if (inThen && named(tested))
            return true;
        const auto &other = inThen ? guard->elseBranch : guard->thenBranch;
        if (!other || other->body.empty())
            return false;
        const auto last = NodeCast<AssignmentStatementNode>(other->body.back());
        return last && named(last->left);
    }

    enum class ConstantKind { None, Nil, Boolean, Number, String };

    // what Luau's constant folder (O1+) makes of the expression; None when it stays a runtime value
    static ConstantKind FoldedConstant(const std::shared_ptr<Expression> &expression) {
        if (AsLiteral<NilLiteralNode>(expression))
            return ConstantKind::Nil;
        if (AsLiteral<BooleanLiteralNode>(expression))
            return ConstantKind::Boolean;
        if (AsLiteral<NumberLiteralNode>(expression) || AsLiteral<IntegerLiteralNode>(expression))
            return ConstantKind::Number;
        if (AsLiteral<StringLiteralNode>(expression))
            return ConstantKind::String;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            const auto operand = FoldedConstant(unary->operand);
            if (unary->op == "not ")
                return operand == ConstantKind::None ? ConstantKind::None : ConstantKind::Boolean;
            if (unary->op == "-")
                return operand == ConstantKind::Number ? ConstantKind::Number : ConstantKind::None;
            if (unary->op == "#")
                return operand == ConstantKind::String ? ConstantKind::Number : ConstantKind::None;
            return ConstantKind::None;
        }
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary)
            return ConstantKind::None;
        const auto left = FoldedConstant(binary->left), right = FoldedConstant(binary->right);
        if (left == ConstantKind::None || right == ConstantKind::None)
            return ConstantKind::None;
        const auto &op = binary->op;
        if (op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^")
            return left == ConstantKind::Number && right == ConstantKind::Number ? ConstantKind::Number : ConstantKind::None;
        if (op == "..")
            return left == ConstantKind::String && right == ConstantKind::String ? ConstantKind::String : ConstantKind::None;
        if (op == "==" || op == "~=")
            return ConstantKind::Boolean;
        if (op == "<" || op == "<=" || op == ">" || op == ">=")
            return left == right && (left == ConstantKind::Number || left == ConstantKind::String) ? ConstantKind::Boolean : ConstantKind::None;
        if (op == "and" || op == "or")
            return left == right ? left : ConstantKind::Boolean;
        return ConstantKind::None;
    }

    // Luau's isConditionFast: the left side of `and`/`or` that compiles to jumps rather than an operand select
    static bool IsConditionFast(const std::shared_ptr<Expression> &expression) {
        if (FoldedConstant(expression) != ConstantKind::None)
            return true;
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary)
            return false;
        static constexpr std::string_view kFast[] = {"and", "or", "==", "~=", "<", "<=", ">", ">="};
        return std::ranges::find(kFast, binary->op) != std::end(kFast);
    }

    // a name held in the current function's own register: neither a global nor one of its upvalues
    bool IsRegisterLocal(const std::shared_ptr<Expression> &expression) const {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && !identifier->identifier->bIsGlobal &&
               (m_functionStack.empty() || !m_functionStack.back() || !m_functionStack.back()->capturedNames.contains(identifier->identifier->name));
    }

    bool IsObservableIdentifier(const std::shared_ptr<Expression> &expression) const {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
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
            if (auto *fn = stmt && stmt->nodeKind == ASTNodeKind::FunctionDeclarationNode ? static_cast<FunctionDeclarationNode *>(stmt.get()) : nullptr;
                fn && fn->lpFunctionBody) {
                m_functionStack.push_back(fn);
                const auto *enclosing = std::exchange(m_enclosingStatement, nullptr);
                const bool holdsNone = std::exchange(m_holdsNoFunction, fn->lpFunctionBody->bHoldsNoFunction);
                RewriteBlock(fn->lpFunctionBody->body);
                m_holdsNoFunction = holdsNone;
                m_enclosingStatement = enclosing;
                m_functionStack.pop_back();
                continue;
            }
            if (!m_holdsNoFunction) {
                ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) {
                    if (MayHoldFunction(expr))
                        RewriteExpression(expr);
                });
                // a call can be a statement without a wrapper, and then has no slot
                if (stmt && (stmt->nodeKind == ASTNodeKind::CallExpression || stmt->nodeKind == ASTNodeKind::MethodCallExpression))
                    RewriteExpression(AsExpression(stmt));
            }
            const auto repeat = stmt && stmt->nodeKind == ASTNodeKind::RepeatStatement ? std::static_pointer_cast<RepeatStatementNode>(stmt) : nullptr;
            const bool loop = IsLoopStatement(stmt);
            ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) {
                if (loop) {
                    const auto saved = m_tailScopeExpr;
                    m_tailScopeExpr = repeat ? repeat->condition : nullptr;
                    PrepareLoopStatements(body);
                    m_tailScopeExpr = saved;
                }
                const auto *flat = NodeAs<BlockStatementNode>(stmt);
                const auto *enclosing = std::exchange(m_enclosingStatement, stmt.get());
                RewriteBlock(body, repeat ? repeat->condition : flat && !flat->bEmitAsDoBlock ? tailScope : nullptr);
                m_enclosingStatement = enclosing;
                if (loop) {
                    const auto saved = m_tailScopeExpr;
                    m_tailScopeExpr = repeat ? repeat->condition : nullptr;
                    const auto savedRepeat = std::exchange(m_loopRepeat, repeat.get());
                    RewriteLoopStatements(body);
                    m_loopRepeat = savedRepeat;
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
        if (auto *fn = expr->nodeKind == ASTNodeKind::FunctionDeclarationNode ? static_cast<FunctionDeclarationNode *>(expr.get()) : nullptr;
            fn && fn->lpFunctionBody) {
            m_functionStack.push_back(fn);
            const auto *enclosing = std::exchange(m_enclosingStatement, nullptr);
            const bool holdsNone = std::exchange(m_holdsNoFunction, fn->lpFunctionBody->bHoldsNoFunction);
            RewriteBlock(fn->lpFunctionBody->body);
            m_holdsNoFunction = holdsNone;
            m_enclosingStatement = enclosing;
            m_functionStack.pop_back();
        } else
            ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) {
                if (MayHoldFunction(child))
                    RewriteExpression(child);
            });
    }

    // names and scalar literals hold no expression, so no function body either
    static bool MayHoldFunction(const std::shared_ptr<Expression> &expr) {
        return expr && expr->nodeKind != ASTNodeKind::IdentifierExpression &&
               (expr->nodeKind != ASTNodeKind::LiteralValue || static_cast<const LiteralNode *>(expr.get())->bIsTableLiteral);
    }
};
