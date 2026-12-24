//
// Created by Dottik on 22/12/2026.
//

// Drops the parentheses that keep a call to one value where the local function it calls always returns exactly one, or where it is the
// last argument of a call rebuilt from its inlined body.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/DeadCodeSupport.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

class SingleResultCalls {
  public:
    explicit SingleResultCalls(const Fission::ScopeMap &map) : m_map(map) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        auto visit = [&](std::vector<Stmt> &body) {
            for (const auto &statement : body) {
                ForEachStatementExpression(statement, [&](const Expr &expression) { Walk(expression); });
                if (const auto expression = AsExpression(statement))
                    Walk(expression);
            }
        };
        Fission::VisitEveryBlock(statements, visit);
    }

  private:
    using Expr = std::shared_ptr<Expression>;
    using Stmt = std::shared_ptr<Statement>;

    const Fission::ScopeMap &m_map;
    boost::unordered_flat_map<uint32_t, bool> m_known;

    void Walk(const Expr &expression) {
        if (!expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return;
        if (auto *call = NodeAs<CallExpressionNode>(expression); call && call->bAdjustToOne && GivesOne(call->callee)) {
            call->bAdjustToOne = false;
            call->bReturnsOne = true;
        }
        if (auto *call = NodeAs<CallExpressionNode>(expression); call && call->recoveredFrom >= 0 && !call->arguments.empty())
            if (const auto *function = Fission::FunctionOf(m_map, m_map.Of(call->callee)); function && !function->bIsVarArg) {
                // the values kept from the parameters left are theirs again as a `nil`
                if (Spread(call->arguments.back()) && call->arguments.size() < static_cast<size_t>(function->argumentCount))
                    call->arguments.push_back(Fission::MakeShared<NilLiteralNode>());
            }
        // an operand and an arm of a choice are one value as they are
        const bool single = expression->nodeKind == ASTNodeKind::IfExpression || expression->nodeKind == ASTNodeKind::BinaryExpression ||
                            expression->nodeKind == ASTNodeKind::UnaryExpression;
        ForEachSubExpression(expression, [&](const Expr &child) {
            if (auto *call = single ? NodeAs<CallExpressionNode>(child) : nullptr)
                call->bAdjustToOne = false;
            else if (auto *method = single ? NodeAs<NameCallExpressionNode>(child) : nullptr)
                method->bAdjustToOne = false;
            Walk(child);
        });
    }

    // drops the parentheses that keep a last argument to one value, if it has them
    static bool Spread(const Expr &expression) {
        const auto drop = [](auto *values) { return values && std::exchange(values->bAdjustToOne, false); };
        return drop(NodeAs<CallExpressionNode>(expression)) || drop(NodeAs<NameCallExpressionNode>(expression)) || drop(NodeAs<VarArgExpression>(expression));
    }

    bool GivesOne(const Expr &callee) {
        const uint32_t binding = m_map.Of(callee);
        if (binding == Fission::ScopeMap::kNone)
            return false;
        // a function calling itself counts as unknown while it is looked at
        if (const auto [known, fresh] = m_known.try_emplace(binding, false); !fresh)
            return known->second;
        const auto *function = Fission::FunctionOf(m_map, binding);
        const bool one = function && function->lpFunctionBody && Returns(function->lpFunctionBody->body) && EveryReturnGivesOne(function->lpFunctionBody->body);
        return m_known[binding] = one;
    }

    // whether control never runs off the end of the body
    static bool Returns(const std::vector<Stmt> &body) {
        if (body.empty() || !body.back())
            return false;
        if (body.back()->nodeKind == ASTNodeKind::ReturnExpression)
            return true;
        if (const auto *block = NodeAs<BlockStatementNode>(body.back()))
            return Returns(block->body);
        const auto *branch = NodeAs<IfStatementNode>(body.back());
        return branch && branch->thenBranch && branch->elseBranch && Returns(branch->thenBranch->body) && Returns(branch->elseBranch->body);
    }

    bool EveryReturnGivesOne(const std::vector<Stmt> &body) {
        return std::ranges::all_of(body, [&](const Stmt &statement) {
            if (const auto *result = NodeAs<ReturnStatementNode>(statement)) {
                if (result->returnValues.size() != 1)
                    return false;
                const auto *call = NodeAs<CallExpressionNode>(result->returnValues.front());
                return !Fission::IsMultiValue(result->returnValues.front()) || (call && GivesOne(call->callee));
            }
            bool one = true;
            ForEachChildBlock(statement, [&](const std::vector<Stmt> &inner) { one = one && EveryReturnGivesOne(inner); });
            return one;
        });
    }
};
