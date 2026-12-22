//
// Created by Dottik on 22/12/2026.
//

// Drops the parentheses that keep a call to one value where the local function it calls always returns exactly one.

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
        ForEachSubExpression(expression, [&](const Expr &child) { Walk(child); });
    }

    [[nodiscard]] const FunctionDeclarationNode *FunctionIn(uint32_t binding) const {
        const auto *statement = m_map.Bindings()[binding].declaration;
        if (!statement || !m_map.IsConstant(binding))
            return nullptr;
        if (const auto *declaration = Fission::SoleDeclaration(m_map, binding))
            return NodeAs<FunctionDeclarationNode>(declaration->value);
        if (statement->nodeKind == ASTNodeKind::ExpressionStatement)
            statement = static_cast<const ExpressionStatementNode *>(statement)->expression.get();
        return statement && statement->nodeKind == ASTNodeKind::FunctionDeclarationNode ? static_cast<const FunctionDeclarationNode *>(statement) : nullptr;
    }

    bool GivesOne(const Expr &callee) {
        const uint32_t binding = m_map.Of(callee);
        if (binding == Fission::ScopeMap::kNone)
            return false;
        // a function calling itself counts as unknown while it is looked at
        if (const auto [known, fresh] = m_known.try_emplace(binding, false); !fresh)
            return known->second;
        const auto *function = FunctionIn(binding);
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
