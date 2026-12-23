//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <cstdint>
#include <memory>
#include <vector>

namespace Fission {

// The `local x` that makes a variable and no other; null when there is none.
inline const VariableDeclarationNode *SoleDeclaration(const ScopeMap &map, uint32_t binding) {
    const auto &variable = map.Bindings()[binding];
    if (variable.kind != ScopeMap::BindingKind::Local || !variable.declaration || variable.declaration->nodeKind != ASTNodeKind::VariableDeclaration)
        return nullptr;
    const auto *declaration = static_cast<const VariableDeclarationNode *>(variable.declaration);
    const bool alone = declaration->extraIdentifiers.empty() && declaration->extraValues.empty();
    return alone && map.Of(declaration->identifier) == binding ? declaration : nullptr;
}

// The function a variable never stored to again is declared as; null when there is none.
inline const FunctionDeclarationNode *FunctionOf(const ScopeMap &map, uint32_t binding) {
    if (binding == ScopeMap::kNone || !map.IsConstant(binding) || !map.Bindings()[binding].declaration)
        return nullptr;
    if (const auto *declaration = SoleDeclaration(map, binding))
        return NodeAs<FunctionDeclarationNode>(declaration->value);
    const ASTNode *statement = map.Bindings()[binding].declaration;
    if (statement->nodeKind == ASTNodeKind::ExpressionStatement)
        statement = static_cast<const ExpressionStatementNode *>(statement)->expression.get();
    return statement && statement->nodeKind == ASTNodeKind::FunctionDeclarationNode ? static_cast<const FunctionDeclarationNode *>(statement) : nullptr;
}

// The `x = value` that makes this write and no other; null when there is none.
inline const AssignmentStatementNode *SoleStore(const ScopeMap::Occurrence &occurrence) {
    if (occurrence.access != ScopeMap::Access::Write || !occurrence.statement || occurrence.statement->nodeKind != ASTNodeKind::AssignmentStatement)
        return nullptr;
    const auto *store = static_cast<const AssignmentStatementNode *>(occurrence.statement);
    return store->extraLeft.empty() && store->extraRight.empty() && store->left.get() == occurrence.node ? store : nullptr;
}

template <typename Visit> void VisitEveryBlock(std::vector<std::shared_ptr<Statement>> &body, Visit &visit);

template <typename Visit> void VisitBlocksIn(const std::shared_ptr<Expression> &expression, Visit &visit) {
    if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
        if (function->lpFunctionBody)
            VisitEveryBlock(function->lpFunctionBody->body, visit);
        return;
    }
    ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { VisitBlocksIn(child, visit); });
}

// Calls `visit(body)` for each statement list of a program, those of its functions included, after the lists inside it.
template <typename Visit> void VisitEveryBlock(std::vector<std::shared_ptr<Statement>> &body, Visit &visit) {
    for (const auto &statement : body) {
        CheckDecompileDeadline();
        if (const auto expression = AsExpression(statement))
            VisitBlocksIn(expression, visit);
        else
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { VisitBlocksIn(slot, visit); });
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &inner) { VisitEveryBlock(inner, visit); });
    }
    visit(body);
}

} // namespace Fission
