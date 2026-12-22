// Folds `for i = a, b do local x = i; x = ... end` into a write to the loop variable; only that form stops O2 unrolling.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <cstdint>
#include <memory>
#include <vector>

class LoopVariableWriteFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        const Fission::ScopeMap map{statements};
        WalkBlock(statements, map);
    }

  private:
    static void Fold(ForNumericNode &loop, const Fission::ScopeMap &map) {
        auto &body = loop.lpLoopBody->body;
        const auto *declaration = body.empty() ? nullptr : NodeAs<VariableDeclarationNode>(body.front());
        if (!declaration || declaration->bConst || declaration->bExported || declaration->type || !declaration->extraIdentifiers.empty() ||
            !declaration->extraValues.empty())
            return;
        const uint32_t counter = map.Of(loop.loopVariable), copy = map.Of(declaration->identifier);
        if (counter == Fission::ScopeMap::kNone || copy == Fission::ScopeMap::kNone || map.Of(declaration->value) != counter)
            return;
        const auto &from = map.Bindings()[counter];
        const auto &to = map.Bindings()[copy];
        // the copy's own value is the loop variable's only mention, and the copy is written: the compiler made this copy
        if (!map.IsPrivate(counter) || from.reads != 1 || from.writes != 0 || to.uncertain || to.writes == 0)
            return;
        loop.loopVariable = declaration->identifier;
        body.erase(body.begin());
    }

    static void WalkBlock(std::vector<std::shared_ptr<Statement>> &body, const Fission::ScopeMap &map) {
        for (const auto &statement : body) {
            Fission::CheckDecompileDeadline();
            if (auto *loop = NodeAs<ForNumericNode>(statement); loop && loop->lpLoopBody)
                Fold(*loop, map);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkExpression(expression, map); });
            if (const auto expression = AsExpression(statement))
                WalkExpression(expression, map);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { WalkBlock(nested, map); });
        }
    }

    static void WalkExpression(const std::shared_ptr<Expression> &expression, const Fission::ScopeMap &map) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            if (const auto &body = std::static_pointer_cast<FunctionDeclarationNode>(expression)->lpFunctionBody)
                WalkBlock(body->body, map);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child, map); });
    }
};
