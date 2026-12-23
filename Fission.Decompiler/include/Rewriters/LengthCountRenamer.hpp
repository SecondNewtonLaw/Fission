// Names one unambiguous length result `count` per scope.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

class LengthCountRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        return ScopeAwareRenamer::FromValues(scope, [](const std::shared_ptr<Expression> &value) -> std::string {
            const auto unary = NodeCast<UnaryExpressionNode>(value);
            return unary && unary->op == "#" ? "count" : "";
        });
    }
};
