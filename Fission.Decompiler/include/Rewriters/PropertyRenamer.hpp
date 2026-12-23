// Names locals from their sole property-read value source.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

class PropertyRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        // reassigned to something else, the property's name would mislead
        return ScopeAwareRenamer::FromValues(scope, Leaf, /*sole=*/true);
    }

    // what a field read is of, lower-first
    static std::string Leaf(const std::shared_ptr<Expression> &value) {
        std::shared_ptr<Expression> key;
        if (const auto member = NodeCast<MemberExpressionNode>(value))
            key = member->key;
        else if (const auto index = NodeCast<IndexExpressionNode>(value))
            key = index->right;
        const auto literal = AsLiteral<StringLiteralNode>(key);
        if (!literal)
            return "";
        const std::string constant = ScopeAwareRenamer::CamelFromConstant(literal->value);
        return constant.empty() ? ScopeAwareRenamer::CamelCase(literal->value) : constant;
    }
};
