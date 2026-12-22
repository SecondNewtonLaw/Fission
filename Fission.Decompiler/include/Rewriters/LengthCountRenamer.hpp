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
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &s : scope)
            CollectCandidate(s, candidates);
        return candidates;
    }

  private:
    // A `#expr` length unary.
    static bool IsLength(const std::shared_ptr<Expression> &expr) {
        auto un = NodeCast<UnaryExpressionNode>(expr);
        return un && un->op == "#";
    }

    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!stmt)
            return;
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            if (auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier && ScopeAwareRenamer::IsAutoName(id->identifier->name))
                if (IsLength(decl->value))
                    candidates.emplace_back(id->identifier->name, "count");
            return;
        }
        if (auto asn = NodeCast<AssignmentStatementNode>(stmt)) {
            if (auto lid = NodeCast<IdentifierExpressionNode>(asn->left); lid && lid->identifier && ScopeAwareRenamer::IsAutoName(lid->identifier->name))
                if (IsLength(asn->right))
                    candidates.emplace_back(lid->identifier->name, "count");
            return;
        }
    }
};
