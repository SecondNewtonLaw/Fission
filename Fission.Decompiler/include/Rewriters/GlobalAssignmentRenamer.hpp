// Names auto-generated locals from globals they feed without shadowing those globals.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

class GlobalAssignmentRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &s : scope)
            CollectCandidate(s, candidates);
        return candidates;
    }

  private:
    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        auto asn = NodeCast<AssignmentStatementNode>(stmt);
        if (!asn)
            return;
        // LHS is a bare identifier (`Global = ...`), not a field / index store and not itself an auto-name.
        auto lhs = NodeCast<IdentifierExpressionNode>(asn->left);
        if (!lhs || !lhs->identifier)
            return;
        const std::string &globalName = lhs->identifier->name;
        if (!ScopeAwareRenamer::IsBareIdentifier(globalName) || ScopeAwareRenamer::IsAutoName(globalName))
            return;
        // RHS is an auto-named local being stored into the global.
        auto rhs = NodeCast<IdentifierExpressionNode>(asn->right);
        if (!rhs || !rhs->identifier || !ScopeAwareRenamer::IsAutoName(rhs->identifier->name))
            return;
        candidates.emplace_back(rhs->identifier->name, ScopeAwareRenamer::LowerFirst(globalName));
    }
};
