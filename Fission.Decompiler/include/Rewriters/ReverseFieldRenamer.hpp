// Names auto-generated locals and parameters from the field they feed.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ReverseFieldRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        return Collect(scope, ScopeAwareRenamer::IsAutoName);
    }

    static std::vector<std::pair<std::string, std::string>> DetectParameters(const std::vector<std::shared_ptr<Statement>> &scope) {
        return Collect(scope, ScopeAwareRenamer::IsGeneratedArgument);
    }

  private:
    using Wanted = bool (*)(const std::string &);

    static std::vector<std::pair<std::string, std::string>> Collect(const std::vector<std::shared_ptr<Statement>> &scope, Wanted wanted) {
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &s : scope)
            CollectCandidate(s, candidates, wanted);
        // stored in fields of different names, a local is none of them
        std::unordered_map<std::string, const std::string *> leaves;
        std::unordered_set<std::string> several;
        for (const auto &[name, leaf] : candidates)
            if (const auto [known, fresh] = leaves.try_emplace(name, &leaf); !fresh && *known->second != leaf)
                several.insert(name);
        std::erase_if(candidates, [&](const auto &candidate) { return several.contains(candidate.first); });
        return candidates;
    }

    // The field name written to: `obj.field` / `obj["field"]`.
    static std::string FieldKey(const std::shared_ptr<Expression> &lhs) {
        if (auto mem = NodeCast<MemberExpressionNode>(lhs)) {
            if (auto key = AsLiteral<StringLiteralNode>(mem->key))
                return key->value;
        }
        if (auto idx = NodeCast<IndexExpressionNode>(lhs)) {
            if (auto key = AsLiteral<StringLiteralNode>(idx->right))
                return key->value;
        }
        return "";
    }

    // `{ key = v3 }`: a constructor field names the local it stores
    static void CollectTableFields(const std::shared_ptr<Expression> &expression, std::vector<std::pair<std::string, std::string>> &candidates, Wanted wanted) {
        if (const auto table = AsLiteral<TableLiteralNode>(expression))
            for (const auto &entry : table->expressions)
                if (const auto field = NodeCast<BinaryExpressionNode>(entry); field && field->op == "=")
                    if (const auto key = NodeCast<IdentifierExpressionNode>(field->left); key && key->identifier)
                        if (const auto value = NodeCast<IdentifierExpressionNode>(ScopeAwareRenamer::Held(field->right));
                            value && value->identifier && wanted(value->identifier->name) && ScopeAwareRenamer::IsBareIdentifier(key->identifier->name) &&
                            !key->identifier->name.starts_with("__"))
                            candidates.emplace_back(value->identifier->name, ScopeAwareRenamer::LowerFirst(key->identifier->name));
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectTableFields(child, candidates, wanted); });
    }

    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates, Wanted wanted) {
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expression) { CollectTableFields(expression, candidates, wanted); });
        auto asn = NodeCast<AssignmentStatementNode>(stmt);
        if (!asn) {
            ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &inner : body)
                    CollectCandidate(inner, candidates, wanted);
            });
            return;
        }
        auto rhs = NodeCast<IdentifierExpressionNode>(ScopeAwareRenamer::Held(asn->right));
        if (!rhs || !rhs->identifier || !wanted(rhs->identifier->name))
            return;
        const std::string key = FieldKey(asn->left);
        // a metamethod's name says nothing of what serves it
        if (key.empty() || key.starts_with("__"))
            return;
        candidates.emplace_back(rhs->identifier->name, ScopeAwareRenamer::LowerFirst(key));
    }
};
