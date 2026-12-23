// Names auto-generated locals from fields they feed.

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
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &s : scope)
            CollectCandidate(s, candidates);
        // stored in fields of different names, a local is none of them
        std::unordered_map<std::string, const std::string *> leaves;
        std::unordered_set<std::string> several;
        for (const auto &[name, leaf] : candidates)
            if (const auto [known, fresh] = leaves.try_emplace(name, &leaf); !fresh && *known->second != leaf)
                several.insert(name);
        std::erase_if(candidates, [&](const auto &candidate) { return several.contains(candidate.first); });
        return candidates;
    }

  private:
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

    static std::string FieldOwner(const std::shared_ptr<Expression> &lhs) {
        std::shared_ptr<Expression> owner;
        if (auto mem = NodeCast<MemberExpressionNode>(lhs))
            owner = mem->table;
        else if (auto idx = NodeCast<IndexExpressionNode>(lhs))
            owner = idx->left;
        auto id = NodeCast<IdentifierExpressionNode>(owner);
        return id && id->identifier ? id->identifier->name : "";
    }

    // `{ key = v3 }`: a constructor field names the local it stores
    static void CollectTableFields(const std::shared_ptr<Expression> &expression, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (const auto table = AsLiteral<TableLiteralNode>(expression))
            for (const auto &entry : table->expressions)
                if (const auto field = NodeCast<BinaryExpressionNode>(entry); field && field->op == "=")
                    if (const auto key = NodeCast<IdentifierExpressionNode>(field->left); key && key->identifier)
                        if (const auto value = NodeCast<IdentifierExpressionNode>(field->right);
                            value && value->identifier && ScopeAwareRenamer::IsAutoName(value->identifier->name) &&
                            ScopeAwareRenamer::IsBareIdentifier(key->identifier->name))
                            candidates.emplace_back(value->identifier->name, ScopeAwareRenamer::LowerFirst(key->identifier->name));
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectTableFields(child, candidates); });
    }

    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expression) { CollectTableFields(expression, candidates); });
        auto asn = NodeCast<AssignmentStatementNode>(stmt);
        if (!asn) {
            ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &inner : body)
                    CollectCandidate(inner, candidates);
            });
            return;
        }
        auto rhs = NodeCast<IdentifierExpressionNode>(asn->right);
        if (!rhs || !rhs->identifier || !ScopeAwareRenamer::IsAutoName(rhs->identifier->name))
            return;
        const std::string key = FieldKey(asn->left);
        if (key.empty() || (key == "__index" && FieldOwner(asn->left) == rhs->identifier->name))
            return;
        candidates.emplace_back(rhs->identifier->name, ScopeAwareRenamer::LowerFirst(key));
    }
};
