// Names getter results from the property after a Get prefix.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class GetterRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &s : scope)
            CollectCandidate(s, candidates);
        return candidates;
    }

  private:
    // `Get<Upper>rest` / `get<Upper>rest` -> `<lower>rest`; "" if not a getter.
    static std::string GetterLeaf(const std::string &method) {
        if (method.size() <= 3)
            return "";
        const bool getPrefix = method.compare(0, 3, "Get") == 0 || method.compare(0, 3, "get") == 0;
        if (!getPrefix || !std::isupper(static_cast<unsigned char>(method[3])))
            return "";
        std::string rest = method.substr(3);
        rest[0] = static_cast<char>(std::tolower(static_cast<unsigned char>(rest[0])));
        return rest;
    }

    // Method name of a `obj:Method()` namecall.
    static std::string NameCallMethod(const std::shared_ptr<NameCallExpressionNode> &nc) {
        if (auto id = NodeCast<IdentifierExpressionNode>(nc->callWhat); id && id->identifier)
            return id->identifier->name;
        return "";
    }

    // Callee name of a `obj.Method()` / `Method()` plain call.
    static std::string CallMethod(const std::shared_ptr<CallExpressionNode> &call) {
        if (auto mem = NodeCast<MemberExpressionNode>(call->callee)) {
            if (auto key = AsLiteral<StringLiteralNode>(mem->key))
                return key->value;
        }
        if (auto id = NodeCast<IdentifierExpressionNode>(call->callee); id && id->identifier)
            return id->identifier->name;
        return "";
    }

    // From a getter call expression, return its leaf name (or "").
    static std::string CallExprLeaf(const std::shared_ptr<Expression> &expr) {
        if (auto nc = NodeCast<NameCallExpressionNode>(expr))
            return GetterLeaf(NameCallMethod(nc));
        if (auto call = NodeCast<CallExpressionNode>(expr))
            return GetterLeaf(CallMethod(call));
        return "";
    }

    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!stmt)
            return;
        // `local v = obj:GetX()` / `local v = obj.GetX()` as ExpressionStatement.
        if (auto es = NodeCast<ExpressionStatementNode>(stmt)) {
            if (auto nc = NodeCast<NameCallExpressionNode>(es->expression); nc && nc->bIsLocalDeclaration && nc->rets.size() == 1) {
                if (const std::string leaf = GetterLeaf(NameCallMethod(nc)); !leaf.empty())
                    if (auto rid = NodeCast<IdentifierExpressionNode>(nc->rets[0]); rid && rid->identifier)
                        candidates.emplace_back(rid->identifier->name, leaf);
            } else if (auto call = NodeCast<CallExpressionNode>(es->expression); call && call->bIsLocalDeclaration && call->rets.size() == 1) {
                if (const std::string leaf = GetterLeaf(CallMethod(call)); !leaf.empty())
                    if (auto rid = NodeCast<IdentifierExpressionNode>(call->rets[0]); rid && rid->identifier)
                        candidates.emplace_back(rid->identifier->name, leaf);
            }
            return;
        }
        // `local v = obj:GetX()` as a VariableDeclaration.
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            if (auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier)
                if (const std::string leaf = CallExprLeaf(decl->value); !leaf.empty())
                    candidates.emplace_back(id->identifier->name, leaf);
            return;
        }
        // split form: `v = obj:GetX()`.
        if (auto asn = NodeCast<AssignmentStatementNode>(stmt)) {
            if (auto lid = NodeCast<IdentifierExpressionNode>(asn->left); lid && lid->identifier)
                if (const std::string leaf = CallExprLeaf(asn->right); !leaf.empty())
                    candidates.emplace_back(lid->identifier->name, leaf);
            return;
        }
    }
};
