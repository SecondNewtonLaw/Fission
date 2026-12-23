// Names GetAttribute results and SetAttribute values from their attribute key.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

class AttributeRenamer {
  public:
    // the value written by `:SetAttribute("X", arg)` may be a parameter
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect, /*includeParams=*/true); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        // Reading an attribute is the authoritative use of its name, so `:GetAttribute("Damage")`
        // claims `damage` ahead of `:SetAttribute("Damage", v)` (which writes a computed value into
        // it). Collect the two kinds apart, then drop any set-value claim whose leaf a get already
        // owns; otherwise the two would collide on the same name and the engine would refuse both.
        std::vector<std::pair<std::string, std::string>> getCandidates = ScopeAwareRenamer::FromValues(scope, GetAttributeLeaf), setCandidates;
        for (const auto &s : scope)
            CollectSet(s, setCandidates);

        std::unordered_set<std::string> getLeaves;
        for (const auto &[var, leaf] : getCandidates)
            getLeaves.insert(leaf);

        std::vector<std::pair<std::string, std::string>> candidates = std::move(getCandidates);
        for (auto &c : setCandidates)
            if (!getLeaves.contains(c.second))
                candidates.push_back(std::move(c));
        return candidates;
    }

  private:
    // Method name of a `obj:Method(...)` namecall.
    static std::string NameCallMethod(const std::shared_ptr<NameCallExpressionNode> &nc) {
        if (auto id = NodeCast<IdentifierExpressionNode>(nc->callWhat); id && id->identifier)
            return id->identifier->name;
        return "";
    }

    // A string-literal argument (`"Damage"`, `"Max HP"`) folded to the local name to use (`damage`,
    // `maxHp`), or "" if it is not a string literal or the folded form is not a legal bare identifier
    // (e.g. leading digit, or punctuation the space-fold does not remove).
    static std::string AttrLeaf(const std::shared_ptr<Expression> &arg) {
        auto s = AsLiteral<StringLiteralNode>(arg);
        if (!s)
            return "";
        const std::string leaf = ScopeAwareRenamer::CamelCase(s->value);
        return ScopeAwareRenamer::IsBareIdentifier(leaf) ? leaf : "";
    }

    // If `expr` is `obj:GetAttribute("Name")`, return the leaf name; else "".
    static std::string GetAttributeLeaf(const std::shared_ptr<Expression> &expr) {
        auto nc = NodeCast<NameCallExpressionNode>(expr);
        if (!nc || NameCallMethod(nc) != "GetAttribute" || nc->arguments.empty())
            return "";
        return AttrLeaf(nc->arguments[0]);
    }

    // The identifier name of an expression, if it is a plain identifier read; else "".
    static std::string IdentifierName(const std::shared_ptr<Expression> &e) {
        if (auto id = NodeCast<IdentifierExpressionNode>(e); id && id->identifier)
            return id->identifier->name;
        return "";
    }

    // `obj:SetAttribute("X", v)`
    static void CollectSet(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!stmt)
            return;
        if (const auto es = NodeCast<ExpressionStatementNode>(stmt)) {
            const auto call = NodeCast<NameCallExpressionNode>(es->expression);
            if (!call || NameCallMethod(call) != "SetAttribute" || call->arguments.size() < 2)
                return;
            const std::string leaf = AttrLeaf(call->arguments[0]), value = IdentifierName(call->arguments[1]);
            if (!leaf.empty() && !value.empty())
                candidates.emplace_back(value, leaf);
            return;
        }
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                CollectSet(inner, candidates);
        });
    }
};
