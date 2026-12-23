//
// Created by Dottik on 23/9/2026.
//

// Names `x:GetService("Name")` and `require(x:WaitForChild("Name"))` results after the child they look up,
// and instances looked up by name or class camelCase (`name`).

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <memory>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

class ChildLookupRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        std::unordered_set<std::string> loaders{"require"};
        ScopeAwareRenamer::ForEachValue(scope, [&](const std::string &name, const std::shared_ptr<Expression> &value, bool) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(value); id && id->identifier && id->identifier->name == "require")
                loaders.insert(name);
        });
        return ScopeAwareRenamer::FromValues(scope, [&](const std::shared_ptr<Expression> &value) { return ChildName(value, loaders); });
    }

    // the child a lookup asks for by name or class, a service as it is spelled
    static std::string ChildName(const std::shared_ptr<Expression> &value) {
        static const std::unordered_set<std::string_view> kLookups = {
            "FindFirstChild",
            "WaitForChild",
            "FindFirstChildOfClass",
            "FindFirstChildWhichIsA",
            "FindFirstAncestor",
            "FindFirstAncestorOfClass",
            "FindFirstAncestorWhichIsA",
            "FindFirstDescendant",
        };
        const auto call = NodeCast<NameCallExpressionNode>(value);
        const auto method = call ? NodeCast<IdentifierExpressionNode>(call->callWhat) : nullptr;
        const auto sought = call && !call->arguments.empty() ? AsLiteral<StringLiteralNode>(call->arguments[0]) : nullptr;
        if (!method || !method->identifier || !sought)
            return "";
        if (method->identifier->name == "GetService")
            return ScopeAwareRenamer::IsBareIdentifier(sought->value) ? sought->value : "";
        // instance names may hold spaces or punctuation
        const std::string name = kLookups.contains(method->identifier->name) ? ScopeAwareRenamer::CamelCase(sought->value) : "";
        return ScopeAwareRenamer::IsBareIdentifier(name) ? name : "";
    }

    // the child a `require` of a lookup loads, as it is spelled
    static std::string ModuleName(const std::shared_ptr<Expression> &value, const std::unordered_set<std::string> &loaders = {"require"}) {
        const auto call = NodeCast<CallExpressionNode>(value);
        const auto callee = call ? NodeCast<IdentifierExpressionNode>(call->callee) : nullptr;
        if (!callee || !callee->identifier || !loaders.contains(callee->identifier->name) || call->arguments.size() != 1 ||
            ChildName(call->arguments[0]).empty())
            return "";
        const std::string child = AsLiteral<StringLiteralNode>(NodeCast<NameCallExpressionNode>(call->arguments[0])->arguments[0])->value;
        return ScopeAwareRenamer::IsBareIdentifier(child) ? child : "";
    }

  private:
    static std::string ChildName(const std::shared_ptr<Expression> &value, const std::unordered_set<std::string> &loaders) {
        const std::string child = ChildName(value);
        return child.empty() ? ModuleName(value, loaders) : child;
    }
};
