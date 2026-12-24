// Gives typed `argN` parameters a conventional name (boolean -> flag, number -> value, ...).
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cctype>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

class ParameterRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        auto map = ScopeAwareRenamer::Resolve(statements);
        std::unordered_set<const FunctionDeclarationNode *> finallyCallbacks;
        for (const auto &statement : statements)
            CollectFinallyCallbacks(statement, finallyCallbacks);
        for (uint32_t function = 1; function < map.Functions().size(); ++function)
            RenameParameters(map, function, finallyCallbacks.contains(map.Functions()[function].node));
    }

    // `coroutine.finally(co, callback)`: the callback runs as `callback(status, ...)` once `co` finishes, errors or closes.
    static bool IsCoroutineFinally(const std::shared_ptr<Expression> &callee) {
        const auto member = NodeCast<MemberExpressionNode>(callee);
        if (!member || !IsNamed(member->table, "coroutine"))
            return false;
        if (const auto key = AsLiteral<StringLiteralNode>(member->key))
            return key->value == "finally";
        return IsNamed(member->key, "finally");
    }

  private:
    static std::string TypeName(const std::shared_ptr<Expression> &type) {
        const auto *identifier = NodeAs<IdentifierExpressionNode>(type);
        std::string name = identifier && identifier->identifier ? identifier->identifier->name : std::string{};
        if (name.ends_with('?'))
            name.pop_back();
        return name;
    }

    static std::vector<std::string> PreferredNames(const std::string &type) {
        if (type == "boolean")
            return {"flag"};
        if (type == "number")
            return {"value"};
        if (type == "string")
            return {"text"};
        if (type == "table")
            return {"data"};
        if (type == "thread")
            return {"co", "thread"};
        if (type == "any")
            return {"value"};
        return {};
    }

    static bool IsNamed(const std::shared_ptr<Expression> &expression, const std::string &name) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->name == name;
    }

    static void RenameParameters(Fission::ScopeMap &map, uint32_t function, bool finallyCallback) {
        const auto &node = *map.Functions()[function].node;
        if (!node.lpFunctionBody)
            return;
        struct Generated {
            int32_t index;
            uint32_t binding;
            std::string type;
        };
        std::vector<Generated> parameters;
        for (const auto &[index, argument] : node.argumentsNames) {
            const uint32_t binding = argument ? map.Of(argument->argumentName) : Fission::ScopeMap::kNone;
            if (binding == Fission::ScopeMap::kNone || !ScopeAwareRenamer::IsGeneratedArgument(map.Bindings()[binding].name))
                continue;
            parameters.push_back({index, binding, argument->type ? TypeName(*argument->type) : std::string{}});
        }
        if (parameters.empty())
            return;
        std::ranges::sort(parameters, {}, &Generated::index);
        const Fission::ScopeMap::Span whole{map.Functions()[function].begin, map.Functions()[function].end};
        for (const auto &parameter : parameters) {
            const auto name = [&](const std::string &wanted) { return !map.Spells(wanted, whole) && map.Rename(parameter.binding, wanted); };
            const std::vector<std::string> leaves =
                parameter.index == 0 && finallyCallback ? std::vector<std::string>{"status"} : PreferredNames(parameter.type);
            bool named = map.Bindings()[parameter.binding].uncertain || leaves.empty() || std::ranges::any_of(leaves, name);
            for (size_t suffix = 2; !named && suffix < 1000; ++suffix)
                named = name(leaves.front() + std::to_string(suffix));
        }
    }

    static void CollectFinallyCallbacks(const std::shared_ptr<Statement> &statement, std::unordered_set<const FunctionDeclarationNode *> &out) {
        ScopeAwareRenamer::ForEachPart(
            statement, [&](const std::shared_ptr<Statement> &inner) { CollectFinallyCallbacks(inner, out); },
            [&](const std::shared_ptr<Expression> &expression) { CollectFinallyCallbacksIn(expression, out); }
        );
    }

    static void CollectFinallyCallbacksIn(const std::shared_ptr<Expression> &expression, std::unordered_set<const FunctionDeclarationNode *> &out) {
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            CollectFinallyCallbacks(function->lpFunctionBody, out);
            return;
        }
        if (const auto *call = NodeAs<CallExpressionNode>(expression); call && call->arguments.size() >= 2 && IsCoroutineFinally(call->callee))
            if (const auto *callback = NodeAs<FunctionDeclarationNode>(call->arguments[1]))
                out.insert(callback);
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectFinallyCallbacksIn(child, out); });
    }
};
