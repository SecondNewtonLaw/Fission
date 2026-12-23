// Names path-based require results from their module leaf.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <memory>
#include <string>
#include <utility>
#include <vector>

class RequireRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        return ScopeAwareRenamer::FromValues(scope, ModuleName);
    }

    // The last part of the path a `require` loads: `script.Parent.Foo`, "./Bots/Foo", "modules/Foo.luau".
    static std::string ModuleName(const std::shared_ptr<Expression> &value) {
        const auto call = NodeCast<CallExpressionNode>(value);
        if (!call || !IsRequireCallee(call->callee) || call->arguments.size() != 1)
            return "";
        const auto literal = AsLiteral<StringLiteralNode>(call->arguments[0]);
        return literal ? StringPathLeaf(literal->value) : LeafName(call->arguments[0]);
    }

  private:
    static std::string LeafName(const std::shared_ptr<Expression> &pathExpr) {
        if (auto mem = NodeCast<MemberExpressionNode>(pathExpr)) {
            if (auto key = AsLiteral<StringLiteralNode>(mem->key))
                return key->value;
        }
        if (auto idx = NodeCast<IndexExpressionNode>(pathExpr)) {
            if (auto key = AsLiteral<StringLiteralNode>(idx->right))
                return key->value;
        }
        return "";
    }

    static bool IsRequireCallee(const std::shared_ptr<Expression> &callee) {
        auto id = NodeCast<IdentifierExpressionNode>(callee);
        return id && id->identifier && (id->identifier->name == "require" || id->identifier->name == "import");
    }

    // Last path component of a module string ("modules/RemoteSpy" -> "RemoteSpy").
    static std::string StringPathLeaf(const std::string &path) {
        std::string value = path;
        for (const std::string_view extension : {".luau", ".lua"}) {
            if (value.size() > extension.size() && value.compare(value.size() - extension.size(), extension.size(), extension) == 0) {
                value.resize(value.size() - extension.size());
                break;
            }
        }
        const auto separator = value.find_last_of("/\\.");
        if (separator != std::string::npos)
            value = value.substr(separator + 1);
        return ScopeAwareRenamer::IsBareIdentifier(value) ? value : std::string{};
    }
};
