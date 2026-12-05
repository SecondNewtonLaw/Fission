// Names path-based require results from their module leaf.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class RequireRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ScopeAwareRenamer::Run(statements, [](const std::vector<std::shared_ptr<Statement>> &scope) {
            std::vector<std::pair<std::string, std::string>> candidates;
            for (const auto &s : scope)
                CollectCandidate(s, candidates);
            return candidates;
        });
    }

  private:
    static bool IsGeneratedName(const std::string &name) {
        if (name.size() > 8 && name.rfind("captured", 0) == 0 && std::isdigit(static_cast<unsigned char>(name[8])))
            return true;
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        return true;
    }

    static std::string LeafName(const std::shared_ptr<Expression> &pathExpr) {
        if (auto mem = std::dynamic_pointer_cast<MemberExpressionNode>(pathExpr)) {
            if (auto key = AsLiteral<StringLiteralNode>(mem->key))
                return key->value;
        }
        if (auto idx = std::dynamic_pointer_cast<IndexExpressionNode>(pathExpr)) {
            if (auto key = AsLiteral<StringLiteralNode>(idx->right))
                return key->value;
        }
        return "";
    }

    static bool IsRequireCallee(const std::shared_ptr<Expression> &callee) {
        auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(callee);
        return id && id->identifier && (id->identifier->name == "require" || id->identifier->name == "import");
    }

    static bool IsImportCallee(const std::shared_ptr<Expression> &callee) {
        auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(callee);
        return id && id->identifier && id->identifier->name == "import";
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

    static std::string StringImportLeaf(const std::shared_ptr<CallExpressionNode> &call) {
        if (!call || !IsImportCallee(call->callee) || call->arguments.size() != 1)
            return "";
        if (const auto literal = AsLiteral<StringLiteralNode>(call->arguments[0]))
            return StringPathLeaf(literal->value);
        return "";
    }

    // The single `require(<path>)` arg must be a path (member/index chain), not a string literal.
    static std::string PathRequireLeaf(const std::shared_ptr<CallExpressionNode> &call) {
        if (!call || !IsRequireCallee(call->callee) || call->arguments.size() != 1)
            return "";
        return LeafName(call->arguments[0]);
    }

    static void Propose(
        const std::shared_ptr<Expression> &target, const std::shared_ptr<CallExpressionNode> &call, std::vector<std::pair<std::string, std::string>> &candidates
    ) {
        const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(target);
        if (!identifier || !identifier->identifier)
            return;
        if (const std::string leaf = PathRequireLeaf(call); !leaf.empty()) {
            candidates.emplace_back(identifier->identifier->name, leaf);
            return;
        }
        if (const std::string leaf = StringImportLeaf(call); !leaf.empty() && IsGeneratedName(identifier->identifier->name))
            candidates.emplace_back(identifier->identifier->name, leaf);
    }

    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!stmt)
            return;
        if (auto es = std::dynamic_pointer_cast<ExpressionStatementNode>(stmt)) {
            if (auto call = std::dynamic_pointer_cast<CallExpressionNode>(es->expression); call && call->bIsLocalDeclaration && call->rets.size() == 1)
                Propose(call->rets[0], call, candidates);
            return;
        }
        if (auto decl = std::dynamic_pointer_cast<VariableDeclarationNode>(stmt)) {
            if (auto call = std::dynamic_pointer_cast<CallExpressionNode>(decl->value))
                Propose(decl->identifier, call, candidates);
            return;
        }
        if (auto asn = std::dynamic_pointer_cast<AssignmentStatementNode>(stmt)) {
            if (auto call = std::dynamic_pointer_cast<CallExpressionNode>(asn->right))
                Propose(asn->left, call, candidates);
            return;
        }
    }
};
