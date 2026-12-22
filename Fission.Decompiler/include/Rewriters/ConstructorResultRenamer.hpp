// Names constructor results from the constructed type or Instance class string.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class ConstructorResultRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &s : scope)
            CollectCandidate(s, candidates);
        return candidates;
    }

  private:
    static bool IsCapitalized(const std::string &s) { return !s.empty() && std::isupper(static_cast<unsigned char>(s[0])); }

    // `new`, or a `from<Upper>...` factory (`fromRGB`, `fromMatrix`, ...).
    static bool IsConstructorMethod(const std::string &m) {
        if (m == "new")
            return true;
        return m.size() > 4 && m.compare(0, 4, "from") == 0 && std::isupper(static_cast<unsigned char>(m[4]));
    }

    // String key of a `a.b` member access (`mem->key` is a StringLiteralNode).
    static std::string MemberName(const std::shared_ptr<MemberExpressionNode> &mem) {
        if (auto key = AsLiteral<StringLiteralNode>(mem->key))
            return key->value;
        return "";
    }

    // From a `<Type>.new(...)` / `<Type>.from*(...)` call, return the local name to use (or "").
    static std::string ConstructorLeaf(const std::shared_ptr<Expression> &expr) {
        auto call = NodeCast<CallExpressionNode>(expr);
        if (!call)
            return "";
        auto mem = NodeCast<MemberExpressionNode>(call->callee);
        if (!mem)
            return "";
        auto base = NodeCast<IdentifierExpressionNode>(mem->table);
        if (!base || !base->identifier)
            return "";
        const std::string &type = base->identifier->name;
        const std::string method = MemberName(mem);
        if (!IsCapitalized(type) || !IsConstructorMethod(method))
            return "";

        // `Instance.new("Class")`: the class string is the real type.
        if (type == "Instance" && method == "new" && !call->arguments.empty())
            if (auto s = AsLiteral<StringLiteralNode>(call->arguments[0]); s && ScopeAwareRenamer::IsBareIdentifier(s->value))
                return ScopeAwareRenamer::LowerFirst(s->value);

        // `random` is a global.
        if (type == "Random")
            return "rng";
        return ScopeAwareRenamer::LowerFirst(type);
    }

    static void CollectCandidate(const std::shared_ptr<Statement> &stmt, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!stmt)
            return;
        // `local v = Type.new(...)` as a VariableDeclaration (value is the call).
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            if (auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier && ScopeAwareRenamer::IsAutoName(id->identifier->name))
                if (const std::string leaf = ConstructorLeaf(decl->value); !leaf.empty())
                    candidates.emplace_back(id->identifier->name, leaf);
            return;
        }
        // `local v = Type.new(...)` rendered as a call-with-return ExpressionStatement.
        if (auto es = NodeCast<ExpressionStatementNode>(stmt)) {
            if (auto call = NodeCast<CallExpressionNode>(es->expression); call && call->bIsLocalDeclaration && call->rets.size() == 1)
                if (auto rid = NodeCast<IdentifierExpressionNode>(call->rets[0]); rid && rid->identifier && ScopeAwareRenamer::IsAutoName(rid->identifier->name))
                    if (const std::string leaf = ConstructorLeaf(es->expression); !leaf.empty())
                        candidates.emplace_back(rid->identifier->name, leaf);
            return;
        }
        // split form: `v = Type.new(...)`.
        if (auto asn = NodeCast<AssignmentStatementNode>(stmt)) {
            if (auto lid = NodeCast<IdentifierExpressionNode>(asn->left); lid && lid->identifier && ScopeAwareRenamer::IsAutoName(lid->identifier->name))
                if (const std::string leaf = ConstructorLeaf(asn->right); !leaf.empty())
                    candidates.emplace_back(lid->identifier->name, leaf);
            return;
        }
    }
};
