// Names a value after the name it is given: `v.Name = "..."`, `:setName("...")`.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class NameFieldRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &statement : scope)
            CollectCandidates(statement, candidates);
        const auto named = ScopeAwareRenamer::FromValues(scope, SetName);
        candidates.insert(candidates.end(), named.begin(), named.end());
        return candidates;
    }

  private:
    static bool IsAutoName(const std::string &name) {
        if (name.size() > 8 && name.rfind("captured", 0) == 0 && std::isdigit(static_cast<unsigned char>(name[8])))
            return true;
        return name.size() >= 2 && name[0] == 'v' && std::isdigit(static_cast<unsigned char>(name[1]));
    }

    static std::string LowerFirst(std::string name) {
        if (!name.empty())
            name[0] = static_cast<char>(std::tolower(static_cast<unsigned char>(name[0])));
        return name;
    }

    // `Make():setName("Item"):other()`
    static std::string SetName(const std::shared_ptr<Expression> &value) {
        for (auto call = NodeCast<NameCallExpressionNode>(value); call; call = NodeCast<NameCallExpressionNode>(call->calledOn)) {
            const auto method = NodeCast<IdentifierExpressionNode>(call->callWhat);
            const auto name = call->arguments.size() == 1 ? AsLiteral<StringLiteralNode>(call->arguments[0]) : nullptr;
            if (name && method && method->identifier && (method->identifier->name == "setName" || method->identifier->name == "SetName"))
                return ScopeAwareRenamer::IsBareIdentifier(name->value) ? LowerFirst(name->value) : "";
        }
        return "";
    }

    static void CollectCandidates(const std::shared_ptr<Statement> &statement, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!statement)
            return;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            const auto member = NodeCast<MemberExpressionNode>(assignment->left);
            const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            const auto table = member ? NodeCast<IdentifierExpressionNode>(member->table) : nullptr;
            const auto value = AsLiteral<StringLiteralNode>(assignment->right);
            if (key && key->value == "Name" && table && table->identifier && value && ScopeAwareRenamer::IsBareIdentifier(value->value))
                if (IsAutoName(table->identifier->name))
                    candidates.emplace_back(table->identifier->name, LowerFirst(value->value));
            return;
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                CollectCandidates(child, candidates);
        });
    }
};
