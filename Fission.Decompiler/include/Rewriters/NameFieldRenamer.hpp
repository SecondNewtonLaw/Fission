// Names an Instance-constructor result after the `v.Name = "..."` assignment that follows it.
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
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ScopeAwareRenamer::Run(statements, [](const std::vector<std::shared_ptr<Statement>> &scope) {
            std::vector<std::pair<std::string, std::string>> candidates;
            for (const auto &statement : scope)
                CollectCandidates(statement, candidates);
            return candidates;
        });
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

    static void CollectCandidates(const std::shared_ptr<Statement> &statement, std::vector<std::pair<std::string, std::string>> &candidates) {
        if (!statement)
            return;
        if (const auto assignment = std::dynamic_pointer_cast<AssignmentStatementNode>(statement)) {
            const auto member = std::dynamic_pointer_cast<MemberExpressionNode>(assignment->left);
            const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            const auto table = member ? std::dynamic_pointer_cast<IdentifierExpressionNode>(member->table) : nullptr;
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
