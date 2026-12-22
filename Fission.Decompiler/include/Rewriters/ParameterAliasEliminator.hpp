// Removes a local that is only another name for a parameter, or for a local of its block, that never changes while it lives.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <cstdint>
#include <memory>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>

class ParameterAliasEliminator : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        using ScopeMap = Fission::ScopeMap;
        const ScopeMap map{statements};
        const auto &bindings = map.Bindings();
        // per alias, the expression that names what it stands for
        boost::unordered_flat_map<uint32_t, std::shared_ptr<Expression>> originals;
        m_dropped.clear();
        for (uint32_t alias = 0; alias < bindings.size(); ++alias) {
            Fission::CheckDecompileDeadline();
            const auto &variable = bindings[alias];
            const auto *declaration = DeclarationOf(variable);
            if (!declaration || declaration->bRetain || !declaration->extraValues.empty() || variable.writes != 0 || !map.IsPrivate(alias))
                continue;
            auto original = declaration->value;
            if (const auto earlier = originals.find(map.Of(original)); earlier != originals.end())
                original = earlier->second;
            const uint32_t source = map.Of(original);
            if (source == ScopeMap::kNone || original->nodeKind != ASTNodeKind::IdentifierExpression)
                continue;
            const auto &from = bindings[source];
            const bool parameter = from.kind == ScopeMap::BindingKind::Parameter && from.function == variable.function;
            if (!parameter && (from.end != variable.end || !DeclarationOf(from)))
                continue;
            if (map.ChangedByCall(source, variable.function) || map.WrittenIn(source, {variable.begin, variable.end}))
                continue;
            bool replaceable = true;
            map.ForEachIn(alias, {variable.begin, variable.end}, [&](const ScopeMap::Occurrence &use) {
                if (use.access == ScopeMap::Access::Read)
                    replaceable = replaceable && use.node && use.node->nodeKind == ASTNodeKind::IdentifierExpression && map.MeansTheSameAt(original, use.at);
            });
            if (!replaceable)
                continue;
            originals.emplace(alias, original);
            m_dropped.insert(declaration);
        }
        if (originals.empty())
            return;
        for (const auto &[alias, original] : originals)
            for (const uint32_t use : bindings[alias].occurrences)
                if (const auto &read = map.Occurrences()[use]; read.access == ScopeMap::Access::Read)
                    static_cast<IdentifierExpressionNode *>(read.node)->identifier = static_cast<IdentifierExpressionNode *>(original.get())->identifier;
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        std::erase_if(stmts, [&](const std::shared_ptr<Statement> &statement) { return m_dropped.contains(statement.get()); });
    }

  private:
    boost::unordered_flat_set<const Statement *> m_dropped;

    // `local name`, with a value or without
    static const VariableDeclarationNode *DeclarationOf(const Fission::ScopeMap::Binding &variable) {
        if (variable.kind != Fission::ScopeMap::BindingKind::Local || !variable.declaration ||
            variable.declaration->nodeKind != ASTNodeKind::VariableDeclaration)
            return nullptr;
        const auto *declaration = static_cast<const VariableDeclarationNode *>(variable.declaration);
        return declaration->bExported || declaration->bDroppedStore || !declaration->extraIdentifiers.empty() ? nullptr : declaration;
    }
};
