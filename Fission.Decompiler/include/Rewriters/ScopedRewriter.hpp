//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>

namespace Fission {

// Calls `visit(name)` for each name a statement binds in the block around it.
template <typename Visit> void ForEachDeclaredName(const std::shared_ptr<Statement> &statement, Visit &&visit) {
    if (!statement)
        return;
    const auto declare = [&](const std::shared_ptr<Expression> &target) {
        if (const auto *name = NodeAs<IdentifierExpressionNode>(target); name && name->identifier)
            visit(name->identifier->name);
    };
    const auto results = [&](const auto &call) {
        if (call.bIsLocalDeclaration)
            for (const auto &result : call.rets)
                declare(result);
    };
    switch (statement->nodeKind) {
    case ASTNodeKind::ExpressionStatement: {
        const std::shared_ptr<Statement> inner = static_cast<const ExpressionStatementNode *>(statement.get())->expression;
        ForEachDeclaredName(inner, visit);
        return;
    }
    case ASTNodeKind::VariableDeclaration: {
        const auto *declaration = static_cast<const VariableDeclarationNode *>(statement.get());
        declare(declaration->identifier);
        for (const auto &extra : declaration->extraIdentifiers)
            declare(extra);
        return;
    }
    case ASTNodeKind::CallExpression:
        results(*static_cast<const CallExpressionNode *>(statement.get()));
        return;
    case ASTNodeKind::MethodCallExpression:
        results(*static_cast<const NameCallExpressionNode *>(statement.get()));
        return;
    case ASTNodeKind::FunctionDeclarationNode: {
        const auto *function = static_cast<const FunctionDeclarationNode *>(statement.get());
        if ((function->bIsLocalDeclaration || function->bExported) && !function->bAnonymousInline && !function->functionName.empty() &&
            function->functionName.find_first_of(".:") == std::string::npos)
            visit(function->functionName);
        return;
    }
    case ASTNodeKind::ClassDeclaration: {
        const auto *declaration = static_cast<const ClassDeclarationNode *>(statement.get());
        if (declaration->bLocal || declaration->bExported)
            visit(declaration->className);
        return;
    }
    case ASTNodeKind::BlockStatement: {
        const auto *block = static_cast<const BlockStatementNode *>(statement.get());
        if (!block->bEmitAsDoBlock)
            for (const auto &inner : block->body)
                ForEachDeclaredName(inner, visit);
        return;
    }
    default:
        return;
    }
}

inline bool DeclaresName(const std::shared_ptr<Statement> &statement, const std::string &name) {
    bool declares = false;
    ForEachDeclaredName(statement, [&](const std::string &declared) { declares |= declared == name; });
    return declares;
}

// The one value a statement gives one variable; a call's is a copy fit to stand in an expression.
struct VariableStore {
    std::shared_ptr<Expression> target, value;
    // it makes the variable
    bool declares = false;
    // from a call that is a statement
    bool call = false;
    // moved from the temporary a call left its result in
    bool fromCallTemp = false;
};

inline std::optional<VariableStore> AsVariableStore(const std::shared_ptr<Statement> &statement) {
    const auto named = [](VariableStore store) -> std::optional<VariableStore> {
        const auto *target = NodeAs<IdentifierExpressionNode>(store.target);
        return target && target->identifier && !target->identifier->bIsGlobal && store.value ? std::optional{std::move(store)} : std::nullopt;
    };
    if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement)) {
        if (!assignment->extraLeft.empty() || !assignment->extraRight.empty())
            return std::nullopt;
        return named({assignment->left, assignment->right, false, false, assignment->bFromCallTemp});
    }
    if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
        if (!declaration->extraIdentifiers.empty() || !declaration->extraValues.empty() || declaration->bExported)
            return std::nullopt;
        return named({declaration->identifier, declaration->value, true});
    }
    const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
    const auto call = wrapped ? wrapped->expression : AsExpression(statement);
    const auto result = [&](const auto &node) -> std::optional<VariableStore> {
        return node.rets.size() == 1 ? named({node.rets.front(), WithoutResults(call), node.bIsLocalDeclaration, true}) : std::nullopt;
    };
    if (const auto *function = NodeAs<CallExpressionNode>(call))
        return function->bSpreadsVarArgs ? std::nullopt : result(*function);
    if (const auto *method = NodeAs<NameCallExpressionNode>(call))
        return result(*method);
    return std::nullopt;
}

// A rewriter that knows what each name means. The map is of the tree as the pass found it: a rewrite may drop code, or move it to where
// it means the same, and must keep the nodes of the names it moves.
class ScopedRewriter : public ASTRewriter {
  public:
    // `declared`: every local has its declaration. Until then a name spells one variable all through a function.
    explicit ScopedRewriter(bool declared = true) : m_declared(declared) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_scopes.emplace(statements);
        m_root = &statements;
        if (!m_declared)
            CollectOutsideNames();
        ASTRewriter::Run(statements);
        m_model.reset();
        m_scopes.reset();
        m_outside.clear();
    }

  protected:
    const ScopeMap &Scopes() const { return *m_scopes; }

    // The effects of code in the function being rewritten.
    const EffectModel &Model() {
        const uint32_t function = m_functionStack.empty() ? 0 : m_scopes->FunctionOf(m_functionStack.back()).value_or(ScopeMap::kNone);
        if (!m_model || function != m_modelOf)
            m_model.emplace(*m_scopes, function);
        m_modelOf = function;
        return *m_model;
    }

    bool IsFunctionBody(const std::vector<std::shared_ptr<Statement>> &statements) const {
        return &statements == (m_functionStack.empty() ? m_root : &m_functionStack.back()->lpFunctionBody->body);
    }

    static const std::string *LocalName(const std::shared_ptr<Expression> &expression) {
        const auto *name = NodeAs<IdentifierExpressionNode>(expression);
        return name && name->identifier && !name->identifier->bIsGlobal ? &name->identifier->name : nullptr;
    }

    bool SameVariable(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) const {
        const auto *left = LocalName(a), *right = LocalName(b);
        if (!left || !right || *left != *right)
            return false;
        const uint32_t binding = m_scopes->Of(a);
        return !m_declared || (binding != ScopeMap::kNone && binding == m_scopes->Of(b));
    }

    // Whether no closure that names the local can exist by the time `local`, one mention of it, runs.
    bool IsPrivate(const std::shared_ptr<Expression> &local) const {
        const auto *mention = m_scopes->Find(local.get());
        if (!mention || mention->global)
            return false;
        const auto *variable = mention->binding == ScopeMap::kNone ? nullptr : &m_scopes->Bindings()[mention->binding];
        if (variable && variable->function != mention->function)
            return false;
        // text runs in order, but for the passes of a loop around the declaration
        if (m_declared)
            return variable && !variable->uncertain &&
                   (!variable->captured || (variable->loop == mention->loop && std::ranges::all_of(variable->occurrences, [&](const uint32_t index) {
                        const auto &other = m_scopes->Occurrences()[index];
                        return other.function == mention->function || other.at > mention->at;
                    })));
        const auto *function = m_scopes->Functions()[mention->function].node;
        if (!variable && function && function->capturedNames.contains(m_scopes->NameOf(*mention)))
            return false;
        const auto outside = m_outside.find(NameKey(mention->function, mention->name));
        return outside == m_outside.end() || (mention->loop == ScopeMap::kNone && outside->second > mention->at);
    }

    // Whether a store just ahead of `code` may happen only after it, or not at all where the next thing to touch the variable is another
    // store. `makes`: the store declares the variable.
    bool StoreMayWaitFor(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &code, const bool makes = false) {
        const auto *name = LocalName(target);
        if (!name || DeclarationHoister::ExpressionMentions(code, *name))
            return false;
        if (makes || IsPrivate(target))
            return true;
        const auto effects = Model().OfExpression(code);
        return !effects.calls && !effects.raises && !effects.leaves;
    }

  private:
    bool m_declared;
    std::optional<ScopeMap> m_scopes;
    std::optional<EffectModel> m_model;
    uint32_t m_modelOf = 0;
    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // per function, the names a function nested in it takes from outside itself, and where one first does
    boost::unordered_flat_map<uint64_t, uint32_t> m_outside;

    static uint64_t NameKey(uint32_t function, uint32_t name) { return static_cast<uint64_t>(function) << 32 | name; }

    void CollectOutsideNames() {
        const auto &functions = m_scopes->Functions();
        for (const auto &occurrence : m_scopes->Occurrences()) {
            if (occurrence.global)
                continue;
            const uint32_t from = occurrence.binding == ScopeMap::kNone ? 0 : m_scopes->Bindings()[occurrence.binding].function;
            for (uint32_t at = occurrence.function; at != from; at = functions[at].parent)
                m_outside.try_emplace(NameKey(functions[at].parent, occurrence.name), occurrence.at);
        }
    }
};

} // namespace Fission
