//
// Created by Dottik on 22/12/2026.
//

// Gives a closure its own copy of a local it took by value when that local is written again while the closure lives.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <memory>
#include <string>
#include <vector>

class ValueCaptureKeeper {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        Fission::ScopeMap map{statements};
        m_map = &map;
        WalkBlock(statements);
        m_map = nullptr;
    }

  private:
    using Expr = std::shared_ptr<Expression>;
    using Stmt = std::shared_ptr<Statement>;
    static constexpr uint32_t kNone = Fission::ScopeMap::kNone;

    Fission::ScopeMap *m_map = nullptr;
    size_t m_copies = 0;

    // whether something may write the local once `function` is made and before the next pass makes the local anew; `own` is the store of
    // the function itself
    [[nodiscard]] bool ChangesAfter(uint32_t binding, const Fission::ScopeMap::Function &function, const ASTNode *own = nullptr) const {
        const auto &variable = m_map->Bindings()[binding];
        if (variable.writes == 0)
            return false;
        uint32_t repeats = kNone;
        for (uint32_t loop = function.loop; loop != kNone && loop != variable.loop; loop = m_map->Loops()[loop].parent)
            repeats = loop;
        return std::ranges::any_of(variable.occurrences, [&](uint32_t index) {
            const auto &occurrence = m_map->Occurrences()[index];
            if (occurrence.access != Fission::ScopeMap::Access::Write && occurrence.access != Fission::ScopeMap::Access::ReadWrite)
                return false;
            if (own && occurrence.node == own)
                return repeats != kNone;
            return occurrence.function != variable.function || occurrence.at > function.end || (repeats != kNone && m_map->InLoop(occurrence.at, repeats));
        });
    }

    std::string NewName(uint32_t function) {
        std::string copy;
        do
            copy = std::format("captured{}_{}", function, m_copies++);
        while (m_map->Spells(copy, {0, m_map->Functions().front().end}));
        return copy;
    }

    // `v = function` that holds itself: it goes by a name of its own where `v` holds another one later
    Stmt KeepSelf(AssignmentStatementNode &store) {
        const auto function = NodeCast<FunctionDeclarationNode>(store.right);
        const auto target = NodeCast<IdentifierExpressionNode>(store.left);
        if (!function || !function->bCapturesSelf || !target || !target->identifier || !store.extraLeft.empty() ||
            !function->valueCaptures.contains(target->identifier->name))
            return nullptr;
        if (!NameSelf(*function, target->identifier->name, *target))
            return nullptr;
        store.right = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(function->functionName));
        return function;
    }

    // the same for `function v()`; what then stores it in `v`
    Stmt KeepSelf(FunctionDeclarationNode &function) {
        const std::string name = function.functionName;
        if (!function.bCapturesSelf || function.bIsLocalDeclaration || function.bExported || function.bAnonymousInline ||
            !function.valueCaptures.contains(name) || !NameSelf(function, name, function))
            return nullptr;
        const auto naming = [](const std::string &spelled) { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(spelled)); };
        return Fission::MakeShared<AssignmentStatementNode>(naming(name), naming(function.functionName));
    }

    // Makes `function`, which `own` stores in `name`, a local function of a new name when `name` changes while it lives.
    bool NameSelf(FunctionDeclarationNode &function, const std::string &name, const ASTNode &own) {
        const auto id = m_map->FunctionOf(&function);
        const uint32_t binding = id ? m_map->ResolveAt(name, m_map->Functions()[*id].begin) : kNone;
        if (binding == kNone)
            return false;
        m_holdsItself = &function;
        m_selfName = name;
        if (m_map->Bindings()[binding].function != m_map->Functions()[*id].parent || !ChangesAfter(binding, m_map->Functions()[*id], &own))
            return false;
        const std::string made = NewName(*id);
        m_map->RespellIn(*id, binding, made);
        function.functionName = made;
        function.bAnonymousInline = false;
        function.bIsLocalDeclaration = true;
        return true;
    }

    const FunctionDeclarationNode *m_holdsItself = nullptr;
    std::string m_selfName;

    void Keep(const FunctionDeclarationNode &function, std::vector<Stmt> &before) {
        const auto id = m_map->FunctionOf(&function);
        if (!id)
            return;
        const auto &made = m_map->Functions()[*id];
        const auto names = function.valueCaptures;
        for (const auto &name : names) {
            if (&function == m_holdsItself && name == m_selfName)
                continue;
            const uint32_t binding = m_map->ResolveAt(name, made.begin);
            if (binding == kNone || m_map->Bindings()[binding].function != made.parent || !ChangesAfter(binding, made))
                continue;
            const std::string copy = NewName(*id);
            before.push_back(Fission::MakeShared<VariableDeclarationNode>(
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(copy)),
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name))
            ));
            m_map->RespellIn(*id, binding, copy);
        }
    }

    void WalkBlock(std::vector<Stmt> &body) {
        for (size_t at = 0; at < body.size(); ++at) {
            Fission::CheckDecompileDeadline();
            if (!body[at])
                continue;
            if (body[at]->nodeKind == ASTNodeKind::AssignmentStatement)
                if (auto made = KeepSelf(static_cast<AssignmentStatementNode &>(*body[at])))
                    body.insert(body.begin() + static_cast<std::ptrdiff_t>(at), std::move(made));
            if (auto *function = NodeAs<FunctionDeclarationNode>(AsExpression(body[at])))
                if (auto stored = KeepSelf(*function))
                    body.insert(body.begin() + static_cast<std::ptrdiff_t>(at) + 1, std::move(stored));
            const Stmt statement = body[at];
            // ponytail: a closure made by a loop's own test keeps sharing the local; wrap the test if one ever turns up
            const bool once = statement->nodeKind != ASTNodeKind::WhileStatement && statement->nodeKind != ASTNodeKind::RepeatStatement;
            std::vector<Stmt> copies;
            const auto visit = [&](const Expr &expression) { WalkExpression(expression, once ? &copies : nullptr); };
            ForEachStatementExpression(statement, visit);
            if (const auto expression = AsExpression(statement))
                visit(expression);
            ForEachChildBlock(statement, [&](std::vector<Stmt> &nested) { WalkBlock(nested); });
            body.insert(body.begin() + static_cast<std::ptrdiff_t>(at), copies.begin(), copies.end());
            at += copies.size();
        }
    }

    void WalkExpression(const Expr &expression, std::vector<Stmt> *before) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto &function = static_cast<const FunctionDeclarationNode &>(*expression);
            if (before)
                Keep(function, *before);
            if (function.lpFunctionBody)
                WalkBlock(function.lpFunctionBody->body);
            return;
        }
        ForEachSubExpression(expression, [&](const Expr &child) { WalkExpression(child, before); });
    }
};
