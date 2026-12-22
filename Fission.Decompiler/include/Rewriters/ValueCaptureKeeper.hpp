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

    // whether something may write the local once `function` is made and before the next pass makes the local anew
    [[nodiscard]] bool ChangesAfter(uint32_t binding, const Fission::ScopeMap::Function &function) const {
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
            return occurrence.function != variable.function || occurrence.at > function.end || (repeats != kNone && m_map->InLoop(occurrence.at, repeats));
        });
    }

    void Keep(const FunctionDeclarationNode &function, std::vector<Stmt> &before) {
        const auto id = m_map->FunctionOf(&function);
        if (!id)
            return;
        const auto &made = m_map->Functions()[*id];
        const auto names = function.valueCaptures;
        for (const auto &name : names) {
            const uint32_t binding = m_map->ResolveAt(name, made.begin);
            if (binding == kNone || m_map->Bindings()[binding].function != made.parent || !ChangesAfter(binding, made))
                continue;
            std::string copy;
            do
                copy = std::format("captured{}_{}", *id, m_copies++);
            while (m_map->Spells(copy, {0, m_map->Functions().front().end}));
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
            const Stmt statement = body[at];
            if (!statement)
                continue;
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
