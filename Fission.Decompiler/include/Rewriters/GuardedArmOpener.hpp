//
// Created by Dottik on 22/12/2026.
//

// `if c then break else B end; rest`, rest reading locals of B, is `if c then break end; B; rest`: rest runs only after B.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/ScopedRewriter.hpp"

#include <cstddef>
#include <iterator>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// Runs on names as lifted, ahead of any pass that declares what lies out of scope.
class GuardedArmOpener : public Fission::ScopedRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            auto *const branch = NodeAs<IfStatementNode>(stmts[i]);
            if (!branch || !branch->thenBranch || !branch->elseBranch)
                continue;
            const bool thenLeaves = Leaves(*branch->thenBranch);
            if (thenLeaves == Leaves(*branch->elseBranch) || !ReadBehind(*branch, thenLeaves ? *branch->elseBranch : *branch->thenBranch))
                continue;
            if (!thenLeaves) {
                branch->condition = Fission::Conditions::Inverted(branch->condition);
                std::swap(branch->thenBranch, branch->elseBranch);
            }
            branch->bFallthroughInElse = false;
            auto rest = std::move(branch->elseBranch->body);
            branch->elseBranch.reset();
            stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), std::make_move_iterator(rest.begin()), std::make_move_iterator(rest.end()));
        }
    }

  private:
    static bool Leaves(const BlockStatementNode &arm) {
        if (arm.body.empty())
            return false;
        const auto &last = arm.body.back();
        if (NodeAs<BreakStatementNode>(last) || NodeAs<ContinueStatementNode>(last) || NodeAs<ReturnStatementNode>(last))
            return true;
        const auto *inner = NodeAs<IfStatementNode>(last);
        return inner && inner->thenBranch && inner->elseBranch && Leaves(*inner->thenBranch) && Leaves(*inner->elseBranch);
    }

    // whether code after the branch names a local of the arm, and means nothing else by any of the arm's names
    bool ReadBehind(const IfStatementNode &branch, const BlockStatementNode &arm) const {
        const auto own = Scopes().SpanOf(&branch);
        const auto around = m_enclosingStatement ? Scopes().SpanOf(m_enclosingStatement) : std::nullopt;
        if (!own || (m_enclosingStatement && !around))
            return false;
        const auto function = m_functionStack.empty() ? std::optional<uint32_t>{0} : Scopes().FunctionOf(m_functionStack.back());
        if (!function)
            return false;
        const Fission::ScopeMap::Span later{own->end, around ? around->end : Scopes().Functions()[*function].end};
        const auto stray = [](const Fission::ScopeMap::Occurrence &place) { return place.binding == Fission::ScopeMap::kNone && !place.global; };
        bool read = false, clear = true;
        for (const auto &statement : arm.body)
            Fission::ForEachDeclaredName(statement, [&](const std::string &name) {
                read = read || Scopes().AnyNamed(name, later, stray);
                clear = clear && !Scopes().AnyNamed(name, later, [&](const Fission::ScopeMap::Occurrence &place) {
                    return !stray(place) && (place.global || Scopes().Bindings()[place.binding].begin <= later.begin);
                });
            });
        return read && clear;
    }
};
