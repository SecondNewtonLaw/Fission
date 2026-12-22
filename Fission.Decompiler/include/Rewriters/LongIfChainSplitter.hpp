//
// Created by Dottik on 10/12/2026.
//

// Luau's parser recurses once per elseif and gives up past its recursion limit, so a chain that long is written as
// sequential guards: possible when every arm leaves the block, or when the chain closes a loop body and can `continue`.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopedRewriter.hpp"

#include <algorithm>
#include <memory>
#include <string>
#include <vector>

class LongIfChainSplitter : public ASTRewriter {
  public:
    static constexpr size_t kMaxArms = 400;

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { Split(stmts, false); }

    // `continue` in a repeat body skips nothing the fallthrough would not, but the until clause may read later locals
    void RewriteLoopStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        if (!m_tailScopeExpr)
            Split(stmts, true);
    }

  private:
    static bool Exits(const std::vector<std::shared_ptr<Statement>> &body) {
        if (body.empty())
            return false;
        const auto &last = body.back();
        if (NodeCast<ReturnStatementNode>(last) || NodeCast<ContinueStatementNode>(last) || NodeCast<BreakStatementNode>(last))
            return true;
        const auto branch = NodeCast<IfStatementNode>(last);
        return branch && branch->thenBranch && branch->elseBranch && Exits(branch->thenBranch->body) && Exits(branch->elseBranch->body);
    }

    // whether the locals of the final else, spilled into the block, could be read past it
    bool Outlive(const BlockStatementNode &rest, const bool last) const {
        bool read = false;
        for (const auto &statement : rest.body)
            Fission::ForEachDeclaredName(statement, [&](const std::string &name) {
                read = read || !last || DeclarationHoister::ExpressionMentions(m_tailScopeExpr, name);
            });
        return read;
    }

    void Split(std::vector<std::shared_ptr<Statement>> &stmts, bool loopTail) const {
        for (size_t i = 0; i < stmts.size(); ++i) {
            const auto head = NodeCast<IfStatementNode>(stmts[i]);
            if (!head || !head->thenBranch)
                continue;
            std::vector<std::shared_ptr<IfStatementNode>> arms{head};
            while (arms.back()->elseBranch && arms.back()->elseBranch->body.size() == 1)
                if (const auto next = NodeCast<IfStatementNode>(arms.back()->elseBranch->body.front()); next && next->thenBranch)
                    arms.push_back(next);
                else
                    break;
            if (arms.size() <= kMaxArms)
                continue;
            const bool last = i + 1 == stmts.size();
            const bool continues = loopTail && last;
            if (!continues && std::ranges::any_of(arms, [](const auto &arm) { return !Exits(arm->thenBranch->body); }))
                continue;
            const auto rest = arms.back()->elseBranch;
            if (rest && Outlive(*rest, last))
                continue;
            std::vector<std::shared_ptr<Statement>> guards;
            guards.reserve(arms.size() + (rest ? rest->body.size() : 0));
            for (const auto &arm : arms) {
                arm->elseBranch = nullptr;
                if (continues && !Exits(arm->thenBranch->body))
                    arm->thenBranch->body.push_back(Fission::MakeShared<ContinueStatementNode>());
                guards.push_back(arm);
            }
            if (rest)
                guards.insert(guards.end(), rest->body.begin(), rest->body.end());
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
            stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i), guards.begin(), guards.end());
            i += guards.size() - 1;
        }
    }
};
