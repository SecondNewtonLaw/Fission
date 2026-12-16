//
// Created by Dottik on 10/1/2026.
//

// `while true do X if c then break end end` and `repeat X until c` compile to identical bytecode; prefer repeat.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <memory>
#include <vector>

class WhileTrueRepeatRewriter : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &stmt : stmts) {
            if (const auto repeat = NodeCast<RepeatStatementNode>(stmt); repeat && repeat->body)
                SimplifyRepeatBody(repeat->body->body);
            auto w = NodeCast<WhileStatementNode>(stmt);
            if (!w || !w->body || w->body->body.empty())
                continue;
            auto lit = AsLiteral<BooleanLiteralNode>(w->condition);
            if (!lit || !lit->value)
                continue;
            auto tail = NodeCast<IfStatementNode>(w->body->body.back());
            if (!tail || tail->elseBranch || !tail->thenBranch || tail->thenBranch->body.size() != 1 ||
                !NodeCast<BreakStatementNode>(tail->thenBranch->body.front()))
                continue;
            // `continue` in a repeat runs the until test; in the while it skips it
            if (HasOwnContinue(w->body->body))
                continue;

            auto repeat = Fission::MakeShared<RepeatStatementNode>();
            repeat->condition = tail->condition;
            repeat->body = w->body;
            repeat->body->body.pop_back();
            stmt = repeat;
        }
    }

  private:
    static bool HasDeclarations(const std::vector<std::shared_ptr<Statement>> &stmts) {
        for (const auto &stmt : stmts) {
            if (NodeCast<VariableDeclarationNode>(stmt))
                return true;
            if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration)
                return true;
            if (const auto block = NodeCast<BlockStatementNode>(stmt); block && HasDeclarations(block->body))
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(stmt);
                branch && ((branch->thenBranch && HasDeclarations(branch->thenBranch->body)) ||
                           (branch->elseBranch && HasDeclarations(branch->elseBranch->body))))
                return true;
        }
        return false;
    }

    static bool OnlyContinue(const std::shared_ptr<BlockStatementNode> &arm) {
        return arm && arm->body.size() == 1 && NodeCast<ContinueStatementNode>(arm->body.front());
    }

    static void SimplifyRepeatBody(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch)
                continue;
            const bool thenContinue = OnlyContinue(branch->thenBranch), elseContinue = OnlyContinue(branch->elseBranch);
            if (thenContinue == elseContinue || HasDeclarations({stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end()}))
                continue;
            std::vector<std::shared_ptr<Statement>> trailing(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end());
            if (elseContinue) {
                branch->elseBranch.reset();
                branch->thenBranch->body.insert(branch->thenBranch->body.end(), trailing.begin(), trailing.end());
            } else {
                branch->condition = Fission::MakeShared<UnaryExpressionNode>("not ", branch->condition);
                if (branch->elseBranch)
                    branch->thenBranch = std::move(branch->elseBranch);
                else
                    branch->thenBranch = Fission::MakeShared<BlockStatementNode>();
                branch->elseBranch.reset();
                branch->thenBranch->body.insert(branch->thenBranch->body.end(), trailing.begin(), trailing.end());
            }
            stmts.resize(i + 1);
            break;
        }
        // A continue inside a trailing branch skips only the rest of that arm, so folding is
        // local there; a non-trailing branch's continue also skips the outer loop remainder.
        if (stmts.empty())
            return;
        if (const auto branch = NodeCast<IfStatementNode>(stmts.back())) {
            if (branch->thenBranch)
                SimplifyRepeatBody(branch->thenBranch->body);
            if (branch->elseBranch)
                SimplifyRepeatBody(branch->elseBranch->body);
        } else if (const auto block = NodeCast<BlockStatementNode>(stmts.back()))
            SimplifyRepeatBody(block->body);
    }

    static bool HasOwnContinue(const std::vector<std::shared_ptr<Statement>> &stmts) {
        for (const auto &stmt : stmts) {
            if (NodeCast<ContinueStatementNode>(stmt))
                return true;
            if (auto ifS = NodeCast<IfStatementNode>(stmt)) {
                if ((ifS->thenBranch && HasOwnContinue(ifS->thenBranch->body)) || (ifS->elseBranch && HasOwnContinue(ifS->elseBranch->body)))
                    return true;
            } else if (auto block = NodeCast<BlockStatementNode>(stmt); block && HasOwnContinue(block->body)) {
                return true;
            }
        }
        return false;
    }
};
