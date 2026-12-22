//
// Created by Dottik on 10/1/2026.
//

// `while true do X if c then break end end` and `repeat X until c` compile to identical bytecode; prefer repeat.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <memory>
#include <string>
#include <vector>

class WhileTrueRepeatRewriter : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &stmt : stmts) {
            if (const auto repeat = NodeCast<RepeatStatementNode>(stmt); repeat && repeat->body)
                SimplifyRepeatBody(repeat->body->body, repeat->condition);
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

    // the names the statements bind in the scope they stand in
    static void DeclaredNames(const std::vector<std::shared_ptr<Statement>> &stmts, std::vector<std::string> &names) {
        const auto add = [&](const std::vector<std::shared_ptr<Expression>> &targets) {
            for (const auto &target : targets)
                if (const auto *name = NodeAs<IdentifierExpressionNode>(target); name && name->identifier)
                    names.push_back(name->identifier->name);
        };
        for (const auto &stmt : stmts) {
            std::shared_ptr<Statement> node = stmt;
            if (const auto *wrapped = NodeAs<ExpressionStatementNode>(stmt))
                node = wrapped->expression;
            if (const auto *declaration = NodeAs<VariableDeclarationNode>(node)) {
                add({declaration->identifier});
                add(declaration->extraIdentifiers);
            } else if (const auto *function = NodeAs<FunctionDeclarationNode>(node)) {
                if (function->bIsLocalDeclaration || function->bExported)
                    names.push_back(function->functionName);
            } else if (const auto *type = NodeAs<ClassDeclarationNode>(node)) {
                if (type->bLocal || type->bExported)
                    names.push_back(type->className);
            } else if (const auto *call = NodeAs<CallExpressionNode>(node)) {
                if (call->bIsLocalDeclaration)
                    add(call->rets);
            } else if (const auto *method = NodeAs<NameCallExpressionNode>(node)) {
                if (method->bIsLocalDeclaration)
                    add(method->rets);
            } else if (const auto *block = NodeAs<BlockStatementNode>(node); block && !block->bEmitAsDoBlock)
                DeclaredNames(block->body, names);
        }
    }

    // whether `trailing` means the same at the end of `arm`, and `until`, which sees what the loop's body declares, without it
    static bool CanMoveInto(
        const std::vector<std::shared_ptr<Statement>> &arm, const std::vector<std::shared_ptr<Statement>> &trailing, const std::shared_ptr<Expression> &until
    ) {
        if (!arm.empty() && (NodeAs<ReturnStatementNode>(arm.back()) || NodeAs<BreakStatementNode>(arm.back()) || NodeAs<ContinueStatementNode>(arm.back())))
            return false;
        std::vector<std::string> hiding, moved;
        DeclaredNames(arm, hiding);
        DeclaredNames(trailing, moved);
        return std::ranges::none_of(moved, [&](const std::string &name) { return DeclarationHoister::Mentions(until, name); }) &&
               std::ranges::none_of(hiding, [&](const std::string &name) {
                   return std::ranges::any_of(trailing, [&](const std::shared_ptr<Statement> &stmt) { return DeclarationHoister::Mentions(stmt, name); });
               });
    }

    // `until`: the loop's test, where it sees the locals of `stmts`
    static void SimplifyRepeatBody(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &until) {
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch)
                continue;
            const bool thenContinue = OnlyContinue(branch->thenBranch), elseContinue = OnlyContinue(branch->elseBranch);
            if (thenContinue == elseContinue || HasDeclarations({stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end()}))
                continue;
            const std::vector<std::shared_ptr<Statement>> trailing(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end());
            auto arm = elseContinue ? branch->thenBranch : branch->elseBranch;
            if (!arm)
                arm = Fission::MakeShared<BlockStatementNode>();
            if (!CanMoveInto(arm->body, trailing, until))
                continue;
            if (thenContinue)
                branch->condition = Fission::MakeShared<UnaryExpressionNode>("not ", branch->condition);
            arm->body.insert(arm->body.end(), trailing.begin(), trailing.end());
            branch->thenBranch = arm;
            branch->elseBranch.reset();
            stmts.resize(i + 1);
            break;
        }
        // A continue inside a trailing branch skips only the rest of that arm, so folding is
        // local there; a non-trailing branch's continue also skips the outer loop remainder.
        if (stmts.empty())
            return;
        if (const auto branch = NodeCast<IfStatementNode>(stmts.back())) {
            if (branch->thenBranch)
                SimplifyRepeatBody(branch->thenBranch->body, nullptr);
            if (branch->elseBranch)
                SimplifyRepeatBody(branch->elseBranch->body, nullptr);
        } else if (const auto block = NodeCast<BlockStatementNode>(stmts.back()))
            SimplifyRepeatBody(block->body, block->bEmitAsDoBlock ? nullptr : until);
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
