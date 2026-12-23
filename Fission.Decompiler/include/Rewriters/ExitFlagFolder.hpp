//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/LiteralValues.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/ScopedRewriter.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <vector>

// What a loop's early ways out set just ahead of `break`.
class LoopExitRewriter : public Fission::ScopedRewriter {
  protected:
    struct Exit {
        std::vector<std::shared_ptr<Statement>> *body;
        uint32_t point;
    };

    static bool IsLoop(const std::shared_ptr<Statement> &statement) {
        return NodeAs<WhileStatementNode>(statement) || NodeAs<RepeatStatementNode>(statement) || NodeAs<ForNumericNode>(statement) ||
               NodeAs<ForGeneralNode>(statement);
    }

    // the blocks of the loop, but for loops in it, that end in `flag = literal; break`
    void CollectExits(const std::shared_ptr<Statement> &statement, uint32_t flag, std::vector<Exit> &exits) const {
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) {
            if (body.size() >= 2 && NodeAs<BreakStatementNode>(body.back()))
                if (const auto *store = NodeAs<AssignmentStatementNode>(body[body.size() - 2]);
                    store && store->extraLeft.empty() && Scopes().Of(store->left) == flag && Fission::LiteralValues::ConstantOf(store->right))
                    exits.push_back({&body, Scopes().Find(store->left.get())->at});
            for (const auto &nested : body)
                if (!IsLoop(nested))
                    CollectExits(nested, flag, exits);
        });
    }
};

// The lifter tells a loop's early way out by a flag of its own: `local r; local f = false; for .. do if c then r = a; f = true; break end end;
// if not f then r = 1 end`. Where only a constant waits for the loop to run out, `r` starts as that: `local r = 1; for .. do if c then r = a;
// break end end`.
class EarlyExitFlagFolder : public LoopExitRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t at = 0; at + 2 < stmts.size();)
            at += !Fold(stmts, at);
    }

  private:
    using ScopeMap = Fission::ScopeMap;

    // the map tells nodes apart by address, so none is freed
    std::vector<std::shared_ptr<Statement>> m_removed;

    static AssignmentStatementNode *Store(const std::shared_ptr<Statement> &statement) {
        auto *store = NodeAs<AssignmentStatementNode>(statement);
        return store && store->extraLeft.empty() && NodeAs<IdentifierExpressionNode>(store->left) ? store : nullptr;
    }

    // whether nothing in the loop reads the variable but behind a store that each early way out makes
    bool SetBeforeLeaving(uint32_t variable, const std::shared_ptr<Statement> &loop, const std::vector<Exit> &exits) const {
        std::vector<ScopeMap::Span> known;
        for (const auto &[body, _] : exits) {
            const auto set =
                std::ranges::find_if(*body, [&](const auto &statement) { return Store(statement) && Scopes().Of(Store(statement)->left) == variable; });
            const auto from = set == body->end() ? std::nullopt : Scopes().SpanOf(set->get());
            const auto to = Scopes().SpanOf(body->back().get());
            if (!from || !to)
                return false;
            size_t mentions = 0;
            Scopes().ForEachIn(variable, *from, [&](const auto &) { ++mentions; });
            if (mentions != 1)
                return false;
            known.push_back({from->begin, to->end});
        }
        const auto span = Scopes().SpanOf(loop.get());
        bool hidden = span.has_value();
        if (span)
            Scopes().ForEachIn(variable, *span, [&](const auto &mention) {
                hidden &= std::ranges::any_of(known, [&](const auto &part) { return part.begin <= mention.at && mention.at < part.end; });
            });
        return hidden;
    }

    bool Fold(std::vector<std::shared_ptr<Statement>> &stmts, size_t at) {
        const auto *declaration = NodeAs<VariableDeclarationNode>(stmts[at]);
        const auto *name = declaration && declaration->extraIdentifiers.empty() ? NodeAs<IdentifierExpressionNode>(declaration->identifier) : nullptr;
        const auto literal = name && name->identifier->bTemporary ? AsLiteral<BooleanLiteralNode>(declaration->value) : nullptr;
        const uint32_t flag = literal && !literal->value ? Scopes().Of(declaration->identifier) : ScopeMap::kNone;
        if (flag == ScopeMap::kNone || !Scopes().IsPrivate(flag))
            return false;
        const auto names = [&](const std::shared_ptr<Statement> &statement) {
            const auto span = Scopes().SpanOf(statement.get());
            return !span || Scopes().NamedIn(flag, *span);
        };
        const auto loop = static_cast<size_t>(std::find_if(stmts.begin() + static_cast<std::ptrdiff_t>(at + 1), stmts.end(), names) - stmts.begin());
        const auto *ranOut = loop + 1 < stmts.size() && IsLoop(stmts[loop]) ? NodeAs<IfStatementNode>(stmts[loop + 1]) : nullptr;
        const auto *negation = ranOut && !ranOut->elseBranch && ranOut->thenBranch ? NodeAs<UnaryExpressionNode>(ranOut->condition) : nullptr;
        if (!negation || negation->op != "not " || Scopes().Of(negation->operand) != flag)
            return false;

        const auto &variable = Scopes().Bindings()[flag];
        std::vector<Exit> exits;
        CollectExits(stmts[loop], flag, exits);
        if (variable.reads != 1 || exits.empty() || variable.writes != exits.size())
            return false;
        const auto &results = ranOut->thenBranch->body;
        for (const auto &result : results) {
            const auto *store = Store(result);
            const uint32_t target = store && Fission::LiteralValues::ConstantOf(store->right) ? Scopes().Of(store->left) : ScopeMap::kNone;
            if (target == ScopeMap::kNone || !Scopes().IsPrivate(target) || !SetBeforeLeaving(target, stmts[loop], exits))
                return false;
        }

        for (const auto &[body, _] : exits) {
            m_removed.push_back((*body)[body->size() - 2]);
            body->erase(body->end() - 2);
        }
        std::vector<std::shared_ptr<Statement>> starts;
        for (const auto &result : results) {
            const auto *store = Store(result);
            const auto bare =
                std::find_if(stmts.begin() + static_cast<std::ptrdiff_t>(at + 1), stmts.begin() + static_cast<std::ptrdiff_t>(loop), [&](const auto &made) {
                    const auto *local = NodeAs<VariableDeclarationNode>(made);
                    return local && !local->value && local->extraIdentifiers.empty() && Scopes().Of(local->identifier) == Scopes().Of(store->left);
                });
            if (bare == stmts.begin() + static_cast<std::ptrdiff_t>(loop))
                starts.push_back(result);
            else
                NodeAs<VariableDeclarationNode>(*bare)->value = store->right;
        }
        m_removed.push_back(stmts[loop + 1]);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(loop + 1));
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(loop), starts.begin(), starts.end());
        m_removed.push_back(stmts[at]);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at));
        return true;
    }
};

// `local f = false; while c do .. f = true; break .. end; return x, f` returns `x, true` where it breaks and `x, false` behind the loop.
// For threaded state machines only: elsewhere the bytecode tells the two apart.
class ExitFlagFolder : public LoopExitRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        if (stmts.size() < 3)
            return;
        auto *const result = NodeAs<ReturnStatementNode>(stmts.back());
        const auto &loop = stmts[stmts.size() - 2];
        if (!result || !IsLoop(loop) || !std::ranges::all_of(result->returnValues, [](const std::shared_ptr<Expression> &value) {
                return NodeAs<IdentifierExpressionNode>(value) || Fission::LiteralValues::ConstantOf(value);
            }))
            return;
        for (size_t at = 0; at + 2 < stmts.size(); ++at) {
            const auto *flag = NodeAs<VariableDeclarationNode>(stmts[at]);
            if (!flag || flag->bExported || !Fission::LiteralValues::ConstantOf(flag->value))
                continue;
            const uint32_t binding = Scopes().Of(flag->identifier);
            if (binding == Fission::ScopeMap::kNone || !Scopes().IsPrivate(binding))
                continue;
            const auto &variable = Scopes().Bindings()[binding];
            const auto returned = std::ranges::count_if(result->returnValues, [&](const auto &value) { return Scopes().Of(value) == binding; });
            std::vector<Exit> exits;
            CollectExits(loop, binding, exits);
            if (returned == 0 || variable.reads != static_cast<uint32_t>(returned) || exits.empty() || variable.writes != exits.size() ||
                !std::ranges::all_of(exits, [&](const Exit &exit) { return MeansTheSameAt(*result, exit); }))
                continue;
            for (const auto &exit : exits) {
                auto &body = *exit.body;
                const auto store = std::static_pointer_cast<AssignmentStatementNode>(body[body.size() - 2]);
                body.pop_back();
                body.back() = Returning(*result, binding, store->right);
            }
            stmts.back() = Returning(*result, binding, flag->value);
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at));
            return;
        }
    }

  private:
    bool MeansTheSameAt(const ReturnStatementNode &result, const Exit &exit) const {
        return std::ranges::all_of(result.returnValues, [&](const std::shared_ptr<Expression> &value) { return Scopes().MeansTheSameAt(value, exit.point); });
    }

    std::shared_ptr<Statement> Returning(const ReturnStatementNode &result, uint32_t flag, const std::shared_ptr<Expression> &value) const {
        auto values = result.returnValues;
        for (auto &returned : values)
            returned = Scopes().Of(returned) == flag ? value : CloneExpression(returned);
        return Fission::MakeShared<ReturnStatementNode>(std::move(values));
    }
};
