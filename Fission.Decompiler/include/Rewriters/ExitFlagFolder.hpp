//
// Created by Dottik on 22/12/2026.
//

// `local f = false; while c do .. f = true; break .. end; return x, f` returns `x, true` where it breaks and `x, false` behind the loop.
// For threaded state machines only: elsewhere the bytecode tells the two apart.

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

class ExitFlagFolder : public Fission::ScopedRewriter {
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
