//
// Created by Dottik on 14/12/2026.
//

// Restructures the loops a threaded state machine leaves, whose layout no source fixed. `if A then elseif C then S end; T`
// with both S and T leaving is `if A or not C then T end; S`; a body ending `if c then continue end; break` is
// `if not c then break end`; a `while true` or `repeat` that counts `i += 1` from 0 until an integral bound of at least one
// is a numeric `for`, whose bound is what the counter holds once it ends.

#pragma once
#include "Rewriters/LibraryIdiomFolder.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

class CounterLoopFolder : private LibraryIdiomFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_mathFree = !Shadows(statements, "math");
        Walk(statements);
    }

  private:
    using Statements = std::vector<std::shared_ptr<Statement>>;

    static bool Exits(const Statements &body) {
        return !body.empty() && (NodeCast<ReturnStatementNode>(body.back()) || NodeCast<BreakStatementNode>(body.back()) ||
                                 NodeCast<ContinueStatementNode>(body.back()));
    }

    static bool Bare(const std::shared_ptr<IfStatementNode> &branch) {
        return branch && branch->condition && branch->thenBranch && (!branch->elseBranch || branch->elseBranch->body.empty());
    }

    static std::shared_ptr<Expression> Negate(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ")
            return unary->operand;
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    static std::shared_ptr<IfStatementNode> Guard(std::shared_ptr<Expression> condition, Statements body) {
        auto guard = Fission::MakeShared<IfStatementNode>();
        guard->condition = std::move(condition);
        guard->thenBranch = Fission::MakeShared<BlockStatementNode>();
        guard->thenBranch->body = std::move(body);
        return guard;
    }

    // a `break` or `continue` of the loop whose body `statements` is
    static bool LeavesLoop(const Statements &statements) {
        for (const auto &statement : statements) {
            if (NodeCast<BreakStatementNode>(statement) || NodeCast<ContinueStatementNode>(statement))
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(statement)) {
                if ((branch->thenBranch && LeavesLoop(branch->thenBranch->body)) || (branch->elseBranch && LeavesLoop(branch->elseBranch->body)))
                    return true;
            } else if (const auto block = NodeCast<BlockStatementNode>(statement); block && LeavesLoop(block->body))
                return true;
        }
        return false;
    }

    static void Untangle(Statements &body) {
        for (size_t index = 0; index + 1 < body.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(body[index]);
            if (!branch || !branch->condition || !branch->thenBranch || !branch->thenBranch->body.empty() || !branch->elseBranch ||
                branch->elseBranch->body.size() != 1)
                continue;
            const auto inner = NodeCast<IfStatementNode>(branch->elseBranch->body.front());
            Statements tail(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, body.end());
            if (!Bare(inner) || !Exits(inner->thenBranch->body) || !Exits(tail))
                continue;
            auto leaving = inner->thenBranch->body;
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(index), body.end());
            body.push_back(Guard(Fission::MakeShared<BinaryExpressionNode>("or", branch->condition, Negate(inner->condition)), std::move(tail)));
            body.insert(body.end(), leaving.begin(), leaving.end());
            return;
        }
    }

    static void TrimTail(Statements &body) {
        if (body.size() < 2 || !NodeCast<BreakStatementNode>(body.back()))
            return;
        const auto skip = NodeCast<IfStatementNode>(body[body.size() - 2]);
        if (!Bare(skip) || skip->thenBranch->body.size() != 1 || !NodeCast<ContinueStatementNode>(skip->thenBranch->body.front()))
            return;
        body.pop_back();
        body.back() = Guard(Negate(skip->condition), {Fission::MakeShared<BreakStatementNode>()});
    }

    // the local `statement` adds one to
    static const std::string *Increment(const std::shared_ptr<Statement> &statement) {
        auto compound = NodeCast<CompoundBinaryExpressionNode>(statement);
        if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement))
            compound = NodeCast<CompoundBinaryExpressionNode>(wrapped->expression);
        const auto step = compound && compound->op == "+" ? Literal(compound->right) : std::nullopt;
        return step == 1 ? NameOf(compound->left) : nullptr;
    }

    // the bound of `counter >= bound` or `bound <= counter`, or of its negation when `negated`
    static std::shared_ptr<Expression> Reached(std::shared_ptr<Expression> condition, const std::string &counter, bool negated) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ") {
            condition = unary->operand;
            negated = !negated;
        }
        const auto test = NodeCast<BinaryExpressionNode>(condition);
        if (!test)
            return nullptr;
        if ((negated ? test->op == "<" : test->op == ">=") && Named(test->left, counter))
            return test->right;
        if ((negated ? test->op == ">" : test->op == "<=") && Named(test->right, counter))
            return test->left;
        return nullptr;
    }

    // the bound of `if counter >= bound then break end`
    static std::shared_ptr<Expression> Bound(const std::shared_ptr<Statement> &statement, const std::string &counter) {
        const auto exit = NodeCast<IfStatementNode>(statement);
        if (!Bare(exit) || exit->thenBranch->body.size() != 1 || !NodeCast<BreakStatementNode>(exit->thenBranch->body.front()))
            return nullptr;
        return Reached(exit->condition, counter, false);
    }

    // every read of `name` in `statements` becomes `value`
    static void Substitute(const Statements &statements, const std::string &name, const std::shared_ptr<Expression> &value) {
        // the traversal hands out each operand slot of a node it owns as const
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &slot) {
            if (Named(slot, name)) {
                const_cast<std::shared_ptr<Expression> &>(slot) = CloneExpression(value);
                return;
            }
            ForEachSubExpression(slot, visit);
        };
        for (const auto &statement : statements) {
            ForEachStatementExpression(statement, visit);
            ForEachChildBlock(statement, [&](const Statements &nested) { Substitute(nested, name, value); });
        }
    }

    bool MathCall(const std::shared_ptr<Expression> &expression, const char *function, size_t arguments) const {
        const auto call = NodeCast<CallExpressionNode>(expression);
        const auto member = call ? NodeCast<MemberExpressionNode>(call->callee) : nullptr;
        const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        return m_mathFree && key && key->value == function && IsGlobal(member->table, "math") && call->arguments.size() == arguments;
    }

    // `expression` is an integer of at least one or +inf, never NaN
    bool Integral(const std::shared_ptr<Expression> &expression, const Path &path) const {
        if (const auto range = RangeOf(expression, path); range && range->integer && range->lo >= 1)
            return true;
        if (!MathCall(expression, "max", 2))
            return false;
        const auto &arguments = NodeCast<CallExpressionNode>(expression)->arguments;
        const auto least = Literal(arguments.front());
        const auto &rest = arguments.back();
        return least && *least >= 1 && std::floor(*least) == *least &&
               (MathCall(rest, "floor", 1) || MathCall(rest, "ceil", 1) || Integral(rest, path));
    }

    // `local i = 0` ahead of a loop whose body opens `i += 1` and ends once `i >= n`, with `middle` the rest of the body and nothing
    // else leaving it: `for i = 1, n do middle end`, after which `i` reads `n`
    void Count(Statements &statements, const size_t at, const std::string &counter, const std::shared_ptr<Expression> &bound, const Statements &middle) {
        const auto *limit = bound ? NameOf(bound) : nullptr;
        const auto fixed = bound ? Literal(bound) : std::nullopt;
        if (!(limit && *limit != counter) && !(fixed && *fixed >= 1 && *fixed == std::floor(*fixed) && *fixed < 2147483648.0))
            return;
        size_t declared = at;
        std::shared_ptr<VariableDeclarationNode> declaration;
        while (declared-- > 0) {
            declaration = NodeCast<VariableDeclarationNode>(statements[declared]);
            if (declaration && Named(declaration->identifier, counter))
                break;
            if (statements[declared] && (DeclarationHoister::Mentions(statements[declared], counter) || Declares(statements[declared], counter)))
                return;
            declaration = nullptr;
        }
        if (!declaration || !declaration->extraIdentifiers.empty() || Literal(declaration->value) != 0)
            return;

        if (LeavesLoop(middle) || AnyStatement(middle, [&](const std::shared_ptr<Statement> &statement) {
                return Stores(statement, counter, false) || ClosureMentions(statement, counter) || Declares(statement, counter) ||
                       (limit && Declares(statement, *limit));
            }))
            return;
        if (limit) {
            Path here = m_path;
            here.emplace_back(&statements, at);
            const auto binding = Resolve(*limit, here);
            if (!binding || binding->loop || !binding->value || !Steady(*limit, binding->path) || !Integral(binding->value, binding->path))
                return;
        }
        size_t end = at + 1;
        while (end < statements.size() && !(statements[end] && Declares(statements[end], counter)))
            ++end;
        const Statements after(statements.begin() + static_cast<std::ptrdiff_t>(at) + 1, statements.begin() + static_cast<std::ptrdiff_t>(end));
        if (AnyStatement(after, [&](const std::shared_ptr<Statement> &statement) {
                return Stores(statement, counter, false) || ClosureMentions(statement, counter) || (limit ? Declares(statement, *limit) : Declares(statement, counter));
            }))
            return;

        auto range = Fission::MakeShared<BlockStatementNode>();
        range->body = middle;
        statements[at] = Fission::MakeShared<ForNumericNode>(declaration->identifier, Fission::MakeShared<NumberLiteralNode>(1.0), Fission::MakeShared<NumberLiteralNode>(1.0), bound, range);
        if (limit)
            for (const auto &statement : after)
                ScopeAwareRenamer::RenameInStatement(statement, counter, *limit);
        else
            Substitute(after, counter, bound);
        statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(declared));
    }

    void Enter(const std::shared_ptr<Expression> &expression) {
        if (const auto closure = NodeCast<FunctionDeclarationNode>(expression); closure && closure->lpFunctionBody) {
            auto path = std::exchange(m_path, {});
            Walk(closure->lpFunctionBody->body);
            m_path = std::move(path);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Enter(child); });
    }

    void Walk(Statements &statements) {
        for (size_t index = 0; index < statements.size(); ++index) {
            Fission::CheckDecompileDeadline();
            const auto statement = statements[index];
            if (!statement)
                continue;
            m_path.emplace_back(&statements, index);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { Enter(slot); });
            if (const auto standalone = AsExpression(statement))
                Enter(standalone);
            ForEachChildBlock(statement, [&](Statements &nested) { Walk(nested); });
            m_path.pop_back();
            if (const auto repeat = NodeCast<RepeatStatementNode>(statement); repeat && repeat->body && !repeat->body->body.empty()) {
                auto &body = repeat->body->body;
                if (const auto *counter = Increment(body.front()))
                    Count(statements, index, *counter, Reached(repeat->condition, *counter, false), Statements(body.begin() + 1, body.end()));
                continue;
            }
            const auto loop = NodeCast<WhileStatementNode>(statement);
            const auto always = loop ? AsLiteral<BooleanLiteralNode>(loop->condition) : nullptr;
            if (!always || !always->value || !loop->body)
                continue;
            Untangle(loop->body->body);
            TrimTail(loop->body->body);
            auto &body = loop->body->body;
            if (const auto *counter = body.size() >= 2 ? Increment(body.front()) : nullptr)
                Count(statements, index, *counter, Bound(body.back(), *counter), Statements(body.begin() + 1, body.end() - 1));
        }
    }
};
