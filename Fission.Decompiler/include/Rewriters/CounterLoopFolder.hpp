//
// Created by Dottik on 14/12/2026.
//

// Restructures the loops a threaded state machine leaves, whose layout no source fixed. `if A then elseif C then S end; T`
// with both S and T leaving is `if A or not C then T end; S`; a body ending `if c then continue end; break` is
// `if not c then break end`; a `while true` or `repeat` that counts `i += 1` from 0 until an integral bound of at least one
// is a numeric `for`, whose bound is what the counter holds once it ends; so is a loop whose body ends in a counter's step.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/LibraryIdiomFolder.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>

class CounterLoopFolder : private LibraryIdiomFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ForEachBlock(statements, [](Statements &block) {
            for (const auto &statement : block)
                if (const auto *loop = EndlessLoop(statement)) {
                    Untangle(loop->body->body);
                    TrimTail(loop->body->body);
                }
        });
        SplitCounters(statements);
        while (FoldCounted(statements))
            ;
    }

  private:
    using Statements = std::vector<std::shared_ptr<Statement>>;
    using Expr = std::shared_ptr<Expression>;

    // `for counter = first, bound, step do body end` in place of a loop counting from the declaration
    struct Counted {
        std::shared_ptr<Statement> loop;
        // the declaration, and the steps ahead of the loop
        Statements dropped;
        Expr counter, first, bound, step;
        // the body has the step first, or else last, and may end in the exit
        size_t head = 0, tail = 0;
        // what reads the counter once the loop ended, and what it holds then
        std::vector<const ASTNode *> reads;
        Expr final;
    };

    const Fission::ScopeMap *m_map = nullptr;
    boost::unordered_flat_map<const ASTNode *, Expr> m_replaced;
    std::vector<Expr> m_kept;

    static const WhileStatementNode *EndlessLoop(const std::shared_ptr<Statement> &statement) {
        const auto *loop = NodeAs<WhileStatementNode>(statement);
        const auto always = loop && loop->body ? AsLiteral<BooleanLiteralNode>(loop->condition) : nullptr;
        return always && always->value ? loop : nullptr;
    }

    static bool Exits(const Statements &body) {
        return !body.empty() && (NodeCast<ReturnStatementNode>(body.back()) || NodeCast<BreakStatementNode>(body.back()) ||
                                 NodeCast<ContinueStatementNode>(body.back()));
    }

    static bool Bare(const std::shared_ptr<IfStatementNode> &branch) {
        return branch && branch->condition && branch->thenBranch && (!branch->elseBranch || branch->elseBranch->body.empty());
    }

    static std::shared_ptr<IfStatementNode> Guard(std::shared_ptr<Expression> condition, Statements body) {
        auto guard = Fission::MakeShared<IfStatementNode>();
        guard->condition = std::move(condition);
        guard->thenBranch = Fission::MakeShared<BlockStatementNode>();
        guard->thenBranch->body = std::move(body);
        return guard;
    }

    // whether `statements` hold a jump of the given kind out of a pass of the loop whose body they are
    static bool Jumps(const Statements &statements, const ASTNodeKind kind) {
        return std::ranges::any_of(statements, [&](const auto &statement) {
            if (!statement)
                return false;
            if (statement->nodeKind == kind)
                return true;
            const auto *branch = NodeAs<IfStatementNode>(statement);
            const auto *block = NodeAs<BlockStatementNode>(statement);
            return (block && Jumps(block->body, kind)) || (branch && ((branch->thenBranch && Jumps(branch->thenBranch->body, kind)) ||
                                                                      (branch->elseBranch && Jumps(branch->elseBranch->body, kind))));
        });
    }

    // a `break` or `continue` of the loop whose body `statements` is
    static bool LeavesLoop(const Statements &statements) {
        return Jumps(statements, ASTNodeKind::BreakStatement) || Jumps(statements, ASTNodeKind::ContinueStatement);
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
            body.push_back(Guard(Fission::MakeShared<BinaryExpressionNode>("or", branch->condition, Fission::Conditions::Inverted(inner->condition)), std::move(tail)));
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
        body.back() = Guard(Fission::Conditions::Inverted(skip->condition), {Fission::MakeShared<BreakStatementNode>()});
    }

    // `left += by`, where a subtraction adds the negated number
    struct Step {
        Expr left;
        double by = 0;
    };

    static Step StepOf(const std::shared_ptr<Statement> &statement) {
        const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
        const auto compound = wrapped ? NodeCast<CompoundBinaryExpressionNode>(wrapped->expression) : NodeCast<CompoundBinaryExpressionNode>(statement);
        const auto by = compound && (compound->op == "+" || compound->op == "-") ? Literal(compound->right) : std::nullopt;
        return by ? Step{compound->left, compound->op == "+" ? *by : -*by} : Step{};
    }

    // the variable `statement` adds one to
    static Expr Increment(const std::shared_ptr<Statement> &statement) {
        auto step = StepOf(statement);
        return step.by == 1 ? step.left : nullptr;
    }

    // an integer every count of which up to it is exact
    static bool IsCount(const double number) { return number == std::floor(number) && std::abs(number) < 2147483648.0; }

    static Expr Number(const double value) { return Fission::MakeShared<NumberLiteralNode>(value); }

    // `counter <= bound`, however it is written; `strict` when it is `<`, and with `>` for these when `down`
    struct Limit {
        Expr bound;
        bool strict = false;
    };

    // of `condition`, or of its opposite when `ends`
    [[nodiscard]] Limit LimitOf(const Expr &condition, const uint32_t counter, const bool down, const bool ends) const {
        const auto operand = Fission::Conditions::NotOperand(condition);
        const bool negated = (operand != nullptr) != ends;
        const auto test = NodeCast<BinaryExpressionNode>(operand ? operand : condition);
        if (!test || (test->op != "<" && test->op != "<=" && test->op != ">" && test->op != ">="))
            return {};
        const bool onLeft = m_map->Of(test->left) == counter;
        if (!onLeft && m_map->Of(test->right) != counter)
            return {};
        const bool below = (test->op.front() == '<') == (onLeft != negated);
        if (below == down)
            return {};
        return {onLeft ? test->right : test->left, (test->op.size() == 1) != negated};
    }

    // the step a `while` or `repeat` ends each pass with
    static Step LastStep(const std::shared_ptr<Statement> &statement) {
        const auto *loop = NodeAs<WhileStatementNode>(statement);
        const auto *repeat = NodeAs<RepeatStatementNode>(statement);
        const auto body = loop ? loop->body : repeat ? repeat->body : nullptr;
        return body && !body->body.empty() ? StepOf(body->body.back()) : Step{};
    }

    // Each number a block gives a counter it declares starts a variable of its own: nothing past there reads the old value.
    void SplitCounters(Statements &statements) {
        const Fission::ScopeMap map{statements};
        ForEachBlock(statements, [&](Statements &block) {
            boost::unordered_flat_set<uint32_t> counters;
            for (const auto &statement : block)
                if (const uint32_t counter = map.Of(LastStep(statement).left); counter != Fission::ScopeMap::kNone && map.IsPrivate(counter) &&
                                                                               !map.Bindings()[counter].exported)
                    counters.insert(counter);
            if (counters.empty())
                return;
            boost::unordered_flat_set<const Statement *> own;
            for (const auto &statement : block)
                own.insert(statement.get());
            for (auto &statement : block) {
                const auto *store = NodeAs<AssignmentStatementNode>(statement);
                if (!store || !store->extraLeft.empty() || !store->extraRight.empty() || !Literal(store->right))
                    continue;
                if (const uint32_t counter = map.Of(store->left); counters.contains(counter) && own.contains(map.Bindings()[counter].declaration))
                    statement = Fission::MakeShared<VariableDeclarationNode>(store->left, store->right);
            }
        });
    }

    // `local i = a; while i <= n do S; i += k end`, with no `continue` in S past the step and `i` read by no closure; or a
    // `repeat` whose first pass passes the test too
    [[nodiscard]] std::optional<Counted> SteppedLoop(const Statements &statements, const size_t at) const {
        const auto step = LastStep(statements[at]);
        const uint32_t counter = m_map->Of(step.left);
        const auto span = m_map->SpanOf(statements[at].get()), last = m_map->SpanOf(statements.back().get());
        if (counter == Fission::ScopeMap::kNone || step.by == 0 || !IsCount(step.by) || !m_map->IsPrivate(counter) || !span || !last)
            return std::nullopt;
        const auto *repeat = NodeAs<RepeatStatementNode>(statements[at]);
        const auto *loop = NodeAs<WhileStatementNode>(statements[at]);
        const Statements &body = repeat ? repeat->body->body : loop->body->body;
        if (Jumps(body, ASTNodeKind::ContinueStatement))
            return std::nullopt;
        const auto limit = LimitOf(repeat ? repeat->condition : loop->condition, counter, step.by < 0, repeat != nullptr);
        const auto fixed = Literal(limit.bound);
        if (!limit.bound || (fixed ? !IsCount(*fixed) : limit.strict || !SteadyBound(statements, at, limit.bound, *span)))
            return std::nullopt;

        const auto &variable = m_map->Bindings()[counter];
        const auto ahead = statements.begin() + static_cast<std::ptrdiff_t>(at);
        const auto declared =
            std::find_if(statements.begin(), ahead, [&](const auto &candidate) { return candidate && candidate.get() == variable.declaration; });
        const auto declaration = declared == ahead ? nullptr : NodeCast<VariableDeclarationNode>(*declared);
        auto first = declaration ? Literal(declaration->value) : std::nullopt;
        if (!first || declaration->bConst || declaration->bExported || !declaration->extraIdentifiers.empty() || !declaration->extraValues.empty())
            return std::nullopt;
        Counted counted;
        counted.loop = statements[at];
        counted.dropped = {*declared};
        counted.counter = declaration->identifier;
        for (auto between = declared + 1; between != ahead; ++between) {
            const auto place = m_map->SpanOf(between->get());
            if (const auto earlier = StepOf(*between); m_map->Of(earlier.left) == counter) {
                *first += earlier.by;
                counted.dropped.push_back(*between);
            } else if (*between && (!place || m_map->NamedIn(counter, *place)))
                return std::nullopt;
        }
        if (!IsCount(*first) || variable.writes != counted.dropped.size())
            return std::nullopt;

        bool readable = true;
        m_map->ForEachIn(counter, {span->end, variable.end}, [&](const Fission::ScopeMap::Occurrence &read) {
            readable = readable && fixed && read.at < last->end && read.use == Fission::ScopeMap::Use::Value;
            counted.reads.push_back(read.node);
        });
        if (!readable || (!counted.reads.empty() && Jumps(body, ASTNodeKind::BreakStatement)))
            return std::nullopt;
        counted.first = Number(*first);
        counted.step = Number(step.by);
        counted.bound = limit.bound;
        if (fixed) {
            const double end = limit.strict ? *fixed - (step.by < 0 ? -1 : 1) : *fixed;
            const double passes = std::max(0.0, std::floor((end - *first) / step.by) + 1);
            if (repeat && passes == 0)
                return std::nullopt;
            counted.bound = limit.strict ? Number(end) : limit.bound;
            counted.final = Number(*first + passes * step.by);
        } else if (repeat && (step.by < 0 || *first > 1))
            return std::nullopt;
        counted.tail = 1;
        return counted;
    }

    // the bound of `counter >= bound` or `bound <= counter`
    [[nodiscard]] Expr Reached(Expr condition, const uint32_t counter) const {
        bool negated = false;
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ") {
            condition = unary->operand;
            negated = true;
        }
        const auto test = NodeCast<BinaryExpressionNode>(condition);
        if (!test)
            return nullptr;
        if (test->op == (negated ? "<" : ">=") && m_map->Of(test->left) == counter)
            return test->right;
        if (test->op == (negated ? ">" : "<=") && m_map->Of(test->right) == counter)
            return test->left;
        return nullptr;
    }

    // the bound of `if counter >= bound then break end`
    [[nodiscard]] Expr Bound(const std::shared_ptr<Statement> &statement, const uint32_t counter) const {
        const auto exit = NodeCast<IfStatementNode>(statement);
        if (!Bare(exit) || exit->thenBranch->body.size() != 1 || !NodeCast<BreakStatementNode>(exit->thenBranch->body.front()))
            return nullptr;
        return Reached(exit->condition, counter);
    }

    static bool MathCall(const Expr &expression, const char *function, size_t arguments) {
        const auto call = NodeCast<CallExpressionNode>(expression);
        const auto member = call ? NodeCast<MemberExpressionNode>(call->callee) : nullptr;
        const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        return key && key->value == function && IsGlobal(member->table, "math") && call->arguments.size() == arguments;
    }

    // `expression` is an integer of at least one or +inf, never NaN
    [[nodiscard]] bool Integral(const Expr &expression, const Path &path) const {
        if (const auto range = RangeOf(expression, path); range && range->integer && range->lo >= 1)
            return true;
        if (!m_map->LibraryIsFixed("math") || !MathCall(expression, "max", 2))
            return false;
        const auto &arguments = NodeCast<CallExpressionNode>(expression)->arguments;
        const auto least = Literal(arguments.front());
        const auto &rest = arguments.back();
        return least && *least >= 1 && std::floor(*least) == *least &&
               (MathCall(rest, "floor", 1) || MathCall(rest, "ceil", 1) || Integral(rest, path));
    }

    // whether the loop at `at` may read `bound`, a local, once ahead of itself instead of on each pass
    [[nodiscard]] bool SteadyBound(const Statements &statements, const size_t at, const Expr &bound, const Fission::ScopeMap::Span &loop) const {
        const uint32_t limit = m_map->Of(bound);
        if (limit == Fission::ScopeMap::kNone || !m_map->IsConstant(limit) || !m_map->MeansTheSameAt(bound, loop.begin))
            return false;
        const auto &variable = m_map->Bindings()[limit];
        Path here = m_path;
        here.emplace_back(&statements, at);
        const auto found = Resolve(variable.name, here);
        return found && !found->loop && found->value && (*found->path.back().first)[found->path.back().second].get() == variable.declaration &&
               Integral(found->value, found->path);
    }

    // `local i = 0` ahead of a loop whose body opens `i += 1` and ends once `i >= n`, with nothing else leaving it, and `i` read by
    // no closure: `for i = 1, n do ... end`, after which `i` reads `n`
    [[nodiscard]] std::optional<Counted> CountedLoop(const Statements &statements, const size_t at) const {
        const auto &statement = statements[at];
        const auto *repeat = NodeAs<RepeatStatementNode>(statement);
        const auto *endless = EndlessLoop(statement);
        const auto body = repeat ? repeat->body : endless ? endless->body : nullptr;
        if (!body || body->body.size() < (repeat ? 1u : 2u))
            return std::nullopt;
        const uint32_t counter = m_map->Of(Increment(body->body.front()));
        const auto loop = m_map->SpanOf(statement.get());
        if (counter == Fission::ScopeMap::kNone || !loop)
            return std::nullopt;
        const auto &variable = m_map->Bindings()[counter];
        const auto bound = repeat ? Reached(repeat->condition, counter) : Bound(body->body.back(), counter);
        if (!bound || !m_map->IsPrivate(counter) || variable.writes != 1 || LeavesLoop({body->body.begin() + 1, body->body.end() - (repeat ? 0 : 1)}))
            return std::nullopt;

        const auto ahead = statements.begin() + static_cast<std::ptrdiff_t>(at);
        const auto declared =
            std::find_if(statements.begin(), ahead, [&](const auto &candidate) { return candidate && candidate.get() == variable.declaration; });
        const auto declaration = declared == ahead ? nullptr : NodeCast<VariableDeclarationNode>(*declared);
        const auto start = declaration ? m_map->SpanOf(declaration.get()) : std::nullopt;
        if (!start || declaration->bConst || declaration->bExported || !declaration->extraIdentifiers.empty() || !declaration->extraValues.empty() ||
            Literal(declaration->value) != 0 || m_map->NamedIn(counter, {start->end, loop->begin}))
            return std::nullopt;

        const auto fixed = Literal(bound);
        if (!(fixed && *fixed >= 1 && *fixed == std::floor(*fixed) && *fixed < 2147483648.0) && !SteadyBound(statements, at, bound, *loop))
            return std::nullopt;

        Counted counted{statement, {*declared}, declaration->identifier, Number(1), bound, Number(1), 1, repeat ? 0u : 1u, {}, bound};
        const auto last = m_map->SpanOf(statements.back().get());
        bool readable = last.has_value();
        // an enclosing `until` reads the counter outside this block
        m_map->ForEachIn(counter, {loop->end, variable.end}, [&](const Fission::ScopeMap::Occurrence &read) {
            readable = readable && read.at < last->end && (fixed ? read.use == Fission::ScopeMap::Use::Value : m_map->MeansTheSameAt(bound, read.at));
            counted.reads.push_back(read.node);
        });
        return readable ? std::optional{std::move(counted)} : std::nullopt;
    }

    // whether any loop was folded; everything is decided before anything changes
    bool FoldCounted(Statements &statements) {
        std::vector<Counted> found;
        {
            const Fission::ScopeMap map{statements};
            m_map = &map;
            CheckLibraries(map);
            ForEachBlock(statements, [&](Statements &block) {
                for (size_t at = 0; at < block.size(); ++at)
                    if (auto counted = CountedLoop(block, at); counted || (counted = SteppedLoop(block, at)))
                        found.push_back(std::move(*counted));
            });
            m_map = nullptr;
        }
        if (found.empty())
            return false;
        boost::unordered_flat_map<const Statement *, const Counted *> loops;
        boost::unordered_flat_set<const Statement *> dropped;
        for (const auto &counted : found) {
            loops.emplace(counted.loop.get(), &counted);
            for (const auto &gone : counted.dropped)
                dropped.insert(gone.get());
            for (const auto *read : counted.reads)
                m_replaced.emplace(read, counted.final);
        }
        ForEachBlock(statements, [&](Statements &block) {
            for (auto &statement : block) {
                const auto fold = loops.find(statement.get());
                if (fold == loops.end())
                    continue;
                const Counted &counted = *fold->second;
                auto body = Fission::MakeShared<BlockStatementNode>();
                const auto *repeat = NodeAs<RepeatStatementNode>(statement);
                const Statements &all = repeat ? repeat->body->body : NodeAs<WhileStatementNode>(statement)->body->body;
                body->body = {all.begin() + static_cast<std::ptrdiff_t>(counted.head), all.end() - static_cast<std::ptrdiff_t>(counted.tail)};
                statement = Fission::MakeShared<ForNumericNode>(counted.counter, counted.first, counted.step, counted.bound, body);
            }
            std::erase_if(block, [&](const auto &statement) { return dropped.contains(statement.get()); });
        });
        m_replaced.clear();
        m_kept.clear();
        return true;
    }

    template <typename Visit> void Enter(const Expr &slot, const Visit &visit) {
        if (!slot)
            return;
        if (const auto replaced = m_replaced.find(slot.get()); replaced != m_replaced.end()) {
            m_kept.push_back(slot);
            // the traversal hands out each operand slot of a node it owns as const
            const_cast<Expr &>(slot) = CloneExpression(replaced->second);
            return;
        }
        if (const auto closure = NodeCast<FunctionDeclarationNode>(slot)) {
            if (!closure->lpFunctionBody)
                return;
            auto path = std::exchange(m_path, {});
            ForEachBlock(closure->lpFunctionBody->body, visit);
            m_path = std::move(path);
            return;
        }
        ForEachSubExpression(slot, [&](const Expr &child) { Enter(child, visit); });
    }

    // calls `visit(block)` for each block of the program, inner ones first
    template <typename Visit> void ForEachBlock(Statements &statements, const Visit &visit) {
        for (size_t index = 0; index < statements.size(); ++index) {
            Fission::CheckDecompileDeadline();
            const auto statement = statements[index];
            if (!statement)
                continue;
            m_path.emplace_back(&statements, index);
            ForEachStatementExpression(statement, [&](const Expr &slot) { Enter(slot, visit); });
            if (const auto standalone = AsExpression(statement))
                Enter(standalone, visit);
            ForEachChildBlock(statement, [&](Statements &nested) { ForEachBlock(nested, visit); });
            m_path.pop_back();
        }
        visit(statements);
    }
};
