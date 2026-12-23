// Removes constant-controlled loops whose effects only reach locals dead after the loop.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Analysis/KnownValues.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/WriteOnlyLocalEliminator.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>

// Expressions stay as they are and a changed statement is a new node, so one map serves a whole round.
class KnownLoopCleaner : Fission::KnownValues {
  public:
    // `flattened`: a loop that ever switches on a variable is an obfuscator's; without `reshapes` a loop goes or stays as it is
    explicit KnownLoopCleaner(const bool flattened = false, const bool reshapes = true) : m_flattened(flattened), m_reshapes(reshapes) {}

    // whether anything changed
    bool Run(std::vector<std::shared_ptr<Statement>> &statements) {
        int round = 0;
        while (round < kMaxRounds && CountStatements(statements) <= kMaxStatements && Clean(statements))
            ++round;
        if (!m_tested.empty())
            WriteOnlyLocalEliminator{std::exchange(m_tested, {})}.Run(statements);
        m_replaced.clear();
        return round != 0;
    }

  private:
    using Block = std::shared_ptr<BlockStatementNode>;

    static constexpr int kMaxRounds = 4;
    static constexpr size_t kMaxStatements = 3000;
    static constexpr int kMaxPasses = 64;
    static constexpr int kMaxSteps = 2048;
    static constexpr uint32_t kMaxTurns = 512;
    static constexpr size_t kMaxUnrolled = 20000;

    // a statement on the way down to the one being cleaned
    struct Frame {
        const Body *block = nullptr;
        size_t index = 0;
    };

    using NameSet = boost::unordered_flat_set<std::string>;
    using StatementSet = boost::unordered_flat_set<const Statement *>;

    bool m_flattened, m_reshapes;
    std::optional<Fission::EffectModel> m_model;
    // a result the loop computes may be written out in a function the source did not name
    bool m_foldsResults = false;
    // loops keep their shape
    bool m_plain = false;
    std::vector<Frame> m_path;
    // the declarations of what loops cleaned away read, and the statements they and others were in, whose addresses stay theirs
    StatementSet m_tested;
    std::vector<Body> m_replaced;

    static size_t CountStatements(const Body &body) {
        size_t count = 0;
        for (const auto &statement : body) {
            if (!statement)
                continue;
            ++count;
            if (const auto *function = NodeAs<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
                count += CountStatements(function->lpFunctionBody->body);
            ForEachChildBlock(statement, [&](const Body &nested) { count += CountStatements(nested); });
        }
        return count;
    }

    // One pass over every function, inner ones first; whether anything changed.
    bool Clean(Body &root) {
        Load(root);
        const size_t before = m_replaced.size();
        for (auto index = static_cast<uint32_t>(m_map->Functions().size()); index-- > 0;) {
            const auto *function = m_map->Functions()[index].node;
            if (function && !function->lpFunctionBody)
                continue;
            Body &body = function ? function->lpFunctionBody->body : root;
            m_function = index;
            m_model.emplace(*m_map, index);
            m_foldsResults = function && (function->functionName.empty() || function->bAnonymousInSource || function->bAnonymousInline);
            m_path.clear();
            State state;
            Body out;
            Transform(body, 0, body.size(), state, out);
            if (out != body)
                m_replaced.push_back(std::exchange(body, std::move(out)));
        }
        m_model.reset();
        m_map.reset();
        return m_replaced.size() != before;
    }

    static bool IsJump(const Stmt &statement) {
        return statement && (statement->nodeKind == ASTNodeKind::BreakStatement || statement->nodeKind == ASTNodeKind::ContinueStatement);
    }

    static bool IsReturn(const Stmt &statement) { return statement && statement->nodeKind == ASTNodeKind::ReturnExpression; }

    static bool IsTrue(const Expr &expression) {
        const auto literal = AsLiteral<BooleanLiteralNode>(expression);
        return literal && literal->value;
    }

    // the last statement that does something; the size when none does
    static size_t LastIndex(const Body &body) {
        for (size_t index = body.size(); index-- > 0;)
            if (!IsNoop(body[index]))
                return index;
        return body.size();
    }

    // whether nothing put after the statements would run
    static bool Leaves(const Body &body) {
        const size_t at = LastIndex(body);
        if (at == body.size())
            return false;
        if (IsJump(body[at]) || IsReturn(body[at]))
            return true;
        if (const auto *block = NodeAs<BlockStatementNode>(body[at]))
            return Leaves(block->body);
        const auto *branch = NodeAs<IfStatementNode>(body[at]);
        return branch && branch->thenBranch && branch->elseBranch && Leaves(branch->thenBranch->body) && Leaves(branch->elseBranch->body);
    }

    // a `break` or `continue` of the loop around the statements
    static bool HasOwnJump(const Body &body, const size_t from, const size_t to) {
        for (size_t index = from; index < to; ++index) {
            bool jumps = IsJump(body[index]);
            if (!IsLoopStatement(body[index]))
                ForEachChildBlock(body[index], [&](const Body &nested) { jumps = jumps || HasOwnJump(nested, 0, nested.size()); });
            if (jumps)
                return true;
        }
        return false;
    }

    static size_t ControlsOf(const Expr &expression) {
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression))
            return function->lpFunctionBody ? Controls(function->lpFunctionBody->body, 0, function->lpFunctionBody->body.size()) : 0;
        size_t count = 0;
        ForEachSubExpression(expression, [&](const Expr &child) { count += ControlsOf(child); });
        return count;
    }

    // the branches, loops and breaks a reader of the statements meets
    static size_t Controls(const Body &body, const size_t from, const size_t to) {
        size_t count = 0;
        for (size_t index = from; index < to; ++index) {
            const auto &statement = body[index];
            if (!statement)
                continue;
            if (const auto expression = AsExpression(statement)) {
                count += ControlsOf(expression);
                continue;
            }
            if (statement->nodeKind == ASTNodeKind::IfStatement || statement->nodeKind == ASTNodeKind::BreakStatement || IsLoopStatement(statement))
                ++count;
            ForEachStatementExpression(statement, [&](const Expr &expression) { count += ControlsOf(expression); });
            ForEachChildBlock(statement, [&](const Body &nested) { count += Controls(nested, 0, nested.size()); });
        }
        return count;
    }

    // whether the statements declare something for what follows them
    static bool Declares(const Body &body) {
        return std::ranges::any_of(body, [](const Stmt &statement) {
            const Stmt inner = Unwrapped(statement);
            if (const auto *function = NodeAs<FunctionDeclarationNode>(inner))
                return function->bIsLocalDeclaration || function->bExported;
            if (const auto *type = NodeAs<ClassDeclarationNode>(inner))
                return type->bLocal || type->bExported;
            if (const auto *call = NodeAs<CallExpressionNode>(inner))
                return call->bIsLocalDeclaration && !call->rets.empty();
            if (const auto *call = NodeAs<NameCallExpressionNode>(inner))
                return call->bIsLocalDeclaration && !call->rets.empty();
            if (const auto *block = NodeAs<BlockStatementNode>(inner))
                return !block->bEmitAsDoBlock && Declares(block->body);
            return inner && inner->nodeKind == ASTNodeKind::VariableDeclaration;
        });
    }

    static Block WithBody(const BlockStatementNode &block, Body body) {
        auto copy = Fission::MakeShared<BlockStatementNode>(block);
        copy->body = std::move(body);
        return copy;
    }

    template <typename Node> static std::shared_ptr<Node> Placed(std::shared_ptr<Node> node, const Statement &from) {
        node->originPc = from.originPc;
        node->inlineSource = from.inlineSource;
        node->sourceLine = from.sourceLine;
        return node;
    }

    // the body of a loop whose passes can be told ahead
    static const Body *CountableBody(const Stmt &statement) {
        const BlockStatementNode *body = nullptr;
        if (const auto *loop = NodeAs<WhileStatementNode>(statement))
            body = loop->body.get();
        else if (const auto *repeat = NodeAs<RepeatStatementNode>(statement))
            body = repeat->body.get();
        else if (const auto *numeric = NodeAs<ForNumericNode>(statement))
            body = numeric->lpLoopBody.get();
        return body ? &body->body : nullptr;
    }

    const Stmt &OwnerAt(const size_t level) const { return (*m_path[level - 1].block)[m_path[level - 1].index]; }

    // whether an `until` sees the locals beside the statement being cleaned
    [[nodiscard]] bool InRepeatScope() const {
        for (size_t level = m_path.size(); level-- > 1;) {
            const auto &owner = OwnerAt(level);
            if (owner->nodeKind == ASTNodeKind::RepeatStatement)
                return true;
            if (const auto *block = NodeAs<BlockStatementNode>(owner); !block || block->bEmitAsDoBlock)
                return false;
        }
        return false;
    }

    // puts what stood in a block of its own among the statements around it
    void Splice(Body piece, Body &out) const {
        if (Declares(piece) && (!Leaves(piece) || InRepeatScope())) {
            auto scope = Fission::MakeShared<BlockStatementNode>();
            scope->body = std::move(piece);
            scope->bEmitAsDoBlock = true;
            out.push_back(std::move(scope));
            return;
        }
        out.insert(out.end(), std::make_move_iterator(piece.begin()), std::make_move_iterator(piece.end()));
    }

    // appends what `block[from, to)` comes to, run from `state`
    void Transform(const Body &block, const size_t from, const size_t to, State &state, Body &out) {
        for (size_t index = from; index < to; ++index) {
            Fission::CheckDecompileDeadline();
            if (!block[index])
                continue;
            if (!IsNoop(block[index]) && Leaves(out))
                return;
            m_path.push_back({&block, index});
            TransformStatement(block[index], state, out);
            m_path.pop_back();
        }
    }

    // the same for a block nested in statement `at` of `body`
    void TransformNested(const Body &body, const size_t at, const Body &nested, const size_t to, State &state, Body &out) {
        m_path.push_back({&body, at});
        Transform(nested, 0, to, state, out);
        m_path.pop_back();
    }

    // the block with what it comes to; itself when that is what it holds
    Block Cleaned(const Block &block, State &state) {
        if (!block)
            return nullptr;
        Body out;
        Transform(block->body, 0, block->body.size(), state, out);
        return out == block->body ? block : WithBody(*block, std::move(out));
    }

    void TransformStatement(const Stmt &statement, State &state, Body &out) {
        if (IsLoopStatement(statement)) {
            TransformLoop(statement, state, out);
        } else if (const auto *branch = NodeAs<IfStatementNode>(statement)) {
            TransformBranch(statement, *branch, state, out);
        } else if (const auto *block = NodeAs<BlockStatementNode>(statement)) {
            Body piece;
            Transform(block->body, 0, block->body.size(), state, piece);
            if (!piece.empty())
                out.push_back(piece == block->body ? statement : Stmt(WithBody(*block, std::move(piece))));
        } else {
            Step(statement, state);
            out.push_back(statement);
        }
    }

    void TransformBranch(const Stmt &statement, const IfStatementNode &branch, State &state, Body &out) {
        if (const auto test = Evaluate(branch.condition, state)) {
            Body piece;
            if (const auto &arm = Truthy(*test) ? branch.thenBranch : branch.elseBranch)
                Transform(arm->body, 0, arm->body.size(), state, piece);
            Splice(std::move(piece), out);
            return;
        }
        HandOut(branch.condition, state);
        State other = state;
        const Block then = Cleaned(branch.thenBranch, state), otherwise = Cleaned(branch.elseBranch, other);
        if (then && Leaves(then->body))
            state = std::move(other);
        else if (!otherwise || !Leaves(otherwise->body))
            Meet(state, other);
        if (then == branch.thenBranch && otherwise == branch.elseBranch) {
            out.push_back(statement);
            return;
        }
        auto copy = Fission::MakeShared<IfStatementNode>(branch);
        copy->thenBranch = then;
        copy->elseBranch = otherwise;
        out.push_back(std::move(copy));
    }

    void TransformLoop(const Stmt &statement, State &state, Body &out) {
        const auto span = m_map->SpanOf(statement.get());
        if (!span) {
            state.Clear();
            out.push_back(statement);
            return;
        }
        if (NeverRuns(statement, state))
            return;
        if (!m_plain) {
            if (Remove(statement, *span, state, out) || RunOnce(statement, state, out)) {
                NoteTested(*span);
                return;
            }
            if (const auto *loop = NodeAs<WhileStatementNode>(statement); loop && loop->body && m_reshapes) {
                const bool endless = IsTrue(loop->condition);
                if (endless && (EndInReturn(*loop, *span, state, out) || CountToReturn(*loop, *span, state, out) || EndInBreak(*loop, *span, state, out)))
                    return;
                if (Unroll(statement, *loop, *span, state, out)) {
                    NoteTested(*span);
                    return;
                }
                if (endless && (TakeOutInner(*loop, *span, state, out) || TestFirst(*loop, *span, state, out)))
                    return;
            }
        }
        KeepLoop(statement, *span, state, out);
    }

    // the variables read in the piece but to work out what they hold next
    void NoteTested(const Span &span) {
        const auto &all = m_map->Occurrences();
        for (auto at = std::ranges::lower_bound(all, span.begin, {}, &Map::Occurrence::at); at != all.end() && at->at < span.end; ++at) {
            if (at->binding == Map::kNone || at->access != Map::Access::Read)
                continue;
            const auto &variable = m_map->Bindings()[at->binding];
            const auto *store = at->statement && at->statement->nodeKind == ASTNodeKind::AssignmentStatement ? static_cast<const AssignmentStatementNode *>(at->statement) : nullptr;
            if (variable.declaration && !(store && m_map->Of(store->left) == at->binding))
                m_tested.insert(variable.declaration);
        }
    }

    // cleans a loop's body for a pass no matter which
    void KeepLoop(const Stmt &statement, const Span &span, State &state, Body &out) {
        Forget(span, state);
        State inside = state;
        const auto rebuilt = [&]<typename Loop>(const Loop &loop, Block Loop::*slot) -> Stmt {
            const Block body = Cleaned(loop.*slot, inside);
            if (body == loop.*slot)
                return statement;
            auto copy = Fission::MakeShared<Loop>(loop);
            (*copy).*slot = body;
            return copy;
        };
        switch (statement->nodeKind) {
        case ASTNodeKind::WhileStatement:
            out.push_back(rebuilt(*NodeAs<WhileStatementNode>(statement), &WhileStatementNode::body));
            return;
        case ASTNodeKind::RepeatStatement:
            out.push_back(rebuilt(*NodeAs<RepeatStatementNode>(statement), &RepeatStatementNode::body));
            return;
        case ASTNodeKind::ForNumeric:
            out.push_back(rebuilt(*NodeAs<ForNumericNode>(statement), &ForNumericNode::lpLoopBody));
            return;
        case ASTNodeKind::ForGeneral:
            out.push_back(rebuilt(*NodeAs<ForGeneralNode>(statement), &ForGeneralNode::body));
            return;
        default:
            out.push_back(statement);
            return;
        }
    }

    struct Range {
        double from = 0, to = 0, step = 1;
        [[nodiscard]] bool Holds(const double at) const { return step > 0 ? at <= to : at >= to; }
    };

    [[nodiscard]] std::optional<Range> RangeOf(const ForNumericNode &loop, const State &state) const {
        const auto from = Evaluate(loop.startVariable, state), to = Evaluate(loop.maxIncreased, state);
        const auto step = loop.increaseBy ? Evaluate(loop.increaseBy, state) : std::optional{Value{1.0}};
        if (!from || !to || !step)
            return std::nullopt;
        const auto *a = std::get_if<double>(&*from), *b = std::get_if<double>(&*to), *c = std::get_if<double>(&*step);
        return a && b && c && *c != 0 ? std::optional{Range{*a, *b, *c}} : std::nullopt;
    }

    [[nodiscard]] bool NeverRuns(const Stmt &statement, const State &state) const {
        if (const auto *loop = NodeAs<WhileStatementNode>(statement)) {
            const auto test = Evaluate(loop->condition, state);
            return test && !Truthy(*test);
        }
        const auto *numeric = NodeAs<ForNumericNode>(statement);
        const auto range = numeric ? RangeOf(*numeric, state) : std::nullopt;
        return range && !range->Holds(range->from);
    }

    enum class Flow : uint8_t { Next, Break, Continue, Return, Unknown };

    Flow RunPass(const Body &body, State &state, int &steps) const {
        for (const auto &statement : body) {
            if (IsNoop(statement))
                continue;
            if (--steps < 0)
                return Flow::Unknown;
            if (IsJump(statement))
                return statement->nodeKind == ASTNodeKind::BreakStatement ? Flow::Break : Flow::Continue;
            if (const auto *block = NodeAs<BlockStatementNode>(statement)) {
                if (const Flow flow = RunPass(block->body, state, steps); flow != Flow::Next)
                    return flow;
            } else if (!Step(statement, state)) {
                return Flow::Unknown;
            }
        }
        return Flow::Next;
    }

    // Runs the loop to its end, each pass by `pass`: Next once it is done, Return when a pass leaves the function, Unknown when the
    // way through it, or that it ends, is not known.
    template <typename Pass> Flow RunLoop(const Stmt &statement, const Body &body, State &state, const Pass &pass) const {
        const auto *loop = NodeAs<WhileStatementNode>(statement);
        const auto *repeat = NodeAs<RepeatStatementNode>(statement);
        const auto *numeric = NodeAs<ForNumericNode>(statement);
        const auto range = numeric ? RangeOf(*numeric, state) : std::nullopt;
        if (numeric ? !range : !loop && !repeat)
            return Flow::Unknown;
        double at = range ? range->from : 0;
        for (int turn = 0; turn <= kMaxPasses; ++turn) {
            if (numeric) {
                if (!range->Holds(at))
                    return Flow::Next;
                Store(numeric->loopVariable, Number(at), state);
                at += range->step;
            }
            if (loop) {
                const auto test = Evaluate(loop->condition, state);
                if (!test)
                    return Flow::Unknown;
                if (!Truthy(*test))
                    return Flow::Next;
            }
            const Flow flow = pass(body, state);
            if (flow == Flow::Break)
                return Flow::Next;
            if (flow == Flow::Unknown || flow == Flow::Return)
                return flow;
            if (repeat) {
                const auto test = Evaluate(repeat->condition, state);
                if (!test)
                    return Flow::Unknown;
                if (Truthy(*test))
                    return Flow::Next;
            }
        }
        return Flow::Unknown;
    }

    // whether every step of the loop, and that it ends, is known; `state` is then what it leaves
    bool RunToEnd(const Stmt &statement, const Body &body, State &state) const {
        int steps = kMaxSteps;
        return RunLoop(statement, body, state, [&](const Body &pass, State &now) { return RunPass(pass, now, steps); }) == Flow::Next;
    }

    // Where control goes from the statements, whatever else they do; Unknown when that turns on a value not known.
    Flow Trace(const Body &body, State &state, int &steps) const {
        if (--steps < 0)
            return Flow::Unknown;
        for (const auto &statement : body) {
            if (IsNoop(statement))
                continue;
            if (--steps < 0)
                return Flow::Unknown;
            if (IsJump(statement))
                return statement->nodeKind == ASTNodeKind::BreakStatement ? Flow::Break : Flow::Continue;
            if (IsReturn(statement))
                return Flow::Return;
            const auto forget = [&] {
                if (const auto span = m_map->SpanOf(statement.get()))
                    Forget(*span, state);
                else
                    state.Clear();
            };
            Flow flow = Flow::Next;
            if (const auto *block = NodeAs<BlockStatementNode>(statement)) {
                flow = Trace(block->body, state, steps);
            } else if (const auto *branch = NodeAs<IfStatementNode>(statement)) {
                if (const auto test = Evaluate(branch->condition, state)) {
                    if (const auto &arm = Truthy(*test) ? branch->thenBranch : branch->elseBranch)
                        flow = Trace(arm->body, state, steps);
                } else if ((branch->thenBranch && HasOwnJump(branch->thenBranch->body, 0, branch->thenBranch->body.size())) ||
                           (branch->elseBranch && HasOwnJump(branch->elseBranch->body, 0, branch->elseBranch->body.size()))) {
                    return Flow::Unknown;
                } else {
                    forget();
                }
            } else if (IsLoopStatement(statement)) {
                const Body *inner = CountableBody(statement);
                State after = state;
                flow = inner ? RunLoop(statement, *inner, after, [&](const Body &pass, State &now) { return Trace(pass, now, steps); }) : Flow::Unknown;
                if (flow == Flow::Unknown) {
                    forget();
                    flow = Flow::Next;
                } else {
                    state = std::move(after);
                }
            } else {
                Step(statement, state);
            }
            if (flow != Flow::Next)
                return flow;
        }
        return Flow::Next;
    }

    // a constructor of the loop's own that makes the table as it is in the end
    [[nodiscard]] Expr ConstructorOf(const Body &body, const uint32_t binding, const Value &value) const {
        if (std::ranges::any_of(std::get<std::shared_ptr<const Table>>(value)->items, IsNil))
            return nullptr;
        for (const auto &statement : body) {
            const auto *assignment = NodeAs<AssignmentStatementNode>(statement);
            if (!assignment || !assignment->extraLeft.empty() || !assignment->extraRight.empty() || m_map->Of(assignment->left) != binding ||
                !AsLiteral<TableLiteralNode>(assignment->right))
                continue;
            if (const auto made = Evaluate(assignment->right, State{}); made && Same(*made, value))
                return CloneExpression(assignment->right);
        }
        return nullptr;
    }

    // Leaves only what a loop with known steps puts in variables read after it.
    bool Remove(const Stmt &loop, const Span &span, State &state, Body &out) const {
        const Body *body = CountableBody(loop);
        State after = state;
        if (!body || !RunToEnd(loop, *body, after))
            return false;
        const auto shares = [&](const uint32_t binding) { return IsShared(state, binding) || IsShared(after, binding); };
        std::vector<const Map::Occurrence *> changed;
        const auto &all = m_map->Occurrences();
        for (auto at = std::ranges::lower_bound(all, span.begin, {}, &Map::Occurrence::at); at != all.end() && at->at < span.end; ++at) {
            if (!Changes(*at))
                continue;
            if (at->binding == Map::kNone || !at->node || at->node->nodeKind != ASTNodeKind::IdentifierExpression ||
                (at->use == Map::Use::FieldWrite && shares(at->binding)))
                return false;
            if (!span.Holds(m_map->Bindings()[at->binding].begin) &&
                std::ranges::none_of(changed, [&](const Map::Occurrence *known) { return known->binding == at->binding; }))
                changed.push_back(&*at);
        }
        Body results;
        bool dropped = false, computes = false;
        for (const auto *occurrence : changed) {
            if (!LiveAfter(occurrence->binding)) {
                after.Erase(occurrence->binding);
                dropped = true;
                continue;
            }
            const auto *now = after.Find(occurrence->binding);
            if (!now)
                return false;
            if (const auto *before = state.Find(occurrence->binding); before && Same(*before, *now))
                continue;
            if (shares(occurrence->binding))
                return false;
            const Expr value = IsTable(*now) ? ConstructorOf(*body, occurrence->binding, *now) : LiteralOf(*now);
            if (!value)
                return false;
            computes = computes || (!IsTable(*now) && !m_map->Bindings()[occurrence->binding].captured);
            const auto &name = static_cast<const IdentifierExpressionNode *>(occurrence->node)->identifier;
            results.push_back(Fission::MakeShared<AssignmentStatementNode>(Fission::MakeShared<IdentifierExpressionNode>(name), value));
        }
        if (computes && !dropped && !m_foldsResults)
            return false;
        state = std::move(after);
        out.insert(out.end(), std::make_move_iterator(results.begin()), std::make_move_iterator(results.end()));
        return true;
    }

    // A loop that surely ends in its first pass is that pass.
    bool RunOnce(const Stmt &statement, State &state, Body &out) {
        const auto *loop = NodeAs<WhileStatementNode>(statement);
        const auto *repeat = NodeAs<RepeatStatementNode>(statement);
        const Body *body = CountableBody(statement);
        if ((!loop && !repeat) || !body)
            return false;
        if (loop) {
            const auto test = Evaluate(loop->condition, state);
            if (!test || !Truthy(*test))
                return false;
        }
        State after = state;
        int steps = kMaxSteps;
        const Flow flow = Trace(*body, after, steps);
        if (flow == Flow::Unknown)
            return false;
        if (flow == Flow::Next || flow == Flow::Continue) {
            const auto test = Evaluate(loop ? loop->condition : repeat->condition, after);
            if (!test || Truthy(*test) == (loop != nullptr))
                return false;
        }
        after = state;
        Body piece;
        Transform(*body, 0, body->size(), after, piece);
        TakeJump(piece);
        if (HasOwnJump(piece, 0, piece.size()))
            return false;
        state = std::move(after);
        Splice(std::move(piece), out);
        return true;
    }

    // Where `body[from, to)` lies; an empty piece lies nowhere. None when the map does not know a statement of it.
    [[nodiscard]] std::optional<Span> SpanOf(const Body &body, const size_t from, const size_t to) const {
        std::optional<Span> all = Span{};
        for (size_t index = from; index < to; ++index) {
            if (!body[index])
                continue;
            const auto span = m_map->SpanOf(body[index].get());
            if (!span)
                return std::nullopt;
            all = Span{all->end == 0 ? span->begin : all->begin, span->end};
        }
        return all;
    }

    // calls `visit(binding)` for each variable the piece declares for what follows it
    template <typename Visit> void ForEachDeclared(const Span &piece, Visit &&visit) const {
        const auto &all = m_map->Occurrences();
        for (auto at = std::ranges::lower_bound(all, piece.begin, {}, &Map::Occurrence::at); at != all.end() && at->at < piece.end; ++at)
            if (at->access == Map::Access::Declare && at->binding != Map::kNone && m_map->Bindings()[at->binding].end > piece.end)
                visit(at->binding);
    }

    // The declarations among `body[0, to)` that make a variable `later` names; none when a store cannot stand for each.
    [[nodiscard]] std::optional<StatementSet> Carried(const Body &body, const size_t to, const Span &piece, const Span &later) const {
        StatementSet carried;
        ForEachDeclared(piece, [&](const uint32_t binding) {
            if (m_map->NamedIn(binding, later))
                carried.insert(m_map->Bindings()[binding].declaration);
        });
        bool own = true;
        ForEachDeclared(piece, [&](const uint32_t binding) {
            own = own && (!carried.contains(m_map->Bindings()[binding].declaration) || m_map->IsPrivate(binding));
        });
        size_t found = 0;
        for (size_t index = 0; index < to && own; ++index)
            if (body[index] && carried.contains(body[index].get())) {
                ++found;
                own = AsStore(body[index]) != nullptr;
            }
        return own && found == carried.size() ? std::optional{std::move(carried)} : std::nullopt;
    }

    // whether the piece takes something from outside it that prints as one of `names`
    [[nodiscard]] bool TakesOneOf(const Span &piece, const NameSet &names) const {
        const auto &all = m_map->Occurrences();
        for (auto at = std::ranges::lower_bound(all, piece.begin, {}, &Map::Occurrence::at); at != all.end() && at->at < piece.end; ++at) {
            const bool outside = at->binding == Map::kNone || !piece.Holds(m_map->Bindings()[at->binding].begin);
            if (outside && names.contains(RestoreReservedNames(m_map->NameOf(*at))))
                return true;
        }
        return false;
    }

    // the declaration as a store into variables already there; null when there is no such store
    static Stmt AsStore(const Stmt &statement) {
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            if (declaration->bConst || declaration->bExported)
                return nullptr;
            const Expr value = declaration->value ? CloneExpression(declaration->value) : Expr(Fission::MakeShared<NilLiteralNode>());
            auto store = Fission::MakeShared<AssignmentStatementNode>(CloneExpression(declaration->identifier), value);
            for (const auto &name : declaration->extraIdentifiers)
                store->extraLeft.push_back(CloneExpression(name));
            for (const auto &extra : declaration->extraValues)
                store->extraRight.push_back(CloneExpression(extra));
            return Placed(std::move(store), *statement);
        }
        const Stmt copy = CloneStatement(statement);
        const Stmt inner = Unwrapped(copy);
        const auto unbound = [](auto *call) {
            if (!call || !call->bIsLocalDeclaration || call->bConst || call->rets.empty())
                return false;
            call->bIsLocalDeclaration = false;
            call->retTypes.clear();
            return true;
        };
        return unbound(NodeAs<CallExpressionNode>(inner)) || unbound(NodeAs<NameCallExpressionNode>(inner)) ? copy : nullptr;
    }

    // `local a, b` for what a declaration AsStore() takes declares
    static Stmt WithoutValue(const Stmt &statement) {
        const Stmt inner = Unwrapped(statement);
        std::vector<Expr> names;
        const auto *declaration = NodeAs<VariableDeclarationNode>(inner);
        if (declaration)
            names = Joined(declaration->identifier, declaration->extraIdentifiers);
        else if (const auto *call = NodeAs<CallExpressionNode>(inner))
            names = call->rets;
        else if (const auto *method = NodeAs<NameCallExpressionNode>(inner))
            names = method->rets;
        auto bare = Fission::MakeShared<VariableDeclarationNode>(CloneExpression(names.front()), Expr{});
        if (declaration && names.size() == 1) {
            bare->type = declaration->type;
            bare->bInferredType = declaration->bInferredType;
        }
        for (size_t index = 1; index < names.size(); ++index)
            bare->extraIdentifiers.push_back(CloneExpression(names[index]));
        return Placed(std::move(bare), *statement);
    }

    // The code of an endless loop around the one test it is left by.
    struct Exit {
        // the test is statement `at` of the loop's body
        size_t at = 0;
        // leaves when this holds
        Expr leave;
        // what a pass that stays runs after the test: [from, to) of the loop's body, or all of an arm of the test
        const Body *rest = nullptr;
        size_t from = 0, to = 0;
        // the arm that leaves, up to the `break` if it ends in one
        const Body *arm = nullptr;
        size_t armEnd = 0;
        // branches and loops the code before the test may have where the new loop holds it twice
        size_t controls = 0;
    };

    // `while true do P; if leave then E end; S end` is `repeat P until leave; E`, or `P; while not leave do S; P end; E` with
    // an S. A variable of P that is still named past where its scope would then end is declared ahead of the loop.
    bool MoveTest(const Stmt &statement, const Body &body, const Span &span, const Exit &exit, State &state, Body &out) {
        const auto before = SpanOf(body, 0, exit.at), rest = SpanOf(*exit.rest, exit.from, exit.to), arm = SpanOf(*exit.arm, 0, exit.armEnd);
        if (!before || !rest || !arm)
            return false;
        bool turns = false;
        for (size_t index = exit.from; index < exit.to; ++index)
            turns = turns || !IsNoop((*exit.rest)[index]);
        if (turns && Controls(body, 0, exit.at) > exit.controls)
            return false;
        // written out twice, the code before the test reads worse than the `break` it was
        if (turns && !m_flattened && std::any_of(body.begin(), body.begin() + static_cast<std::ptrdiff_t>(exit.at), [](const Stmt &at) { return !IsNoop(at); }))
            return false;
        const auto carried = Carried(body, exit.at, *before, turns ? Span{before->end, span.end} : *arm);
        if (!carried)
            return false;
        // names the code before the test makes, and those of variables that would then hide something from it
        NameSet own, hiding;
        bool distinct = true;
        ForEachDeclared(*before, [&](const uint32_t binding) {
            const auto &variable = m_map->Bindings()[binding];
            const std::string name = RestoreReservedNames(variable.name);
            distinct = own.insert(name).second && distinct;
            if (turns || carried->contains(variable.declaration))
                hiding.insert(name);
        });
        if (turns && before->end != 0)
            ForEachDeclared(*rest, [&](const uint32_t binding) {
                const std::string name = RestoreReservedNames(m_map->Bindings()[binding].name);
                distinct = distinct && !own.contains(name);
                hiding.insert(name);
            });
        if (!hiding.empty() && (!distinct || TakesOneOf(*before, hiding)))
            return false;

        Forget(span, state);
        Body prefix;
        Transform(body, 0, exit.at, state, prefix);
        if (Leaves(prefix)) {
            Splice(std::move(prefix), out);
            return true;
        }
        Body result;
        auto inner = Fission::MakeShared<BlockStatementNode>();
        if (turns) {
            State staying = state;
            if (exit.rest == &body)
                Transform(body, exit.from, exit.to, staying, inner->body);
            else
                TransformNested(body, exit.at, *exit.rest, exit.to, staying, inner->body);
            if (!Leaves(inner->body))
                for (const auto &part : prefix)
                    inner->body.push_back(carried->contains(part.get()) ? AsStore(part) : CloneStatement(part));
            auto loop = Fission::MakeShared<WhileStatementNode>();
            loop->condition = Fission::Conditions::Inverted(exit.leave);
            loop->body = inner;
            result = std::move(prefix);
            result.push_back(Placed(std::move(loop), *statement));
        } else {
            for (const auto &part : prefix) {
                const bool moves = carried->contains(part.get());
                if (moves)
                    result.push_back(WithoutValue(part));
                inner->body.push_back(moves ? AsStore(part) : part);
            }
            auto loop = Fission::MakeShared<RepeatStatementNode>();
            loop->condition = exit.leave;
            loop->body = inner;
            result.push_back(Placed(std::move(loop), *statement));
        }
        TransformNested(body, exit.at, *exit.arm, exit.armEnd, state, result);
        Splice(std::move(result), out);
        return true;
    }

    // A last test one of whose arms returns.
    bool EndInReturn(const WhileStatementNode &loop, const Span &span, State &state, Body &out) {
        static const Body kNothing{};
        const Body &body = loop.body->body;
        const size_t at = LastIndex(body);
        const auto *branch = at < body.size() ? NodeAs<IfStatementNode>(body[at]) : nullptr;
        if (!branch)
            return false;
        const Body &then = branch->thenBranch ? branch->thenBranch->body : kNothing, &otherwise = branch->elseBranch ? branch->elseBranch->body : kNothing;
        const auto returns = [](const Body &arm) { return !arm.empty() && IsReturn(arm[std::min(LastIndex(arm), arm.size() - 1)]); };
        const bool leavesThen = returns(then);
        if (leavesThen == returns(otherwise) || HasOwnJump(body, 0, at + 1))
            return false;
        Exit exit{at, leavesThen ? branch->condition : Fission::Conditions::Inverted(branch->condition)};
        exit.rest = leavesThen ? &otherwise : &then;
        exit.to = exit.rest->size();
        exit.arm = leavesThen ? &then : &otherwise;
        exit.armEnd = exit.arm->size();
        return MoveTest(CurrentStatement(), body, span, exit, state, out);
    }

    // `while true do i += 1; if i > n then return end; S end`, where nothing but counters move ahead of the test
    bool CountToReturn(const WhileStatementNode &loop, const Span &span, State &state, Body &out) {
        const Body &body = loop.body->body;
        size_t at = 0;
        while (at < body.size() && (IsNoop(body[at]) || IsStep(body[at])))
            ++at;
        const auto *branch = m_flattened && at != 0 && at < body.size() ? NodeAs<IfStatementNode>(body[at]) : nullptr;
        if (!branch || !branch->thenBranch || branch->elseBranch)
            return false;
        const Body &arm = branch->thenBranch->body;
        const size_t last = LastIndex(arm);
        if (last == arm.size() || !IsReturn(arm[last]) || HasOwnJump(body, 0, body.size()))
            return false;
        Exit exit{at, branch->condition};
        exit.rest = &body;
        exit.from = at + 1;
        exit.to = body.size();
        exit.arm = &arm;
        exit.armEnd = arm.size();
        return MoveTest(CurrentStatement(), body, span, exit, state, out);
    }

    // `local += number`
    [[nodiscard]] bool IsStep(const Stmt &statement) const {
        const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
        const auto step = wrapped ? NodeCast<CompoundBinaryExpressionNode>(wrapped->expression) : NodeCast<CompoundBinaryExpressionNode>(statement);
        return step && m_map->Of(step->left) != Map::kNone && AsLiteral<NumberLiteralNode>(step->right);
    }

    // `if leave then break end`, with nothing else leaving or cutting a pass short
    bool EndInBreak(const WhileStatementNode &loop, const Span &span, State &state, Body &out) {
        const Body &body = loop.body->body;
        for (size_t at = 0; at < body.size(); ++at) {
            const auto *branch = NodeAs<IfStatementNode>(body[at]);
            if (!branch || !branch->thenBranch || branch->elseBranch)
                continue;
            const Body &arm = branch->thenBranch->body;
            const auto first = std::ranges::find_if(arm, [](const Stmt &statement) { return !IsNoop(statement); });
            if (first == arm.end() || (*first)->nodeKind != ASTNodeKind::BreakStatement)
                continue;
            if (HasOwnJump(body, 0, at) || HasOwnJump(body, at + 1, body.size()))
                return false;
            Exit exit{at, branch->condition};
            exit.rest = &body;
            exit.from = at + 1;
            exit.to = body.size();
            exit.arm = &arm;
            exit.controls = 1;
            return MoveTest(CurrentStatement(), body, span, exit, state, out);
        }
        return false;
    }

    [[nodiscard]] const Stmt &CurrentStatement() const { return (*m_path.back().block)[m_path.back().index]; }

    // `while true do P; if c then E; break end end`, with c false at first and nothing of P's in c or E: `while not c do P end; E`
    bool TestFirst(const WhileStatementNode &loop, const Span &span, State &state, Body &out) {
        const Body &body = loop.body->body;
        const size_t at = LastIndex(body);
        const auto *branch = at < body.size() ? NodeAs<IfStatementNode>(body[at]) : nullptr;
        if (!branch || !branch->thenBranch || branch->elseBranch)
            return false;
        const Body &arm = branch->thenBranch->body;
        const size_t last = LastIndex(arm);
        if (last == arm.size() || arm[last]->nodeKind != ASTNodeKind::BreakStatement || HasOwnJump(body, 0, at) || HasOwnJump(arm, 0, last))
            return false;
        const auto first = Evaluate(branch->condition, state);
        const auto before = SpanOf(body, 0, at), test = m_map->SpanOf(branch);
        if (!first || Truthy(*first) || !before || !test)
            return false;
        bool apart = true;
        ForEachDeclared(*before, [&](const uint32_t binding) { apart = apart && !m_map->NamedIn(binding, *test); });
        if (!apart)
            return false;
        Forget(span, state);
        State inside = state;
        auto again = Placed(Fission::MakeShared<WhileStatementNode>(), *CurrentStatement());
        again->condition = Fission::Conditions::Inverted(branch->condition);
        again->body = Fission::MakeShared<BlockStatementNode>();
        Transform(body, 0, at, inside, again->body->body);
        out.push_back(std::move(again));
        Body left;
        TransformNested(body, at, arm, last, state, left);
        Splice(std::move(left), out);
        return true;
    }

    // `while true do if not c then A end; S end`, where c holds after A, is `while true do while c do S end; A end`
    bool TakeOutInner(const WhileStatementNode &loop, const Span &span, State &state, Body &out) {
        const Body &body = loop.body->body;
        const size_t at = static_cast<size_t>(std::ranges::find_if(body, [](const Stmt &statement) { return !IsNoop(statement); }) - body.begin());
        const auto *branch = m_flattened && at < body.size() ? NodeAs<IfStatementNode>(body[at]) : nullptr;
        if (!branch || !branch->thenBranch || branch->elseBranch || LastIndex(body) == at || HasOwnJump(body, at, body.size()) ||
            Leaves(branch->thenBranch->body))
            return false;
        const Body &between = branch->thenBranch->body;
        State after = state;
        Forget(span, after);
        for (const auto &statement : between) {
            const auto *guard = NodeAs<IfStatementNode>(statement);
            const auto piece = m_map->SpanOf(statement.get());
            if (!piece)
                return false;
            if (guard && !guard->elseBranch && guard->thenBranch && Leaves(guard->thenBranch->body))
                HandOut(guard->condition, after);
            else if (guard || IsLoopStatement(statement) || statement->nodeKind == ASTNodeKind::BlockStatement)
                Forget(*piece, after);
            else
                Step(statement, after);
        }
        const auto test = Evaluate(branch->condition, after);
        if (!test || Truthy(*test))
            return false;
        auto inner = Fission::MakeShared<WhileStatementNode>();
        inner->condition = Fission::Conditions::Inverted(branch->condition);
        inner->body = Fission::MakeShared<BlockStatementNode>();
        inner->body->body = {body.begin() + static_cast<std::ptrdiff_t>(at) + 1, body.end()};
        Body turn{body.begin(), body.begin() + static_cast<std::ptrdiff_t>(at)};
        turn.push_back(Placed(std::move(inner), *body[at]));
        turn.insert(turn.end(), between.begin(), between.end());
        auto outer = Fission::MakeShared<WhileStatementNode>(loop);
        outer->body = WithBody(*loop.body, std::move(turn));
        out.push_back(std::move(outer));
        Forget(span, state);
        return true;
    }

    // whether the first branch on the way through the statements is decided
    [[nodiscard]] bool DecidesFirst(const Body &body, const State &state) const {
        for (const auto &statement : body) {
            const auto *branch = NodeAs<IfStatementNode>(statement);
            if (branch && Evaluate(branch->condition, state))
                return true;
            bool decided = false;
            ForEachChildBlock(statement, [&](const Body &nested) { decided = decided || DecidesFirst(nested, state); });
            if (branch || decided)
                return decided;
        }
        return false;
    }

    using TestCounts = boost::unordered_flat_map<uint32_t, int>;

    void CountTests(const Expr &expression, TestCounts &counts) const {
        if (!expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return;
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression); binary && (binary->op == "==" || binary->op == "~=")) {
            const auto scalar = [](const Expr &side) {
                return AsLiteral<NumberLiteralNode>(side) || AsLiteral<StringLiteralNode>(side) || AsLiteral<BooleanLiteralNode>(side);
            };
            if (const uint32_t left = m_map->Of(binary->left); left != Map::kNone && scalar(binary->right))
                ++counts[left];
            else if (const uint32_t right = m_map->Of(binary->right); right != Map::kNone && scalar(binary->left))
                ++counts[right];
        }
        ForEachSubExpression(expression, [&](const Expr &child) { CountTests(child, counts); });
    }

    void CountTests(const Body &body, TestCounts &counts) const {
        for (const auto &statement : body) {
            ForEachStatementExpression(statement, [&](const Expr &expression) { CountTests(expression, counts); });
            ForEachChildBlock(statement, [&](const Body &nested) { CountTests(nested, counts); });
        }
    }

    // takes the `break` or `continue` the statements end in off them
    static std::optional<ASTNodeKind> TakeJump(Body &body) {
        const size_t at = LastIndex(body);
        if (at == body.size())
            return std::nullopt;
        if (IsJump(body[at])) {
            const auto kind = body[at]->nodeKind;
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(at));
            return kind;
        }
        const auto *block = NodeAs<BlockStatementNode>(body[at]);
        if (!block)
            return std::nullopt;
        Body inner = block->body;
        const auto jump = TakeJump(inner);
        if (jump && inner.empty())
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(at));
        else if (jump)
            body[at] = WithBody(*block, std::move(inner));
        return jump;
    }

    // A loop that switches on a variable is the run of passes from where it starts, if each knows the next and that is simpler.
    bool Unroll(const Stmt &statement, const WhileStatementNode &loop, const Span &span, State &state, Body &out) {
        const Body &body = loop.body->body;
        const bool endless = IsTrue(loop.condition) || m_map->Of(loop.condition) != Map::kNone;
        const auto enters = endless || m_flattened ? Evaluate(loop.condition, state) : std::nullopt;
        if (!enters || !Truthy(*enters) || !DecidesFirst(body, state))
            return false;
        TestCounts counts;
        CountTests(body, counts);
        if (std::ranges::none_of(counts, [&](const auto &entry) { return entry.second >= 2 || m_flattened; }))
            return false;

        const bool plain = std::exchange(m_plain, true);
        State now = state, seen = state;
        Body result;
        bool ended = false;
        size_t emitted = 0;
        for (uint32_t turn = 0; turn < kMaxTurns && !ended && emitted <= kMaxUnrolled; ++turn) {
            // the same state again goes round for good
            if (turn > 0 && Same(seen, now))
                break;
            if (std::has_single_bit(turn))
                seen = now;
            const auto test = Evaluate(loop.condition, now);
            if (!test)
                break;
            if (!Truthy(*test)) {
                ended = true;
                break;
            }
            Body piece;
            Transform(body, 0, body.size(), now, piece);
            const auto jump = TakeJump(piece);
            if (HasOwnJump(piece, 0, piece.size()))
                break;
            ended = jump ? *jump == ASTNodeKind::BreakStatement : Leaves(piece);
            now.EraseIf(0, [&](const uint32_t binding, const Value &) { return span.Holds(m_map->Bindings()[binding].begin); });
            for (auto &part : piece)
                part = CloneStatement(part);
            emitted += CountStatements(piece);
            Splice(std::move(piece), result);
        }
        Body kept;
        if (ended) {
            State unused = state;
            KeepLoop(statement, span, unused, kept);
        }
        m_plain = plain;
        if (!ended || Controls(result, 0, result.size()) >= Controls(kept, 0, kept.size()))
            return false;
        state = std::move(now);
        out.insert(out.end(), std::make_move_iterator(result.begin()), std::make_move_iterator(result.end()));
        return true;
    }

    // where a path goes on which a variable keeps its value
    struct Reach {
        bool read = false;
        // to the end of the piece, out of the loop around it, or on to that loop's next pass
        bool on = true, breaks = false, continues = false;
    };

    static Reach Then(const Reach &first, const Reach &next) {
        if (!first.on)
            return first;
        return {first.read || next.read, next.on, first.breaks || next.breaks, first.continues || next.continues};
    }

    [[nodiscard]] bool Reads(const Fission::Effects &effects, const uint32_t binding) const {
        // a closure may read it in any code not shown, and once the function is left
        const bool elsewhere = m_map->Bindings()[binding].captured && (effects.calls || effects.raises || effects.leaves);
        return elsewhere || std::ranges::binary_search(effects.reads, binding) || std::ranges::binary_search(effects.captures, binding);
    }

    [[nodiscard]] bool Reads(const Expr &expression, const uint32_t binding) const { return Reads(m_model->OfExpression(expression), binding); }

    [[nodiscard]] Reach Follow(const Block &block, const uint32_t binding) const { return block ? Follow(block->body, 0, binding) : Reach{}; }

    [[nodiscard]] Reach Follow(const Body &body, const size_t from, const uint32_t binding) const {
        Reach reach;
        for (size_t index = from; index < body.size() && reach.on && !reach.read; ++index)
            reach = Then(reach, Follow(body[index], binding));
        return reach;
    }

    [[nodiscard]] Reach Follow(const Stmt &statement, const uint32_t binding) const {
        constexpr Reach kRead{true, false};
        if (!statement)
            return {};
        Fission::CheckDecompileDeadline();
        switch (statement->nodeKind) {
        case ASTNodeKind::BreakStatement:
            return {false, false, true};
        case ASTNodeKind::ContinueStatement:
            return {false, false, false, true};
        case ASTNodeKind::BlockStatement:
            return Follow(NodeAs<BlockStatementNode>(statement)->body, 0, binding);
        case ASTNodeKind::IfStatement: {
            const auto *branch = NodeAs<IfStatementNode>(statement);
            if (Reads(branch->condition, binding))
                return kRead;
            const Reach then = Follow(branch->thenBranch, binding), otherwise = Follow(branch->elseBranch, binding);
            return {then.read || otherwise.read, then.on || otherwise.on, then.breaks || otherwise.breaks, then.continues || otherwise.continues};
        }
        case ASTNodeKind::WhileStatement: {
            const auto *loop = NodeAs<WhileStatementNode>(statement);
            if (Reads(loop->condition, binding))
                return kRead;
            const Reach body = Follow(loop->body, binding);
            return {body.read, !IsTrue(loop->condition) || body.breaks};
        }
        case ASTNodeKind::RepeatStatement: {
            const auto *loop = NodeAs<RepeatStatementNode>(statement);
            const Reach body = Follow(loop->body, binding);
            const bool tests = body.on || body.continues;
            return {body.read || (tests && Reads(loop->condition, binding)), tests || body.breaks};
        }
        case ASTNodeKind::ForNumeric: {
            const auto *loop = NodeAs<ForNumericNode>(statement);
            if (Reads(loop->startVariable, binding) || Reads(loop->maxIncreased, binding) || Reads(loop->increaseBy, binding))
                return kRead;
            return {Follow(loop->lpLoopBody, binding).read};
        }
        case ASTNodeKind::ForGeneral: {
            const auto *loop = NodeAs<ForGeneralNode>(statement);
            // the iterator is a call each pass
            if (m_map->Bindings()[binding].captured || Reads(loop->generator, binding) || Reads(loop->state, binding) || Reads(loop->index, binding))
                return kRead;
            return {Follow(loop->body, binding).read};
        }
        default: {
            const auto effects = m_model->OfStatement(statement);
            const auto span = m_map->SpanOf(statement.get());
            if (!span || Reads(effects, binding))
                return kRead;
            bool replaced = false;
            m_map->ForEachIn(binding, *span, [&](const Map::Occurrence &occurrence) { replaced = replaced || occurrence.access == Map::Access::Write; });
            return {false, !effects.leaves && !replaced};
        }
        }
    }

    // Whether anything may read, once the statement being cleaned is done, the value the variable has then.
    [[nodiscard]] bool LiveAfter(const uint32_t binding) const {
        const auto &variable = m_map->Bindings()[binding];
        Reach reach;
        for (size_t level = m_path.size(); level-- > 0;) {
            reach = Then(reach, Follow(*m_path[level].block, m_path[level].index + 1, binding));
            if (reach.read)
                return true;
            if (!reach.on && !reach.breaks && !reach.continues)
                return false;
            if (level == 0)
                break;
            const Stmt &owner = OwnerAt(level);
            const auto span = m_map->SpanOf(owner.get());
            if (!span)
                return true;
            const auto *repeat = NodeAs<RepeatStatementNode>(owner);
            const bool again = reach.on || reach.continues;
            if (repeat && again && Reads(repeat->condition, binding))
                return true;
            if (span->Holds(variable.begin) && variable.end < span->end)
                return variable.captured;
            if (!IsLoopStatement(owner))
                continue;
            const Reach next = again ? Follow(owner, binding) : Reach{false, false};
            if (next.read)
                return true;
            reach = Reach{false, reach.breaks || next.on || (repeat && again)};
        }
        return variable.captured;
    }
};
