//
// Created by Dottik on 22/12/2026.
//

// Drops the tests whose outcome earlier tests of the same locals already settle, exactly: a value may be NaN until a comparison shows it is
// not, and an order comparison is known to run no metamethod only between numbers.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/LiteralValues.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeadCodeSupport.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace Fission::ImpliedTests {

// the bounds a number lies in; an absent one is infinite
struct Range {
    std::optional<double> low, high;
    bool lowOpen = false, highOpen = false, mayBeNaN = true;
};
struct Fact {
    uint32_t variable = ScopeMap::kNone;
    std::optional<Range> number;
    std::optional<LiteralValues::Constant> equal;
    std::vector<LiteralValues::Constant> excluded;
    std::optional<bool> truthy;
};
enum class Order : uint8_t { Less, LessEqual, Equal };
struct Relation {
    uint32_t left, right;
    Order order;
    bool holds;
};
struct Env {
    std::vector<Fact> facts;
    std::vector<Relation> relations;
    // control does not get here
    bool dead = false;
};
// one comparison, or a local tested by itself
struct Atom {
    enum class Kind : uint8_t { Truth, Constant, Pair } kind = Kind::Truth;
    uint32_t left = ScopeMap::kNone, right = ScopeMap::kNone;
    Order order = Order::Equal;
    LiteralValues::Constant constant;
    // the constant is the left operand
    bool flipped = false;
    bool negated = false;
};

} // namespace Fission::ImpliedTests

class ImpliedTestFolder : Fission::LiteralValues {
  public:
    // `threads`: a test of a flag both arms before it set moves into those arms
    explicit ImpliedTestFolder(const bool threads) : m_threads(threads) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        const Fission::ScopeMap map{statements};
        m_map = &map;
        FindNumbers();
        Env env;
        WalkBlock(statements, env, nullptr);
        m_map = nullptr;
    }

  private:
    using Expr = std::shared_ptr<Expression>;
    using Stmt = std::shared_ptr<Statement>;
    using Range = Fission::ImpliedTests::Range;
    using Fact = Fission::ImpliedTests::Fact;
    using Order = Fission::ImpliedTests::Order;
    using Relation = Fission::ImpliedTests::Relation;
    using Env = Fission::ImpliedTests::Env;
    using Atom = Fission::ImpliedTests::Atom;
    static constexpr uint32_t kNone = Fission::ScopeMap::kNone;
    // facts kept at once: a join is quadratic in them
    static constexpr size_t kMaxFacts = 48;
    static constexpr size_t kMaxExcluded = 8;

    const Fission::ScopeMap *m_map = nullptr;
    bool m_threads;
    uint32_t m_function = 0;
    // per binding: every value it ever holds is a number
    std::vector<bool> m_number;
    mutable boost::unordered_flat_map<uint32_t, std::optional<double>> m_lengths;

    // --- which locals only ever hold numbers

    static bool IsArithmetic(const std::string &op) { return op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^"; }

    template <typename Known> bool IsNumeric(const Expr &expression, const Known &known) const {
        if (AsLiteral<NumberLiteralNode>(expression))
            return true;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression))
            return unary->op == "#" || (unary->op == "-" && IsNumeric(unary->operand, known));
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression); binary && expression->nodeKind == ASTNodeKind::BinaryExpression)
            return IsArithmetic(binary->op) && IsNumeric(binary->left, known) && IsNumeric(binary->right, known);
        if (const auto *choice = NodeAs<IfExpressionNode>(expression))
            return IsNumeric(choice->thenExpr, known) && IsNumeric(choice->elseExpr, known);
        const uint32_t variable = m_map->Of(expression);
        return variable != kNone && known(variable);
    }

    // whether the value `occurrence` stores in its variable is a number while `known` holds of others
    template <typename Known> bool StoresNumber(const Fission::ScopeMap::Occurrence &occurrence, const Known &known) const {
        const auto *statement = occurrence.statement;
        if (!statement || !occurrence.node)
            return false;
        const auto from = [&](const Expr &target, const std::vector<Expr> &targets, const Expr &value, const std::vector<Expr> &values) {
            if (target.get() == occurrence.node)
                return value && IsNumeric(value, known);
            const auto at = std::ranges::find(targets, occurrence.node, [](const Expr &extra) -> const ASTNode * { return extra.get(); });
            const auto index = static_cast<size_t>(at - targets.begin());
            return at != targets.end() && index < values.size() && IsNumeric(values[index], known);
        };
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto *declaration = static_cast<const VariableDeclarationNode *>(statement);
            return from(declaration->identifier, declaration->extraIdentifiers, declaration->value, declaration->extraValues);
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto *store = static_cast<const AssignmentStatementNode *>(statement);
            return from(store->left, store->extraLeft, store->right, store->extraRight);
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto *compound = static_cast<const CompoundBinaryExpressionNode *>(statement);
            const std::string op = compound->op.substr(0, compound->op.find('='));
            return compound->left.get() == occurrence.node && IsArithmetic(op) && IsNumeric(compound->right, known) && known(occurrence.binding);
        }
        case ASTNodeKind::ForNumeric:
            return static_cast<const ForNumericNode *>(statement)->loopVariable.get() == occurrence.node;
        default:
            return false;
        }
    }

    void FindNumbers() {
        const auto &bindings = m_map->Bindings();
        const auto &occurrences = m_map->Occurrences();
        m_number.assign(bindings.size(), false);
        std::vector<uint32_t> pending;
        for (uint32_t id = 0; id < bindings.size(); ++id)
            if (!bindings[id].uncertain && (bindings[id].kind == Fission::ScopeMap::BindingKind::Local || bindings[id].kind == Fission::ScopeMap::BindingKind::LoopVariable)) {
                m_number[id] = true;
                pending.push_back(id);
            }
        std::vector<std::vector<uint32_t>> feeds(bindings.size());
        for (bool first = true; !pending.empty(); first = false) {
            std::vector<uint32_t> dropped;
            for (const uint32_t id : pending) {
                if (!m_number[id])
                    continue;
                const auto known = [&](uint32_t other) {
                    if (first && other != id)
                        feeds[other].push_back(id);
                    return m_number[other];
                };
                m_number[id] = std::ranges::all_of(bindings[id].occurrences, [&](uint32_t index) {
                    return occurrences[index].access == Fission::ScopeMap::Access::Read || StoresNumber(occurrences[index], known);
                });
                if (!m_number[id])
                    dropped.push_back(id);
            }
            pending.clear();
            for (const uint32_t id : dropped)
                pending.insert(pending.end(), feeds[id].begin(), feeds[id].end());
            Fission::CheckDecompileDeadline();
        }
    }

    // --- facts

    // whether no code out of sight may change it
    [[nodiscard]] bool Stable(uint32_t variable) const { return !m_map->ChangedByCall(variable, m_function); }

    // the stable local a bare name means
    [[nodiscard]] uint32_t Tracked(const Expr &expression) const {
        const uint32_t variable = m_map->Of(expression);
        return variable != kNone && Stable(variable) ? variable : kNone;
    }

    [[nodiscard]] Fact Known(const Env &env, uint32_t variable) const {
        const auto found = std::ranges::find(env.facts, variable, &Fact::variable);
        Fact fact = found == env.facts.end() ? Fact{variable, {}, {}, {}, {}} : *found;
        if (!fact.number && m_number[variable])
            fact.number.emplace();
        return fact;
    }

    static void Learn(Env &env, Fact fact) {
        std::erase_if(env.facts, [&](const Fact &other) { return other.variable == fact.variable; });
        if (env.facts.size() >= kMaxFacts)
            env.facts.erase(env.facts.begin());
        env.facts.push_back(std::move(fact));
    }

    static void Learn(Env &env, const Relation &relation) {
        if (env.relations.size() >= kMaxFacts)
            env.relations.erase(env.relations.begin());
        env.relations.push_back(relation);
    }

    static void Forget(Env &env, uint32_t variable) {
        std::erase_if(env.facts, [&](const Fact &fact) { return fact.variable == variable; });
        std::erase_if(env.relations, [&](const Relation &relation) { return relation.left == variable || relation.right == variable; });
    }

    // drops what the code of `statement` may change
    void ForgetWritten(Env &env, const Statement *statement) const {
        const auto span = m_map->SpanOf(statement);
        const auto written = [&](uint32_t variable) { return !span || m_map->WrittenIn(variable, *span); };
        std::erase_if(env.facts, [&](const Fact &fact) { return written(fact.variable); });
        std::erase_if(env.relations, [&](const Relation &relation) { return written(relation.left) || written(relation.right); });
    }

    static Env Joined(const Env &a, const Env &b) {
        if (a.dead || b.dead)
            return a.dead ? b : a;
        Env joined;
        for (const auto &fact : a.facts) {
            const auto other = std::ranges::find(b.facts, fact.variable, &Fact::variable);
            if (other == b.facts.end())
                continue;
            Fact both{fact.variable, {}, {}, {}, {}};
            if (fact.number && other->number)
                both.number = Hull(*fact.number, *other->number);
            if (fact.equal && other->equal && *fact.equal == *other->equal)
                both.equal = fact.equal;
            if (fact.truthy == other->truthy)
                both.truthy = fact.truthy;
            for (const auto &constant : fact.excluded)
                if (std::ranges::contains(other->excluded, constant))
                    both.excluded.push_back(constant);
            if (both.number || both.equal || both.truthy || !both.excluded.empty())
                joined.facts.push_back(std::move(both));
        }
        for (const auto &relation : a.relations)
            if (std::ranges::any_of(b.relations, [&](const Relation &other) {
                    return other.left == relation.left && other.right == relation.right && other.order == relation.order && other.holds == relation.holds;
                }))
                joined.relations.push_back(relation);
        return joined;
    }

    static Range Hull(const Range &a, const Range &b) {
        Range hull;
        hull.mayBeNaN = a.mayBeNaN || b.mayBeNaN;
        if (a.low && b.low) {
            hull.low = std::min(*a.low, *b.low);
            hull.lowOpen = (*a.low > *hull.low || a.lowOpen) && (*b.low > *hull.low || b.lowOpen);
        }
        if (a.high && b.high) {
            hull.high = std::max(*a.high, *b.high);
            hull.highOpen = (*a.high < *hull.high || a.highOpen) && (*b.high < *hull.high || b.highOpen);
        }
        return hull;
    }

    static void RaiseLow(Range &range, double bound, bool open) {
        if (!range.low || bound > *range.low || (bound == *range.low && open))
            range.low = bound, range.lowOpen = open;
    }

    static void DropHigh(Range &range, double bound, bool open) {
        if (!range.high || bound < *range.high || (bound == *range.high && open))
            range.high = bound, range.highOpen = open;
    }

    static std::optional<double> FiniteOf(const Constant &constant) {
        const auto *number = std::get_if<double>(&constant);
        return number && Fission::IsFiniteDouble(*number) ? std::optional{*number} : std::nullopt;
    }

    // --- tests

    // the length of a list no code writes, `#t` for a `t` made of values that are certainly there
    [[nodiscard]] std::optional<double> LengthOf(const Expr &expression) const {
        const auto *length = NodeAs<UnaryExpressionNode>(expression);
        const uint32_t list = length && length->op == "#" ? m_map->Of(length->operand) : kNone;
        if (list == kNone)
            return std::nullopt;
        const auto [known, fresh] = m_lengths.try_emplace(list);
        if (!fresh)
            return known->second;
        uint32_t source = list;
        const auto *declaration = Fission::SoleDeclaration(*m_map, source);
        for (uint32_t from; declaration && (from = m_map->Of(declaration->value)) != kNone && m_map->IsConstant(source); source = from)
            declaration = Fission::SoleDeclaration(*m_map, from);
        const auto table = declaration ? AsLiteral<TableLiteralNode>(declaration->value) : nullptr;
        const auto there = [](const Expr &entry) {
            const auto constant = ConstantOf(entry);
            return constant ? !std::holds_alternative<std::monostate>(*constant) : AsLiteral<TableLiteralNode>(entry) != nullptr;
        };
        if (table && std::ranges::all_of(table->expressions, there) && OnlyRead(source))
            m_lengths[list] = static_cast<double>(table->expressions.size());
        return m_lengths[list];
    }

    // whether nothing writes the table in a local, whichever locals it is copied to
    [[nodiscard]] bool OnlyRead(uint32_t binding, int depth = 0) const {
        const auto &variable = m_map->Bindings()[binding];
        if (depth > 8 || !m_map->IsConstant(binding))
            return false;
        return std::ranges::all_of(variable.occurrences, [&](uint32_t index) {
            const auto &occurrence = m_map->Occurrences()[index];
            if (occurrence.use == Fission::ScopeMap::Use::FieldWrite)
                return false;
            if (!variable.escapes || occurrence.access != Fission::ScopeMap::Access::Read || occurrence.use != Fission::ScopeMap::Use::Value)
                return true;
            const auto *copy = occurrence.statement && occurrence.statement->nodeKind == ASTNodeKind::VariableDeclaration
                                   ? static_cast<const VariableDeclarationNode *>(occurrence.statement)
                                   : nullptr;
            if (!copy || copy->value.get() != occurrence.node || !copy->extraIdentifiers.empty())
                return false;
            const uint32_t target = m_map->Of(copy->identifier);
            return target != kNone && OnlyRead(target, depth + 1);
        });
    }

    [[nodiscard]] std::optional<Constant> ValueOf(const Expr &expression) const {
        if (const auto length = LengthOf(expression))
            return Constant{*length};
        return ConstantOf(expression);
    }

    [[nodiscard]] std::optional<Atom> AtomOf(const Expr &expression) const {
        Atom atom;
        if (const uint32_t variable = Tracked(expression); variable != kNone) {
            atom.left = variable;
            return atom;
        }
        const auto *compare = NodeAs<BinaryExpressionNode>(expression);
        if (!compare || !Fission::Conditions::IsComparison(compare->op))
            return std::nullopt;
        Expr left = compare->left, right = compare->right;
        atom.order = compare->op == "==" || compare->op == "~=" ? Order::Equal : compare->op == "<" || compare->op == ">" ? Order::Less : Order::LessEqual;
        atom.negated = compare->op == "~=";
        if (compare->op == ">" || compare->op == ">=")
            std::swap(left, right);
        atom.left = Tracked(left), atom.right = Tracked(right);
        if (atom.left != kNone && atom.right != kNone) {
            atom.kind = Atom::Kind::Pair;
            return atom.left != atom.right ? std::optional{atom} : std::nullopt;
        }
        const auto constant = ValueOf(atom.left == kNone ? left : right);
        if ((atom.left == kNone && atom.right == kNone) || !constant || (atom.order != Order::Equal && !FiniteOf(*constant)))
            return std::nullopt;
        if (const auto *number = std::get_if<double>(&*constant); number && !Fission::IsFiniteDouble(*number))
            return std::nullopt;
        atom.kind = Atom::Kind::Constant;
        atom.constant = *constant;
        atom.flipped = atom.left == kNone;
        if (atom.flipped)
            std::swap(atom.left, atom.right);
        return atom;
    }

    // whether making the test runs nothing and raises nothing
    [[nodiscard]] bool Quiet(const Atom &atom, const Env &env) const {
        if (atom.kind == Atom::Kind::Truth || (atom.kind == Atom::Kind::Constant && atom.order == Order::Equal))
            return true;
        return Known(env, atom.left).number && (atom.kind == Atom::Kind::Constant || Known(env, atom.right).number);
    }

    [[nodiscard]] std::optional<bool> Outcome(const Atom &atom, const Env &env) const {
        if (!Quiet(atom, env))
            return std::nullopt;
        std::optional<bool> outcome;
        const auto fact = Known(env, atom.left);
        if (atom.kind == Atom::Kind::Truth)
            outcome = fact.equal ? std::optional{Truthy(*fact.equal)} : fact.number ? std::optional{true} : fact.truthy;
        else if (atom.kind == Atom::Kind::Pair)
            outcome = Related(atom, env);
        else if (atom.order == Order::Equal)
            outcome = Equals(fact, atom.constant);
        else
            outcome = Ordered(*fact.number, atom);
        if (outcome && atom.negated)
            outcome = !*outcome;
        return outcome;
    }

    static std::optional<bool> Equals(const Fact &fact, const Constant &constant) {
        if (fact.equal)
            return *fact.equal == constant;
        if (std::ranges::contains(fact.excluded, constant))
            return false;
        if (fact.truthy && *fact.truthy != Truthy(constant))
            return false;
        if (!fact.number)
            return std::nullopt;
        const auto *value = std::get_if<double>(&constant);
        if (!value)
            return false;
        const auto &range = *fact.number;
        const bool below = range.low && (*value < *range.low || (*value == *range.low && range.lowOpen));
        const bool above = range.high && (*value > *range.high || (*value == *range.high && range.highOpen));
        return below || above ? std::optional{false} : std::nullopt;
    }

    static std::optional<bool> Ordered(const Range &range, const Atom &atom) {
        const double bound = std::get<double>(atom.constant);
        const bool strict = atom.order == Order::Less;
        // `x < bound`, or `bound < x` when flipped: read the second as the first over the mirrored line
        const auto &near = atom.flipped ? range.low : range.high;
        const auto &far = atom.flipped ? range.high : range.low;
        const bool nearOpen = atom.flipped ? range.lowOpen : range.highOpen, farOpen = atom.flipped ? range.highOpen : range.lowOpen;
        const auto before = [&](double a, double b) { return atom.flipped ? a > b : a < b; };
        if (near && (before(*near, bound) || (*near == bound && (!strict || nearOpen))))
            return range.mayBeNaN ? std::nullopt : std::optional{true};
        if (far && (before(bound, *far) || (*far == bound && (strict || farOpen))))
            return false;
        return std::nullopt;
    }

    [[nodiscard]] std::optional<bool> Related(const Atom &atom, const Env &env) const {
        const bool ordinary = !Known(env, atom.left).number->mayBeNaN && !Known(env, atom.right).number->mayBeNaN;
        for (const auto &relation : env.relations) {
            const bool along = relation.left == atom.left && relation.right == atom.right;
            const bool across = relation.left == atom.right && relation.right == atom.left;
            if (!along && !across)
                continue;
            if (relation.order == atom.order && (along || atom.order == Order::Equal))
                return relation.holds;
            if (relation.holds) {
                // a < b, a <= b or a == b
                if (relation.order == Order::Less)
                    return along && atom.order == Order::LessEqual;
                if (relation.order == Order::Equal)
                    return atom.order == Order::LessEqual;
                if (across && atom.order == Order::Less)
                    return false;
            } else {
                // not a <= b rules out a < b and a == b; not a < b leaves b <= a between ordinary numbers
                if (relation.order == Order::LessEqual && ((along && atom.order == Order::Less) || atom.order == Order::Equal))
                    return false;
                if (ordinary && across && relation.order != Order::Equal && atom.order != Order::Equal &&
                    (relation.order == Order::LessEqual || atom.order == Order::LessEqual))
                    return true;
            }
        }
        return std::nullopt;
    }

    // `env` once the test came out `outcome`
    void Assume(Env &env, const Atom &atom, bool outcome) const {
        outcome ^= atom.negated;
        auto fact = Known(env, atom.left);
        if (atom.kind == Atom::Kind::Truth) {
            fact.truthy = outcome;
            Learn(env, std::move(fact));
            return;
        }
        if (atom.kind == Atom::Kind::Pair) {
            auto other = Known(env, atom.right);
            // an order comparison that did not raise was between two of a kind
            if (!fact.number && !other.number)
                return;
            if (atom.order == Order::Equal && (!fact.number || !other.number)) {
                if (!outcome)
                    return;
            }
            if (!fact.number)
                fact.number.emplace();
            if (!other.number)
                other.number.emplace();
            if (outcome) {
                fact.number->mayBeNaN = other.number->mayBeNaN = false;
                const bool open = atom.order == Order::Less;
                const auto left = *fact.number, right = *other.number;
                if (right.high)
                    DropHigh(*fact.number, *right.high, open || right.highOpen);
                if (left.low)
                    RaiseLow(*other.number, *left.low, open || left.lowOpen);
                if (atom.order == Order::Equal) {
                    if (right.low)
                        RaiseLow(*fact.number, *right.low, right.lowOpen);
                    if (left.high)
                        DropHigh(*other.number, *left.high, left.highOpen);
                }
            }
            Learn(env, std::move(fact));
            Learn(env, std::move(other));
            Learn(env, Relation{atom.left, atom.right, atom.order, outcome});
            return;
        }
        if (atom.order == Order::Equal) {
            if (outcome) {
                fact.equal = atom.constant;
                if (const auto value = FiniteOf(atom.constant))
                    fact.number = Range{*value, *value, false, false, false};
            } else if (fact.excluded.size() < kMaxExcluded && !std::ranges::contains(fact.excluded, atom.constant)) {
                fact.excluded.push_back(atom.constant);
            }
        } else {
            if (!fact.number)
                fact.number.emplace();
            const double bound = std::get<double>(atom.constant);
            const bool strict = atom.order == Order::Less;
            if (outcome)
                fact.number->mayBeNaN = false;
            // the bound lies above `x` when `x < bound` holds, and when `bound < x` does not
            if (outcome != atom.flipped)
                DropHigh(*fact.number, bound, outcome == strict);
            else
                RaiseLow(*fact.number, bound, outcome == strict);
        }
        Learn(env, std::move(fact));
    }

    // `splits`: how many tests around this one were taken both ways
    void Assume(Env &env, const Expr &test, bool outcome, int splits = 0) const {
        if (const auto operand = Fission::Conditions::NotOperand(test))
            return Assume(env, operand, !outcome, splits);
        if (const auto *logical = NodeAs<BinaryExpressionNode>(test); logical && (logical->op == "and" || logical->op == "or")) {
            if (outcome == (logical->op == "and")) {
                Assume(env, logical->left, outcome, splits);
                Assume(env, logical->right, outcome, splits);
                return;
            }
            // each split doubles the walk: a deeper one teaches nothing
            if (splits >= 8)
                return;
            // one of two operands came out so: what holds either way
            Env first = env, second = std::move(env);
            Assume(first, logical->left, outcome, splits + 1);
            Assume(second, logical->left, !outcome, splits + 1);
            Assume(second, logical->right, outcome, splits + 1);
            env = Joined(first, second);
            return;
        }
        if (const auto atom = AtomOf(test))
            Assume(env, *atom, outcome);
    }

    // The outcome of a test when what is known settles all of it.
    [[nodiscard]] std::optional<bool> Settled(const Expr &test, const Env &env) const {
        if (const auto operand = Fission::Conditions::NotOperand(test)) {
            const auto inner = Settled(operand, env);
            return inner ? std::optional{!*inner} : std::nullopt;
        }
        if (const auto *logical = NodeAs<BinaryExpressionNode>(test); logical && (logical->op == "and" || logical->op == "or")) {
            const bool decides = logical->op == "or";
            const auto left = Settled(logical->left, env);
            if (!left || *left == decides)
                return left;
            return Settled(logical->right, env);
        }
        if (const auto *compare = NodeAs<BinaryExpressionNode>(test);
            compare && Fission::Conditions::IsComparison(compare->op) && (LengthOf(compare->left) || LengthOf(compare->right)))
            if (const auto left = ValueOf(compare->left), right = ValueOf(compare->right); left && right)
                if (const auto outcome = Fold(compare->op, *left, *right))
                    return Truthy(*outcome);
        const auto atom = AtomOf(test);
        return atom ? Outcome(*atom, env) : std::nullopt;
    }

    [[nodiscard]] bool Quiet(const Expr &test, const Env &env) const {
        if (const auto operand = Fission::Conditions::NotOperand(test))
            return Quiet(operand, env);
        if (const auto *logical = NodeAs<BinaryExpressionNode>(test); logical && (logical->op == "and" || logical->op == "or"))
            return Quiet(logical->left, env) && Quiet(logical->right, env);
        const auto atom = AtomOf(test);
        return atom && Quiet(*atom, env);
    }

    // `test` without the operands of its `and`s and `or`s that are settled, for a place that only tests it
    void Trim(Expr &test, const Env &env) const {
        if (auto *unary = NodeAs<UnaryExpressionNode>(test); unary && unary->op == "not ") {
            Trim(unary->operand, env);
            return;
        }
        auto *logical = NodeAs<BinaryExpressionNode>(test);
        if (!logical || (logical->op != "and" && logical->op != "or"))
            return;
        const bool decides = logical->op == "or";
        if (const auto left = Settled(logical->left, env); left && *left != decides) {
            const Expr rest = logical->right;
            test = rest;
            Trim(test, env);
            return;
        }
        Env after = env;
        Assume(after, logical->left, !decides);
        if (const auto right = Settled(logical->right, after); right && *right != decides) {
            const Expr rest = logical->left;
            test = rest;
            Trim(test, env);
            return;
        }
        Trim(logical->left, env);
        Trim(logical->right, after);
    }

    // --- expressions

    // the last value of a list, where a call gives all it has
    static const Expr *Tail(const Stmt &holder) {
        const auto last = [](const std::vector<Expr> &values, const Expr *alone = nullptr) { return values.empty() ? alone : &values.back(); };
        if (const auto *returned = NodeAs<ReturnStatementNode>(holder))
            return last(returned->returnValues);
        if (const auto *call = NodeAs<CallExpressionNode>(holder))
            return last(call->arguments);
        if (const auto *method = NodeAs<NameCallExpressionNode>(holder))
            return last(method->arguments);
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(holder); declaration && !declaration->extraIdentifiers.empty())
            return last(declaration->extraValues, &declaration->value);
        if (const auto *assignment = NodeAs<AssignmentStatementNode>(holder); assignment && !assignment->extraLeft.empty())
            return last(assignment->extraRight, &assignment->right);
        const auto table = holder->nodeKind == ASTNodeKind::LiteralValue ? AsLiteral<TableLiteralNode>(std::static_pointer_cast<Expression>(holder)) : nullptr;
        return table ? last(table->expressions) : nullptr;
    }

    void WalkExpression(Expr &slot, const Env &env, const bool tail = false) {
        if (!slot)
            return;
        if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(slot);
            const auto index = m_map->FunctionOf(function.get());
            if (!function->lpFunctionBody || !index)
                return;
            const uint32_t outer = std::exchange(m_function, *index);
            Env inside;
            WalkBlock(function->lpFunctionBody->body, inside, nullptr);
            m_function = outer;
            return;
        }
        if (auto *choice = NodeAs<IfExpressionNode>(slot)) {
            WalkExpression(choice->condition, env);
            if (const auto outcome = Settled(choice->condition, env)) {
                const Expr arm = *outcome ? choice->thenExpr : choice->elseExpr;
                slot = tail ? Fission::AdjustedToOne(arm) : arm;
                WalkExpression(slot, env, tail);
                return;
            }
            Trim(choice->condition, env);
            Env then = env, otherwise = env;
            Assume(then, choice->condition, true);
            Assume(otherwise, choice->condition, false);
            WalkExpression(choice->thenExpr, then);
            WalkExpression(choice->elseExpr, otherwise);
            return;
        }
        if (auto *logical = NodeAs<BinaryExpressionNode>(slot); logical && (logical->op == "and" || logical->op == "or")) {
            WalkExpression(logical->left, env);
            Env after = env;
            Assume(after, logical->left, logical->op == "and");
            WalkExpression(logical->right, after);
            return;
        }
        const auto *last = Tail(slot);
        ForEachSubExpression(slot, [&](const Expr &child) { WalkExpression(const_cast<Expr &>(child), env, &child == last); });
    }

    void WalkOperands(const Stmt &statement, const Env &env) {
        const auto *tail = Tail(statement);
        ForEachStatementExpression(statement, [&](const Expr &slot) { WalkExpression(const_cast<Expr &>(slot), env, &slot == tail); });
    }

    // what a local holds once `value` is stored in it
    [[nodiscard]] Fact Stored(const Expr &value, const Env &env) const {
        Fact fact;
        if (const auto constant = ConstantOf(value)) {
            fact.equal = constant;
            fact.truthy = Truthy(*constant);
            if (const auto *number = std::get_if<double>(&*constant)) {
                fact.number.emplace();
                if (Fission::IsFiniteDouble(*number))
                    fact.number = Range{*number, *number, false, false, false};
                else
                    fact.equal.reset();
            }
            return fact;
        }
        if (const uint32_t source = Tracked(value); source != kNone)
            return Known(env, source);
        if (const auto *binary = NodeAs<BinaryExpressionNode>(value); binary && value->nodeKind == ASTNodeKind::BinaryExpression)
            return Computed(binary->op, binary->left, binary->right, env);
        if (Numeric(value, env))
            fact.number.emplace();
        return fact;
    }

    [[nodiscard]] bool Numeric(const Expr &value, const Env &env) const {
        return IsNumeric(value, [&](uint32_t variable) { return m_number[variable] || (Stable(variable) && Known(env, variable).number); });
    }

    [[nodiscard]] Fact Computed(const std::string &op, const Expr &left, const Expr &right, const Env &env) const {
        Fact fact;
        if (!IsArithmetic(op) || !Numeric(left, env) || !Numeric(right, env))
            return fact;
        fact.number.emplace();
        if (const uint32_t source = Tracked(left); source != kNone && (op == "+" || op == "-"))
            if (const auto amount = AsLiteral<NumberLiteralNode>(right); amount && Fission::IsFiniteDouble(amount->value))
                fact.number = Shifted(*Known(env, source).number, op == "+" ? amount->value : -amount->value);
        return fact;
    }

    // rounding keeps the order of two sums but may make them equal
    static Range Shifted(const Range &range, double amount) {
        Range shifted;
        shifted.mayBeNaN = range.mayBeNaN;
        if (range.low && Fission::IsFiniteDouble(*range.low + amount))
            shifted.low = *range.low + amount;
        if (range.high && Fission::IsFiniteDouble(*range.high + amount))
            shifted.high = *range.high + amount;
        return shifted;
    }

    void Store(Env &env, const Expr &target, Fact fact) const {
        const uint32_t variable = m_map->Of(target);
        if (variable == kNone)
            return;
        Forget(env, variable);
        if (!Stable(variable) || (!fact.number && !fact.equal && !fact.truthy && fact.excluded.empty()))
            return;
        fact.variable = variable;
        Learn(env, std::move(fact));
    }

    // --- statements

    static std::shared_ptr<IfStatementNode> SoleBreak(const Stmt &statement) {
        const auto test = NodeCast<IfStatementNode>(statement);
        const bool breaks = test && test->thenBranch && test->thenBranch->body.size() == 1 && test->thenBranch->body.front() &&
                            test->thenBranch->body.front()->nodeKind == ASTNodeKind::BreakStatement && (!test->elseBranch || test->elseBranch->body.empty());
        return breaks ? test : nullptr;
    }

    static bool Empty(const std::shared_ptr<BlockStatementNode> &block) { return !block || block->body.empty(); }

    static bool Declares(const std::vector<Stmt> &body) {
        bool declares = false;
        for (const auto &statement : body)
            Fission::ForEachDeclaredName(statement, [&](const std::string &) { declares = true; });
        return declares;
    }

    static bool Leaves(const Stmt &statement) {
        return statement && (statement->nodeKind == ASTNodeKind::ReturnExpression || statement->nodeKind == ASTNodeKind::BreakStatement ||
                             statement->nodeKind == ASTNodeKind::ContinueStatement);
    }

    static bool HasBreak(const std::vector<Stmt> &body) {
        return std::ranges::any_of(body, [](const Stmt &statement) {
            if (!statement || IsLoopStatement(statement))
                return false;
            bool found = statement->nodeKind == ASTNodeKind::BreakStatement;
            ForEachChildBlock(statement, [&](const std::vector<Stmt> &inner) { found = found || HasBreak(inner); });
            return found;
        });
    }

    // the test a loop makes right after its body, and what it takes for the loop to go on
    struct Next {
        const Expr &test;
        bool goesOn;
    };

    // `if c then X end if not c then Y end`: the second test goes the way the first did
    void JoinFollowing(std::vector<Stmt> &body, size_t at, Env &then, Env &otherwise) {
        const auto first = std::static_pointer_cast<IfStatementNode>(body[at]);
        std::vector<Fission::ScopeMap::Span> spans;
        if (const auto span = m_map->SpanOf(first.get()))
            spans.push_back(*span);
        else
            return;
        while (at + 1 < body.size() && !then.dead && !otherwise.dead) {
            Fission::CheckDecompileDeadline();
            const auto second = NodeCast<IfStatementNode>(body[at + 1]);
            if (!second)
                return;
            const auto one = Settled(second->condition, then), other = Settled(second->condition, otherwise);
            if (!one || !other || *one == *other)
                return;
            bool changed = false;
            const std::function<void(const Expr &)> check = [&](const Expr &part) {
                if (const uint32_t variable = m_map->Of(part); variable != kNone)
                    changed |= std::ranges::any_of(spans, [&](const auto &span) { return m_map->WrittenIn(variable, span); });
                ForEachSubExpression(part, check);
            };
            check(second->condition);
            const bool complement = !*one && Empty(first->elseBranch) && Empty(second->elseBranch);
            if (changed ? !m_threads : !complement)
                return;
            const auto append = [&](std::shared_ptr<BlockStatementNode> &arm, const std::shared_ptr<BlockStatementNode> &rest) {
                if (Empty(rest))
                    return;
                if (!arm)
                    arm = Fission::MakeShared<BlockStatementNode>();
                arm->body.insert(arm->body.end(), rest->body.begin(), rest->body.end());
            };
            const auto &follows = *one ? second->thenBranch : second->elseBranch;
            const auto &instead = *one ? second->elseBranch : second->thenBranch;
            if ((!Empty(first->thenBranch) && !Empty(follows) && Declares(first->thenBranch->body)) ||
                (!Empty(first->elseBranch) && !Empty(instead) && Declares(first->elseBranch->body)))
                return;
            const auto span = m_map->SpanOf(second.get());
            if (!span)
                return;
            if (!Empty(follows))
                WalkBlock(follows->body, then, nullptr);
            if (!Empty(instead))
                WalkBlock(instead->body, otherwise, nullptr);
            append(first->thenBranch, follows);
            append(first->elseBranch, instead);
            first->bEmptyElse = first->bEmptyThen = false;
            spans.push_back(*span);
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(at) + 1);
        }
    }

    // `next` is the test made once `body` runs off its end
    void WalkBlock(std::vector<Stmt> &body, Env &env, const Next *next) {
        for (size_t at = 0; at < body.size(); ++at) {
            Fission::CheckDecompileDeadline();
            const Stmt statement = body[at];
            if (!statement)
                continue;
            if (env.dead) {
                // a comment, or a statement after one that leaves: only the arms this pass opened put code here
                if (statement->nodeKind != ASTNodeKind::Comment) {
                    body.resize(at);
                    return;
                }
                continue;
            }
            if (statement->nodeKind == ASTNodeKind::IfStatement) {
                const auto test = std::static_pointer_cast<IfStatementNode>(statement);
                WalkExpression(test->condition, env);
                if (const auto outcome = Settled(test->condition, env)) {
                    const auto arm = *outcome ? test->thenBranch : test->elseBranch;
                    body.erase(body.begin() + static_cast<std::ptrdiff_t>(at));
                    if (!Empty(arm)) {
                        if (Declares(arm->body) && (at < body.size() || next)) {
                            const auto scope = Fission::MakeShared<BlockStatementNode>();
                            scope->bEmitAsDoBlock = true;
                            scope->body = arm->body;
                            WalkBlock(scope->body, env, nullptr);
                            body.insert(body.begin() + static_cast<std::ptrdiff_t>(at), scope);
                            continue;
                        }
                        body.insert(body.begin() + static_cast<std::ptrdiff_t>(at), arm->body.begin(), arm->body.end());
                    }
                    --at;
                    continue;
                }
                Trim(test->condition, env);
                if (next && at + 1 == body.size() && SoleBreak(statement) && Quiet(test->condition, env)) {
                    Env leaving = env;
                    Assume(leaving, test->condition, true);
                    if (const auto stops = Settled(next->test, leaving); stops && *stops != next->goesOn) {
                        body.pop_back();
                        return;
                    }
                }
                Env then = env, otherwise = std::move(env);
                Assume(then, test->condition, true);
                Assume(otherwise, test->condition, false);
                const Next *after = at + 1 == body.size() ? next : nullptr;
                if (test->thenBranch)
                    WalkBlock(test->thenBranch->body, then, after);
                if (!Empty(test->elseBranch)) {
                    WalkBlock(test->elseBranch->body, otherwise, after);
                    if (test->elseBranch->body.empty())
                        test->elseBranch = nullptr;
                }
                JoinFollowing(body, at, then, otherwise);
                env = Joined(then, otherwise);
                env.dead = then.dead && otherwise.dead;
                continue;
            }
            WalkStatement(statement, env);
        }
    }

    void WalkStatement(const Stmt &statement, Env &env) {
        switch (statement->nodeKind) {
        case ASTNodeKind::Comment:
            return;
        case ASTNodeKind::BlockStatement:
            WalkBlock(std::static_pointer_cast<BlockStatementNode>(statement)->body, env, nullptr);
            return;
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            ForgetWritten(env, statement.get());
            Trim(loop->condition, env);
            WalkExpression(loop->condition, env);
            Env inside = env;
            Assume(inside, loop->condition, true);
            const bool breaks = loop->body && HasBreak(loop->body->body);
            const Next next{loop->condition, true};
            if (loop->body)
                WalkBlock(loop->body->body, inside, &next);
            if (!breaks)
                Assume(env, loop->condition, false);
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            const bool breaks = loop->body && HasBreak(loop->body->body);
            ForgetWritten(env, statement.get());
            Env inside = env;
            const Next next{loop->condition, false};
            if (loop->body)
                WalkBlock(loop->body->body, inside, &next);
            // a `continue` reaches the test with less known
            WalkExpression(loop->condition, env);
            if (!breaks)
                Assume(env, loop->condition, true);
            return;
        }
        case ASTNodeKind::ForNumeric:
            WalkNumericFor(std::static_pointer_cast<ForNumericNode>(statement), env);
            return;
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            WalkOperands(statement, env);
            ForgetWritten(env, statement.get());
            Env inside = env;
            if (loop->body)
                WalkBlock(loop->body->body, inside, nullptr);
            return;
        }
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            WalkOperands(statement, env);
            StoreAll(env, declaration->identifier, declaration->extraIdentifiers, declaration->value, declaration->extraValues, true);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto store = std::static_pointer_cast<AssignmentStatementNode>(statement);
            WalkOperands(statement, env);
            StoreAll(env, store->left, store->extraLeft, store->right, store->extraRight, false);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto store = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            WalkOperands(statement, env);
            Store(env, store->left, Computed(store->op.substr(0, store->op.find('=')), store->left, store->right, env));
            return;
        }
        default:
            break;
        }
        if (Leaves(statement)) {
            WalkOperands(statement, env);
            env.dead = true;
            return;
        }
        if (Expr expression = AsExpression(statement))
            WalkExpression(expression, env);
        else
            WalkOperands(statement, env);
        ForgetWritten(env, statement.get());
    }

    void StoreAll(Env &env, const Expr &target, const std::vector<Expr> &targets, const Expr &value, const std::vector<Expr> &values, bool declares) const {
        std::vector<std::pair<Expr, Fact>> stores;
        const auto several = [](const Expr &last) {
            return last && (last->nodeKind == ASTNodeKind::CallExpression || last->nodeKind == ASTNodeKind::MethodCallExpression ||
                            last->nodeKind == ASTNodeKind::VarArgExpression);
        };
        const bool spreads = several(values.empty() ? value : values.back());
        for (size_t index = 0; index <= targets.size(); ++index) {
            const Expr &source = index == 0 ? value : index <= values.size() ? values[index - 1] : Expr{};
            Fact fact;
            if (source)
                fact = Stored(source, env);
            else if (declares && !spreads)
                fact.equal = Constant{}, fact.truthy = false;
            stores.emplace_back(index == 0 ? target : targets[index - 1], std::move(fact));
        }
        for (auto &[place, fact] : stores)
            Store(env, place, std::move(fact));
    }

    void WalkNumericFor(const std::shared_ptr<ForNumericNode> &loop, Env &env) {
        for (Expr *slot : {&loop->startVariable, &loop->maxIncreased, &loop->increaseBy})
            WalkExpression(*slot, env);
        const Fact start = Stored(loop->startVariable, env), limit = Stored(loop->maxIncreased, env);
        const auto step = AsLiteral<NumberLiteralNode>(loop->increaseBy);
        const double amount = step ? step->value : loop->increaseBy ? 0 : 1;
        ForgetWritten(env, loop.get());
        Env inside = env;
        Fact counter;
        counter.number.emplace();
        if (Fission::IsFiniteDouble(amount) && amount != 0) {
            counter.number->mayBeNaN = false;
            const auto &first = amount > 0 ? start : limit, &last = amount > 0 ? limit : start;
            if (first.number && first.number->low)
                counter.number->low = first.number->low, counter.number->lowOpen = first.number->lowOpen;
            if (last.number && last.number->high)
                counter.number->high = last.number->high, counter.number->highOpen = last.number->highOpen;
        }
        const uint32_t variable = m_map->Of(loop->loopVariable), bound = Tracked(loop->maxIncreased);
        Store(inside, loop->loopVariable, std::move(counter));
        const auto span = m_map->SpanOf(loop.get());
        if (variable != kNone && Stable(variable) && bound != kNone && bound != variable && limit.number && span && !m_map->WrittenIn(bound, *span) &&
            Fission::IsFiniteDouble(amount) && amount != 0)
            Learn(inside, amount > 0 ? Relation{variable, bound, Order::LessEqual, true} : Relation{bound, variable, Order::LessEqual, true});
        if (loop->lpLoopBody)
            WalkBlock(loop->lpLoopBody->body, inside, nullptr);
    }
};
