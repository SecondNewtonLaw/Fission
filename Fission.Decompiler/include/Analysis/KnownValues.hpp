//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include <boost/unordered/unordered_flat_set.hpp>

namespace Fission {

// What the variables of a function hold where that is known, and what its code makes of them. Nothing here runs a metamethod or
// reads a global, so what is worked out is what any run gives.
class KnownValues {
  protected:
    using Stmt = std::shared_ptr<Statement>;
    using Expr = std::shared_ptr<Expression>;
    using Body = std::vector<Stmt>;
    using Map = ScopeMap;
    using Span = Map::Span;

    static constexpr size_t kMaxEntries = 256;
    static constexpr size_t kMaxText = 4096;
    static constexpr int kMaxDepth = 200;
    static constexpr double kExact = 9007199254740992.0;

    struct Table;
    // a scalar, or a table of scalars nothing reaches but through the variables holding it: one object for each table there is
    using Value = std::variant<std::monostate, bool, double, std::string, std::shared_ptr<const Table>>;
    struct Table {
        // from 1 on; the last is not nil
        std::vector<Value> items;
        std::map<std::string, Value> fields;
        // several variables held it at once, and one whose value is no longer known still may
        bool shared = false;
    };
    // what variables of the running function hold, by binding; any other may hold anything
    using State = std::map<uint32_t, Value>;

    std::optional<Map> m_map;
    // whose variables a State is about
    uint32_t m_function = 0;
    // a variable of any function never written again holds the literal it was declared with
    bool m_followsConstants = false;

    void Load(const Body &root) {
        m_map.emplace(root);
        m_changedInClosure.clear();
        m_handedInClosure.clear();
        for (const auto &occurrence : m_map->Occurrences())
            if (occurrence.binding != Map::kNone && m_map->Bindings()[occurrence.binding].function != occurrence.function) {
                if (Changes(occurrence))
                    m_changedInClosure.insert(occurrence.binding);
                else if (occurrence.use == Map::Use::Value && m_map->Bindings()[occurrence.binding].escapes)
                    m_handedInClosure.insert(occurrence.binding);
            }
    }

    // keeps what holds in `other` too
    static void Meet(State &state, const State &other) {
        boost::unordered_flat_set<uint32_t> apart;
        for (const auto &[binding, value] : state) {
            const auto found = other.find(binding);
            if (found == other.end() || !Same(value, found->second) || ((IsShared(state, binding) || IsShared(other, binding)) && value != found->second))
                apart.insert(binding);
        }
        std::erase_if(state, [&](const auto &entry) { return apart.contains(entry.first); });
    }

    static bool IsScalar(const Expr &expression) {
        return AsLiteral<NumberLiteralNode>(expression) || AsLiteral<StringLiteralNode>(expression) || AsLiteral<BooleanLiteralNode>(expression);
    }

    static bool IsNil(const Value &value) { return std::holds_alternative<std::monostate>(value); }
    static bool IsTable(const Value &value) { return std::holds_alternative<std::shared_ptr<const Table>>(value); }

    static bool Truthy(const Value &value) {
        const auto *boolean = std::get_if<bool>(&value);
        return boolean ? *boolean : !IsNil(value);
    }

    static bool Same(const Value &left, const Value &right) {
        if (left.index() != right.index())
            return false;
        if (const auto *number = std::get_if<double>(&left))
            return std::bit_cast<uint64_t>(*number) == std::bit_cast<uint64_t>(std::get<double>(right));
        if (!IsTable(left))
            return left == right;
        const Table &one = *std::get<std::shared_ptr<const Table>>(left), &other = *std::get<std::shared_ptr<const Table>>(right);
        return std::ranges::equal(one.items, other.items, [](const Value &a, const Value &b) { return Same(a, b); }) &&
               std::ranges::equal(one.fields, other.fields, [](const auto &a, const auto &b) { return a.first == b.first && Same(a.second, b.second); });
    }

    static bool Same(const State &left, const State &right) {
        return std::ranges::equal(left, right, [](const auto &a, const auto &b) { return a.first == b.first && Same(a.second, b.second); });
    }

    // a number every way of writing it gives back: neither NaN, an infinity nor -0
    static std::optional<Value> Number(const double value) {
        if (!IsFiniteDouble(value) || std::bit_cast<uint64_t>(value) == 0x8000000000000000ULL)
            return std::nullopt;
        return Value{value};
    }

    static bool IsWhole(const double value) { return std::floor(value) == value && std::fabs(value) <= kExact; }

    static std::optional<Value> Power(const double base, double exponent) {
        if (!IsWhole(base) || !IsWhole(exponent) || exponent < 0 || exponent > 64)
            return std::nullopt;
        double result = 1;
        for (; exponent > 0; --exponent) {
            result *= base;
            if (std::fabs(result) > kExact)
                return std::nullopt;
        }
        return Number(result);
    }

    static std::optional<Value> Operate(const std::string &op, const Value &left, const Value &right) {
        if (op == "==" || op == "~=")
            return IsTable(left) && IsTable(right) ? std::nullopt : std::optional{Value{Same(left, right) == (op == "==")}};
        const auto ordered = [&](const auto &a, const auto &b) -> std::optional<Value> {
            if (op == "<")
                return Value{a < b};
            if (op == "<=")
                return Value{a <= b};
            if (op == ">")
                return Value{a > b};
            if (op == ">=")
                return Value{a >= b};
            return std::nullopt;
        };
        if (const auto *a = std::get_if<double>(&left), *b = std::get_if<double>(&right); a && b) {
            if (op == "+")
                return Number(*a + *b);
            if (op == "-")
                return Number(*a - *b);
            if (op == "*")
                return Number(*a * *b);
            if (op == "/")
                return *b != 0 ? Number(*a / *b) : std::nullopt;
            if (op == "//" || op == "%") {
                if (*b == 0 || !IsWhole(*a) || !IsWhole(*b))
                    return std::nullopt;
                const double quotient = std::floor(*a / *b);
                return Number(op == "%" ? *a - quotient * *b : quotient);
            }
            return op == "^" ? Power(*a, *b) : ordered(*a, *b);
        }
        if (const auto *a = std::get_if<std::string>(&left), *b = std::get_if<std::string>(&right); a && b)
            return op != ".." ? ordered(*a, *b) : a->size() + b->size() <= kMaxText ? std::optional{Value{*a + *b}} : std::nullopt;
        return std::nullopt;
    }

    // `table` with `value` under `key`; none where what it holds would no longer be known
    static std::optional<Table> Stored(Table table, const Value &key, const Value &value) {
        if (IsTable(value) || table.items.size() + table.fields.size() >= kMaxEntries)
            return std::nullopt;
        if (const auto *name = std::get_if<std::string>(&key)) {
            if (IsNil(value))
                table.fields.erase(*name);
            else
                table.fields.insert_or_assign(*name, value);
            return table;
        }
        const auto *at = std::get_if<double>(&key);
        if (!at || !IsWhole(*at) || *at < 1 || *at > static_cast<double>(table.items.size() + 1))
            return std::nullopt;
        const auto index = static_cast<size_t>(*at) - 1;
        if (index == table.items.size())
            table.items.push_back(value);
        else
            table.items[index] = value;
        Trim(table.items);
        return table;
    }

    static void Trim(std::vector<Value> &items) {
        while (!items.empty() && IsNil(items.back()))
            items.pop_back();
    }

    static std::optional<Value> Loaded(const Value &base, const Value &key) {
        const auto *held = std::get_if<std::shared_ptr<const Table>>(&base);
        if (!held || IsTable(key))
            return std::nullopt;
        const Table &table = **held;
        if (const auto *name = std::get_if<std::string>(&key)) {
            const auto found = table.fields.find(*name);
            return found == table.fields.end() ? Value{} : found->second;
        }
        const auto *at = std::get_if<double>(&key);
        if (!at || !IsWhole(*at) || *at < 1 || *at > static_cast<double>(table.items.size()))
            return Value{};
        return table.items[static_cast<size_t>(*at) - 1];
    }

    static std::optional<Value> Length(const Value &value) {
        if (const auto *text = std::get_if<std::string>(&value))
            return Value{static_cast<double>(text->size())};
        const auto *held = std::get_if<std::shared_ptr<const Table>>(&value);
        // with a nil among the items more than one length is right
        if (!held || std::ranges::any_of((*held)->items, IsNil))
            return std::nullopt;
        return Value{static_cast<double>((*held)->items.size())};
    }

    static Expr LiteralOf(const Value &value) {
        if (IsNil(value))
            return MakeShared<NilLiteralNode>();
        if (const auto *boolean = std::get_if<bool>(&value))
            return MakeShared<BooleanLiteralNode>(*boolean);
        if (const auto *number = std::get_if<double>(&value))
            return MakeShared<NumberLiteralNode>(*number);
        if (const auto *text = std::get_if<std::string>(&value))
            return MakeShared<StringLiteralNode>(*text);
        return nullptr;
    }

    // the key of a constructor's `name = value` or `[key] = value`
    [[nodiscard]] std::optional<Value> KeyOf(const BinaryExpressionNode &entry, const State &state) const {
        if (const auto *name = NodeAs<IdentifierExpressionNode>(entry.left); name && entry.nodeKind == ASTNodeKind::BinaryExpression)
            return name->identifier ? std::optional{Value{name->identifier->name}} : std::nullopt;
        const auto *member = NodeAs<MemberExpressionNode>(entry.left);
        return Evaluate(member && !member->table ? member->key : entry.left, state);
    }

    [[nodiscard]] std::optional<Value> Constructed(const TableLiteralNode &literal, const State &state) const {
        Table table;
        std::vector<Value> items;
        bool numbered = false;
        if (literal.expressions.size() > kMaxEntries)
            return std::nullopt;
        for (const auto &entry : literal.expressions) {
            const auto *pair = NodeAs<BinaryExpressionNode>(entry);
            if (pair && pair->op != "=")
                pair = nullptr;
            const auto value = Evaluate(pair ? pair->right : entry, state);
            if (!value || IsTable(*value))
                return std::nullopt;
            if (!pair) {
                items.push_back(*value);
                continue;
            }
            const auto key = KeyOf(*pair, state);
            auto stored = key ? Stored(std::move(table), *key, *value) : std::nullopt;
            if (!stored)
                return std::nullopt;
            table = std::move(*stored);
            numbered = numbered || std::holds_alternative<double>(*key);
        }
        // `{[1] = a, b}`: which of the two is kept is not told by their order
        if (numbered && !items.empty())
            return std::nullopt;
        if (!numbered)
            table.items = std::move(items);
        Trim(table.items);
        return Value{std::make_shared<const Table>(std::move(table))};
    }

    // `(function(parameters) local name = value return result end)(arguments)`, with any number of such locals
    [[nodiscard]] std::optional<Value> Applied(const CallExpressionNode &call, const State &state) const {
        const auto *function = NodeAs<FunctionDeclarationNode>(call.callee);
        if (!function || !function->lpFunctionBody || function->lpFunctionBody->body.empty() || call.bSpreadsVarArgs || !call.rets.empty())
            return std::nullopt;
        const auto &body = function->lpFunctionBody->body;
        const auto *result = NodeAs<ReturnStatementNode>(body.back());
        if (!result || result->returnValues.size() != 1)
            return std::nullopt;
        std::vector<Value> arguments;
        for (const auto &argument : call.arguments) {
            const auto value = Evaluate(argument, state);
            if (!value)
                return std::nullopt;
            arguments.push_back(*value);
        }
        arguments.resize(std::max(arguments.size(), static_cast<size_t>(std::max(function->argumentCount, 0))));
        State inside = state;
        for (int32_t index = 0; index < function->argumentCount; ++index) {
            const auto argument = function->argumentsNames.find(index);
            const uint32_t parameter =
                argument == function->argumentsNames.end() || !argument->second ? Map::kNone : m_map->Of(argument->second->argumentName);
            if (parameter == Map::kNone)
                return std::nullopt;
            inside.insert_or_assign(parameter, arguments[static_cast<size_t>(index)]);
        }
        for (const auto &statement : std::span(body).first(body.size() - 1)) {
            if (IsNoop(statement))
                continue;
            const auto *local = NodeAs<VariableDeclarationNode>(statement);
            const uint32_t binding = local && local->extraIdentifiers.empty() && local->extraValues.empty() ? m_map->Of(local->identifier) : Map::kNone;
            const auto value = binding != Map::kNone ? Evaluate(local->value, inside) : std::nullopt;
            if (!value)
                return std::nullopt;
            inside.insert_or_assign(binding, *value);
        }
        return Evaluate(result->returnValues.front(), inside);
    }

    // What the expression gives, if working it out does nothing else.
    [[nodiscard]] std::optional<Value> Evaluate(const Expr &expression, const State &state) const {
        if (!expression || m_depth >= kMaxDepth)
            return std::nullopt;
        struct Deeper {
            int &depth;
            explicit Deeper(int &at) : depth(at) { ++depth; }
            ~Deeper() { --depth; }
        } const deeper{m_depth};
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue: {
            if (const auto number = AsLiteral<NumberLiteralNode>(expression))
                return Number(number->value);
            if (const auto text = AsLiteral<StringLiteralNode>(expression))
                return Value{text->value};
            if (const auto boolean = AsLiteral<BooleanLiteralNode>(expression))
                return Value{boolean->value};
            if (AsLiteral<NilLiteralNode>(expression))
                return Value{};
            const auto table = AsLiteral<TableLiteralNode>(expression);
            return table ? Constructed(*table, state) : std::nullopt;
        }
        case ASTNodeKind::IdentifierExpression: {
            const uint32_t binding = m_map->Of(expression);
            const auto found = state.find(binding);
            if (found != state.end())
                return found->second;
            if (!m_followsConstants || binding == Map::kNone || !m_map->IsConstant(binding) || !IsScalar(m_map->Bindings()[binding].value))
                return std::nullopt;
            return Evaluate(m_map->Bindings()[binding].value, state);
        }
        case ASTNodeKind::MemberExpression: {
            const auto *member = NodeAs<MemberExpressionNode>(expression);
            const auto key = AsLiteral<StringLiteralNode>(member->key);
            const auto base = key ? Evaluate(member->table, state) : std::nullopt;
            return base ? Loaded(*base, Value{key->value}) : std::nullopt;
        }
        case ASTNodeKind::IndexExpression: {
            const auto *index = NodeAs<IndexExpressionNode>(expression);
            const auto base = Evaluate(index->left, state);
            const auto key = base ? Evaluate(index->right, state) : std::nullopt;
            return key ? Loaded(*base, *key) : std::nullopt;
        }
        case ASTNodeKind::UnaryExpression: {
            const auto *unary = NodeAs<UnaryExpressionNode>(expression);
            const auto operand = Evaluate(unary->operand, state);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return Value{!Truthy(*operand)};
            if (unary->op == "#")
                return Length(*operand);
            const auto *number = std::get_if<double>(&*operand);
            return number && unary->op == "-" ? Number(-*number) : std::nullopt;
        }
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = NodeAs<BinaryExpressionNode>(expression);
            const auto left = Evaluate(binary->left, state);
            if (!left)
                return std::nullopt;
            if (binary->op == "and" || binary->op == "or")
                return Truthy(*left) == (binary->op == "and") ? Evaluate(binary->right, state) : left;
            const auto right = Evaluate(binary->right, state);
            return right ? Operate(binary->op, *left, *right) : std::nullopt;
        }
        case ASTNodeKind::IfExpression: {
            const auto *choice = NodeAs<IfExpressionNode>(expression);
            const auto test = Evaluate(choice->condition, state);
            return test ? Evaluate(Truthy(*test) ? choice->thenExpr : choice->elseExpr, state) : std::nullopt;
        }
        case ASTNodeKind::CallExpression:
            return Applied(*NodeAs<CallExpressionNode>(expression), state);
        default:
            return std::nullopt;
        }
    }

    static bool Changes(const Map::Occurrence &occurrence) { return occurrence.access != Map::Access::Read || occurrence.use == Map::Use::FieldWrite; }

    static const Table *Held(const State &state, const uint32_t binding) {
        const auto found = state.find(binding);
        const auto *table = found == state.end() ? nullptr : std::get_if<std::shared_ptr<const Table>>(&found->second);
        return table ? table->get() : nullptr;
    }

    static bool IsShared(const State &state, const uint32_t binding) {
        const auto *table = Held(state, binding);
        return table && table->shared;
    }

    template <typename Drops> static void DropTables(State &state, const Drops &drops) {
        std::erase_if(state, [&](const auto &entry) {
            const auto *table = std::get_if<std::shared_ptr<const Table>>(&entry.second);
            return table && drops(**table);
        });
    }

    // drops what is known of what the occurrence may change: a variable, a table it writes into, or one it hands out whole
    void Forget(const Map::Occurrence &occurrence, State &state) const {
        if (occurrence.binding == Map::kNone)
            return;
        const auto *held = Held(state, occurrence.binding);
        if (occurrence.use == Map::Use::FieldWrite)
            DropTables(state, [&](const Table &table) { return &table == held || table.shared; });
        else if (held && occurrence.use == Map::Use::Value && occurrence.access == Map::Access::Read && m_map->Bindings()[occurrence.binding].escapes)
            DropTables(state, [&](const Table &table) { return &table == held; });
        if (Changes(occurrence))
            state.erase(occurrence.binding);
    }

    // drops what is known of all the variables the piece may change
    void Forget(const Span &span, State &state) const {
        const auto &all = m_map->Occurrences();
        for (auto at = std::ranges::lower_bound(all, span.begin, {}, &Map::Occurrence::at); at != all.end() && at->at < span.end && !state.empty(); ++at)
            Forget(*at, state);
    }

    // drops the tables working the expression out hands out
    void HandOut(const Expr &expression, State &state) const {
        if (!expression || state.empty())
            return;
        if (const auto *occurrence = m_map->Find(expression.get()); occurrence && occurrence->access == Map::Access::Read)
            Forget(*occurrence, state);
        ForEachSubExpression(expression, [&](const Expr &child) { HandOut(child, state); });
    }

    // Stores in a variable, or in a field of the table it holds; false unless that is all the store does.
    bool Store(const Expr &target, const std::optional<Value> &value, State &state) const {
        const auto *member = NodeAs<MemberExpressionNode>(target);
        const auto *index = NodeAs<IndexExpressionNode>(target);
        if (!member && !index) {
            const uint32_t binding = m_map->Of(target);
            if (binding == Map::kNone)
                return false;
            const auto &variable = m_map->Bindings()[binding];
            if (!value || variable.function != m_function || variable.uncertain || m_changedInClosure.contains(binding) ||
                (IsTable(*value) && m_handedInClosure.contains(binding))) {
                state.erase(binding);
                return false;
            }
            state.insert_or_assign(binding, *value);
            if (const auto *table = Held(state, binding))
                if (std::ranges::any_of(state, [&](const auto &entry) { return entry.first != binding && Held(state, entry.first) == table; })) {
                    Table shared = *table;
                    shared.shared = true;
                    Replace(state, table, std::make_shared<const Table>(std::move(shared)));
                }
            return true;
        }
        const uint32_t base = m_map->Of(member ? member->table : index->left);
        const auto held = state.find(base);
        if (held == state.end()) {
            DropTables(state, [](const Table &other) { return other.shared; });
            return false;
        }
        const auto *table = std::get_if<std::shared_ptr<const Table>>(&held->second);
        const auto name = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        const auto key = member ? (name ? std::optional{Value{name->value}} : std::nullopt) : Evaluate(index->right, state);
        auto stored = table && key && value ? Stored(**table, *key, *value) : std::nullopt;
        if (!stored) {
            if (table)
                DropTables(state, [old = table->get()](const Table &other) { return &other == old; });
            else
                state.erase(held);
            return false;
        }
        Replace(state, table->get(), std::make_shared<const Table>(std::move(*stored)));
        return true;
    }

    // every variable that holds `from` holds `to`
    static void Replace(State &state, const Table *from, const std::shared_ptr<const Table> &to) {
        const auto keep = to;
        for (auto &entry : state)
            if (auto *table = std::get_if<std::shared_ptr<const Table>>(&entry.second); table && table->get() == from)
                *table = keep;
    }

    // `targets = values`, or a declaration; false unless that is all known
    bool Assign(const std::vector<Expr> &targets, const std::vector<Expr> &values, const Span &span, State &state) const {
        std::vector<uint32_t> bindings;
        for (const auto &target : targets)
            bindings.push_back(m_map->Of(target));
        std::ranges::sort(bindings);
        if (targets.size() > 1 && (bindings.back() == Map::kNone || std::ranges::adjacent_find(bindings) != bindings.end())) {
            Forget(span, state);
            return false;
        }
        std::vector<std::optional<Value>> results;
        bool known = true;
        for (const auto &value : values) {
            results.push_back(Evaluate(value, state));
            known = known && results.back().has_value();
        }
        // each store may put another object in place of a table the others are to share
        if (targets.size() > 1 && std::ranges::any_of(results, [&](const auto &result) { return result && IsTable(*result); })) {
            Forget(span, state);
            return false;
        }
        const bool more = !values.empty() && IsMultiValue(values.back());
        results.resize(std::max(results.size(), targets.size()), more ? std::nullopt : std::optional{Value{}});
        for (size_t index = 0; index < targets.size(); ++index)
            known = Store(targets[index], results[index], state) && known;
        return known;
    }

    static std::vector<Expr> Joined(const Expr &first, const std::vector<Expr> &rest) {
        std::vector<Expr> all;
        if (first)
            all.push_back(first);
        all.insert(all.end(), rest.begin(), rest.end());
        return all;
    }

    static Stmt Unwrapped(const Stmt &statement) {
        const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
        return wrapped ? Stmt(wrapped->expression) : statement;
    }

    // Runs a statement that holds no block; false unless everything it does is known and shows in the state.
    bool Step(const Stmt &statement, State &state) const {
        if (Performed(statement, state))
            return true;
        if (const auto expression = AsExpression(statement))
            HandOut(expression, state);
        ForEachStatementExpression(statement, [&](const Expr &expression) { HandOut(expression, state); });
        return false;
    }

    bool Performed(const Stmt &statement, State &state) const {
        const auto span = m_map->SpanOf(statement.get());
        if (!span) {
            state.clear();
            return false;
        }
        if (IsNoop(statement))
            return true;
        const Stmt inner = Unwrapped(statement);
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(inner))
            return Assign(Joined(declaration->identifier, declaration->extraIdentifiers), Joined(declaration->value, declaration->extraValues), *span, state);
        if (const auto *assignment = NodeAs<AssignmentStatementNode>(inner))
            return Assign(Joined(assignment->left, assignment->extraLeft), Joined(assignment->right, assignment->extraRight), *span, state);
        if (const auto *compound = NodeAs<CompoundBinaryExpressionNode>(inner)) {
            const auto left = Evaluate(compound->left, state), right = Evaluate(compound->right, state);
            return Store(compound->left, left && right ? Operate(compound->op, *left, *right) : std::nullopt, state);
        }
        if (Evaluate(AsExpression(inner), state))
            return true;
        Forget(*span, state);
        return false;
    }

    static bool IsNoop(const Stmt &statement) {
        const Stmt inner = Unwrapped(statement);
        return !inner || inner->nodeKind == ASTNodeKind::Comment || inner->nodeKind == ASTNodeKind::NoExpression;
    }

  private:
    // variables a closure stores into, or into whose table it does
    boost::unordered_flat_set<uint32_t> m_changedInClosure;
    // variables whose value a closure hands out
    boost::unordered_flat_set<uint32_t> m_handedInClosure;
    mutable int m_depth = 0;
};

} // namespace Fission
