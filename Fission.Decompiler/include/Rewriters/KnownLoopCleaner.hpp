// Removes constant-controlled loops whose effects only reach locals dead after the loop.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "SafetyGuard.hpp"
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>

#include <algorithm>
#include <cmath>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

static int CountKnownControlStatement(const std::shared_ptr<Statement> &statement);

static int CountKnownControlBlock(const std::vector<std::shared_ptr<Statement>> &body) {
    int count = 0;
    for (const auto &statement : body)
        count += CountKnownControlStatement(statement);
    return count;
}

static int CountKnownControlExpression(const std::shared_ptr<Expression> &expression) {
    if (!expression)
        return 0;
    if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
        const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
        return function->lpFunctionBody ? CountKnownControlBlock(function->lpFunctionBody->body) : 0;
    }
    int count = 0;
    ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { count += CountKnownControlExpression(child); });
    return count;
}

static int CountKnownControlStatement(const std::shared_ptr<Statement> &statement) {
    if (!statement)
        return 0;
    switch (statement->nodeKind) {
    case ASTNodeKind::IfStatement: {
        const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
        int count = 1;
        count += CountKnownControlExpression(branch->condition);
        if (branch->thenBranch)
            count += CountKnownControlBlock(branch->thenBranch->body);
        if (branch->elseBranch)
            count += CountKnownControlBlock(branch->elseBranch->body);
        return count;
    }
    case ASTNodeKind::WhileStatement: {
        const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
        return 1 + CountKnownControlExpression(loop->condition) + (loop->body ? CountKnownControlBlock(loop->body->body) : 0);
    }
    case ASTNodeKind::RepeatStatement: {
        const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
        return 1 + CountKnownControlExpression(loop->condition) + (loop->body ? CountKnownControlBlock(loop->body->body) : 0);
    }
    case ASTNodeKind::ForNumeric: {
        const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
        int count = 1;
        count += CountKnownControlExpression(loop->startVariable);
        count += CountKnownControlExpression(loop->maxIncreased);
        count += CountKnownControlExpression(loop->increaseBy);
        if (loop->lpLoopBody)
            count += CountKnownControlBlock(loop->lpLoopBody->body);
        return count;
    }
    case ASTNodeKind::ForGeneral: {
        const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
        int count = 1 + CountKnownControlExpression(loop->generator);
        if (loop->body)
            count += CountKnownControlBlock(loop->body->body);
        return count;
    }
    case ASTNodeKind::BreakStatement:
        return 1;
    case ASTNodeKind::BlockStatement:
        return CountKnownControlBlock(std::static_pointer_cast<BlockStatementNode>(statement)->body);
    case ASTNodeKind::ExpressionStatement: {
        const auto wrapped = std::static_pointer_cast<ExpressionStatementNode>(statement);
        return CountKnownControlExpression(wrapped->expression);
    }
    case ASTNodeKind::VariableDeclaration: {
        const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
        int count = CountKnownControlExpression(declaration->value);
        for (const auto &value : declaration->extraValues)
            count += CountKnownControlExpression(value);
        return count;
    }
    case ASTNodeKind::AssignmentStatement: {
        const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
        int count = CountKnownControlExpression(assignment->right);
        for (const auto &value : assignment->extraRight)
            count += CountKnownControlExpression(value);
        return count;
    }
    default: {
        int count = 0;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { count += CountKnownControlExpression(expression); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { count += CountKnownControlBlock(nested); });
        return count;
    }
    }
}

class KnownLoopCleaner {
  public:
    explicit KnownLoopCleaner(const bool allowLoopFolding = true) : m_allowLoopFolding(allowLoopFolding) {}

    static size_t CountStatementsDeep(const std::vector<std::shared_ptr<Statement>> &body) {
        size_t count = 0;
        for (const auto &statement : body) {
            if (!statement)
                continue;
            ++count;
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
                count += CountStatementsDeep(function->lpFunctionBody->body);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { count += CountStatementsDeep(nested); });
        }
        return count;
    }

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        if (CountStatementsDeep(statements) > 3000)
            return;
        m_captured.clear();
        CollectCapturedBlock(statements, m_captured);
        m_functionRoot = &statements;
        CollectBindings(statements);
        m_scopes.clear();
        m_scopes.emplace_back();
        TransformBlock(statements);
        m_scopes.clear();
        m_functionRoot = nullptr;
        if (m_addsFunction)
            for (const auto &statement : statements)
                ForgetFunctionless(statement);
    }

  private:
    // a loop became a function here, in a body marked as holding none
    bool m_addsFunction = false;
    static void ForgetFunctionless(const std::shared_ptr<Statement> &statement) {
        const std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &value) {
            if (const auto function = NodeCast<FunctionDeclarationNode>(value)) {
                if (function->lpFunctionBody) {
                    function->lpFunctionBody->bHoldsNoFunction = false;
                    ForgetFunctionless(function->lpFunctionBody);
                }
            } else if (value)
                ForEachSubExpression(value, expression);
        };
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            expression(function);
        else if (statement) {
            ForEachStatementExpression(statement, expression);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { std::ranges::for_each(body, ForgetFunctionless); });
        }
    }

    struct TableData;
    using Value = std::variant<std::monostate, bool, double, std::string, std::shared_ptr<TableData>>;
    struct TableData {
        std::vector<Value> array;
        std::unordered_map<std::string, Value> fields;
    };
    struct Slot {
        std::optional<Value> value;
        std::shared_ptr<Identifier> id;
        const void *binding = nullptr;
    };
    using Scope = boost::unordered_node_map<std::string, Slot>;
    using Scopes = std::vector<Scope>;

    Scopes m_scopes;
    const std::vector<std::shared_ptr<Statement>> *m_functionRoot = nullptr;
    std::unordered_set<std::string> m_captured;
    int m_budget = 0;
    int m_changes = 0;
    std::unordered_map<const Expression *, const void *> m_exprBind;
    std::vector<std::unordered_map<std::string, const void *>> m_bindScopes;
    // the binding pass numbers each function on entry; a binding records the function it was declared in, and a function
    // the numbers its own body and the functions inside it took
    uint32_t m_bindClock = 0;
    std::vector<uint32_t> m_bindFunctions;
    boost::unordered_flat_map<const void *, uint32_t> m_bindingOwner;
    // each binding's declared name (none when it was bound under two), and while liveness runs, the names the function writes:
    // a binding whose name it never writes is one no loop of it asks about
    static constexpr uint32_t kNoName = std::numeric_limits<uint32_t>::max();
    boost::unordered_flat_map<std::string, uint32_t> m_nameIds;
    boost::unordered_flat_map<const void *, uint32_t> m_bindingNameIds;
    std::vector<uint32_t> m_writtenStamp;
    uint32_t m_liveEpoch = 0;
    bool m_liveFiltering = false;
    bool Tracked(const void *binding) const {
        if (!m_liveFiltering)
            return true;
        const auto name = m_bindingNameIds.find(binding);
        return name == m_bindingNameIds.end() || name->second >= m_writtenStamp.size() || m_writtenStamp[name->second] == m_liveEpoch;
    }
    boost::unordered_flat_map<const FunctionDeclarationNode *, std::pair<uint32_t, uint32_t>> m_functionSpan;
    bool m_emitting = false;
    bool m_symbolic = false;
    bool m_allowLoopFolding = true;
    // set on the cleaner run over an unrolled result, which starts no cleaner of its own
    bool m_nestedCleanup = false;
    bool m_allowLiveLoopFold = false;
    int m_dispatchId = 0;

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier || identifier->identifier->bIsGlobal)
            return nullptr;
        return &identifier->identifier->name;
    }

    static std::shared_ptr<Identifier> IdentifierOf(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && !identifier->identifier->bIsGlobal ? identifier->identifier : nullptr;
    }

    static bool Truthy(const Value &value) {
        if (std::holds_alternative<std::monostate>(value))
            return false;
        if (const auto *boolean = std::get_if<bool>(&value))
            return *boolean;
        return true;
    }

    static std::shared_ptr<Expression> LiteralValue(const Value &value) {
        if (const auto *number = std::get_if<double>(&value))
            return Fission::MakeShared<NumberLiteralNode>(*number);
        if (const auto *boolean = std::get_if<bool>(&value))
            return Fission::MakeShared<BooleanLiteralNode>(*boolean);
        if (const auto *text = std::get_if<std::string>(&value))
            return Fission::MakeShared<StringLiteralNode>(*text);
        return Fission::MakeShared<NilLiteralNode>();
    }

    static Value DeepCopyValue(const Value &value, std::unordered_map<const TableData *, std::shared_ptr<TableData>> &seen) {
        if (const auto *table = std::get_if<std::shared_ptr<TableData>>(&value)) {
            const auto found = seen.find(table->get());
            if (found != seen.end())
                return Value{found->second};
            auto copy = std::make_shared<TableData>();
            seen.emplace(table->get(), copy);
            copy->array.reserve((*table)->array.size());
            for (const auto &entry : (*table)->array)
                copy->array.push_back(DeepCopyValue(entry, seen));
            for (const auto &[key, entry] : (*table)->fields)
                copy->fields.emplace(key, DeepCopyValue(entry, seen));
            return Value{std::move(copy)};
        }
        return value;
    }

    static Value DeepCopyValue(const Value &value) {
        std::unordered_map<const TableData *, std::shared_ptr<TableData>> seen;
        return DeepCopyValue(value, seen);
    }

    static Scopes DeepCopyScopes(const Scopes &scopes) {
        std::unordered_map<const TableData *, std::shared_ptr<TableData>> seen;
        Scopes copy;
        copy.reserve(scopes.size());
        for (const auto &scope : scopes) {
            Scope copied;
            for (const auto &[name, slot] : scope)
                copied.emplace(name, Slot{slot.value ? std::optional<Value>{DeepCopyValue(*slot.value, seen)} : std::nullopt, slot.id, slot.binding});
            copy.push_back(std::move(copied));
        }
        return copy;
    }

    struct KnownValue {
        size_t depth;
        std::string name;
        Value value;
    };

    static std::vector<KnownValue> KnownValues(const Scopes &scopes) {
        std::vector<KnownValue> known;
        for (size_t depth = 0; depth < scopes.size(); ++depth)
            for (const auto &[name, slot] : scopes[depth])
                if (slot.value)
                    known.push_back({depth, name, *slot.value});
        return known;
    }

    static std::vector<KnownValue> TakeKnownValues(Scopes &scopes) {
        std::vector<KnownValue> known;
        for (size_t depth = 0; depth < scopes.size(); ++depth)
            for (auto &[name, slot] : scopes[depth])
                if (slot.value) {
                    known.push_back({depth, name, std::move(*slot.value)});
                    slot.value.reset();
                }
        return known;
    }

    // Gives the known slots private copies of their values, as DeepCopyScopes would.
    static void SeedKnownValues(Scopes &scopes, const std::vector<KnownValue> &known) {
        std::unordered_map<const TableData *, std::shared_ptr<TableData>> seen;
        for (const auto &entry : known) {
            const auto found = scopes[entry.depth].find(entry.name);
            if (found != scopes[entry.depth].end())
                found->second.value = DeepCopyValue(entry.value, seen);
        }
    }

    // Keeps a slot's value only where it matches `other`; the then arm's value wins.
    static void MergeKnownValues(Scopes &scopes, const std::vector<KnownValue> &other, bool otherIsThen) {
        boost::unordered_flat_map<std::pair<size_t, std::string_view>, const Value *, boost::hash<std::pair<size_t, std::string_view>>> index;
        index.reserve(other.size());
        for (const auto &entry : other)
            index.emplace(std::pair<size_t, std::string_view>{entry.depth, entry.name}, &entry.value);
        for (size_t depth = 0; depth < scopes.size(); ++depth)
            for (auto &[name, slot] : scopes[depth]) {
                if (!slot.value)
                    continue;
                const auto found = index.find(std::pair<size_t, std::string_view>{depth, name});
                if (found == index.end() || !SameKnown(*found->second, *slot.value))
                    slot.value.reset();
                else if (otherIsThen)
                    slot.value = *found->second;
            }
    }

    const Slot *FindConst(const Scopes &scopes, const std::string &name) const {
        for (auto scope = scopes.rbegin(); scope != scopes.rend(); ++scope) {
            const auto found = scope->find(name);
            if (found != scope->end())
                return &found->second;
        }
        return nullptr;
    }

    static bool Finite(double value) { return Fission::IsFiniteDouble(value); }

    static std::optional<double> Number(const Value &value) {
        if (const auto *number = std::get_if<double>(&value))
            return *number;
        return std::nullopt;
    }

    static std::optional<std::string> String(const Value &value) {
        if (const auto *text = std::get_if<std::string>(&value))
            return *text;
        return std::nullopt;
    }

    static std::shared_ptr<TableData> Table(const Value &value) {
        if (const auto *table = std::get_if<std::shared_ptr<TableData>>(&value))
            return *table;
        return nullptr;
    }

    static double TableLength(const TableData &table) {
        double length = 0;
        while (static_cast<size_t>(length) < table.array.size()) {
            if (std::holds_alternative<std::monostate>(table.array[static_cast<size_t>(length)]))
                break;
            ++length;
        }
        return length;
    }

    static bool SetTableValue(TableData &table, const Value &key, const Value &value) {
        if (const auto *text = std::get_if<std::string>(&key)) {
            table.fields[*text] = value;
            return true;
        }
        if (const auto *number = std::get_if<double>(&key); number && *number >= 1 && std::floor(*number) == *number) {
            const size_t at = static_cast<size_t>(*number);
            if (at > 1024)
                return false;
            if (table.array.size() < at)
                table.array.resize(at, Value{std::monostate{}});
            table.array[at - 1] = value;
            return true;
        }
        return false;
    }

    static std::optional<std::string> FieldKey(const std::shared_ptr<Expression> &key) {
        if (const auto literal = AsLiteral<StringLiteralNode>(key))
            return literal->value;
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(key); identifier && identifier->identifier)
            return identifier->identifier->name;
        if (const auto member = NodeCast<MemberExpressionNode>(key); member && !member->table) {
            if (const auto field = AsLiteral<StringLiteralNode>(member->key))
                return field->value;
        }
        return std::nullopt;
    }

    std::optional<Value> Evaluate(const std::shared_ptr<Expression> &expression, const Scopes &scopes) const {
        if (!expression)
            return std::nullopt;
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return Value{literal->value};
        if (const auto literal = AsLiteral<IntegerLiteralNode>(expression))
            return Value{static_cast<double>(literal->value)};
        if (const auto literal = AsLiteral<StringLiteralNode>(expression))
            return Value{literal->value};
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return Value{literal->value};
        if (AsLiteral<NilLiteralNode>(expression))
            return Value{std::monostate{}};
        if (const auto *name = NameOf(expression)) {
            const auto *slot = FindConst(scopes, *name);
            if (slot && slot->value)
                return *slot->value;
            return std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            const auto operand = Evaluate(unary->operand, scopes);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return Value{!Truthy(*operand)};
            if (unary->op == "-") {
                if (const auto number = Number(*operand); number && Finite(*number))
                    return Value{-*number};
                return std::nullopt;
            }
            if (unary->op == "#") {
                if (const auto text = String(*operand))
                    return Value{static_cast<double>(text->size())};
                if (const auto table = Table(*operand))
                    return Value{TableLength(*table)};
                return std::nullopt;
            }
            return std::nullopt;
        }
        if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
            const auto base = Evaluate(member->table, scopes);
            if (!base)
                return std::nullopt;
            const auto table = Table(*base);
            const auto key = FieldKey(member->key);
            if (!table || !key)
                return std::nullopt;
            const auto found = table->fields.find(*key);
            return Value{found == table->fields.end() ? Value{std::monostate{}} : found->second};
        }
        if (const auto index = NodeCast<IndexExpressionNode>(expression)) {
            const auto base = Evaluate(index->left, scopes);
            const auto key = Evaluate(index->right, scopes);
            if (!base || !key)
                return std::nullopt;
            const auto table = Table(*base);
            if (!table)
                return std::nullopt;
            if (const auto number = Number(*key); number && *number >= 1 && std::floor(*number) == *number) {
                const size_t at = static_cast<size_t>(*number);
                if (at <= table->array.size())
                    return table->array[at - 1];
                return Value{std::monostate{}};
            }
            if (const auto text = String(*key)) {
                const auto found = table->fields.find(*text);
                return Value{found == table->fields.end() ? Value{std::monostate{}} : found->second};
            }
            return std::nullopt;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            const auto function = NodeCast<FunctionDeclarationNode>(call->callee);
            if (!function || !function->lpFunctionBody || function->lpFunctionBody->body.size() != 1)
                return std::nullopt;
            const auto ret = NodeCast<ReturnStatementNode>(function->lpFunctionBody->body.front());
            if (!ret || ret->returnValues.size() != 1 || call->arguments.size() > 8)
                return std::nullopt;
            Scopes inner = DeepCopyScopes(scopes);
            inner.emplace_back();
            for (size_t index = 0; index < call->arguments.size(); ++index) {
                const auto argument = Evaluate(call->arguments[index], scopes);
                if (!argument)
                    return std::nullopt;
                for (const auto &[slot, parameter] : function->argumentsNames)
                    if (slot == static_cast<int32_t>(index + 1) && parameter)
                        if (const auto *name = NameOf(parameter->argumentName))
                            inner.back()[*name] = Slot{*argument, IdentifierOf(parameter->argumentName), parameter.get()};
            }
            return Evaluate(ret->returnValues.front(), inner);
        }
        if (const auto literal = AsLiteral<TableLiteralNode>(expression)) {
            auto table = std::make_shared<TableData>();
            for (const auto &entry : literal->expressions) {
                if (!entry)
                    return std::nullopt;
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    std::optional<Value> key;
                    if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                        key = Evaluate(pair->left, scopes);
                    else if (const auto member = NodeCast<MemberExpressionNode>(pair->left); member && !member->table)
                        key = Evaluate(member->key, scopes);
                    else if (const auto field = FieldKey(pair->left))
                        key = Value{*field};
                    else
                        key = Evaluate(pair->left, scopes);
                    if (!key)
                        return std::nullopt;
                    const auto value = Evaluate(pair->right, scopes);
                    if (!value || !SetTableValue(*table, *key, *value))
                        return std::nullopt;
                    continue;
                }
                const auto value = Evaluate(entry, scopes);
                if (!value)
                    return std::nullopt;
                table->array.push_back(*value);
            }
            return Value{std::move(table)};
        }
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return std::nullopt;
        const auto left = Evaluate(binary->left, scopes);
        if (!left)
            return std::nullopt;
        if (binary->op == "and")
            return Truthy(*left) ? Evaluate(binary->right, scopes) : left;
        if (binary->op == "or")
            return Truthy(*left) ? left : Evaluate(binary->right, scopes);
        const auto right = Evaluate(binary->right, scopes);
        if (!right)
            return std::nullopt;
        const auto ln = Number(*left), rn = Number(*right);
        const auto ls = String(*left), rs = String(*right);
        if (binary->op == "..") {
            if (ls && rs)
                return Value{*ls + *rs};
            return std::nullopt;
        }
        if (ln && rn) {
            const double a = *ln, b = *rn;
            if (binary->op == "+" && Finite(a + b))
                return Value{a + b};
            if (binary->op == "-" && Finite(a - b))
                return Value{a - b};
            if (binary->op == "*" && Finite(a * b))
                return Value{a * b};
            if (binary->op == "/" && b != 0 && Finite(a / b))
                return Value{a / b};
            if (binary->op == "//" && b != 0 && Finite(std::floor(a / b)))
                return Value{std::floor(a / b)};
            if (binary->op == "%" && b != 0 && Finite(a - std::floor(a / b) * b))
                return Value{a - std::floor(a / b) * b};
            if (binary->op == "^" && Finite(std::pow(a, b)))
                return Value{std::pow(a, b)};
            if (binary->op == "==")
                return Value{a == b};
            if (binary->op == "~=")
                return Value{a != b};
            if (binary->op == "<")
                return Value{a < b};
            if (binary->op == "<=")
                return Value{a <= b};
            if (binary->op == ">")
                return Value{a > b};
            if (binary->op == ">=")
                return Value{a >= b};
        }
        if (ls && rs) {
            if (binary->op == "==")
                return Value{*ls == *rs};
            if (binary->op == "~=")
                return Value{*ls != *rs};
            if (binary->op == "<")
                return Value{*ls < *rs};
            if (binary->op == "<=")
                return Value{*ls <= *rs};
            if (binary->op == ">")
                return Value{*ls > *rs};
            if (binary->op == ">=")
                return Value{*ls >= *rs};
        }
        if (binary->op == "==" || binary->op == "~=") {
            const bool bothNil = std::holds_alternative<std::monostate>(*left) && std::holds_alternative<std::monostate>(*right);
            const bool sameKind = (std::holds_alternative<bool>(*left) && std::holds_alternative<bool>(*right)) ||
                                  (std::holds_alternative<double>(*left) && std::holds_alternative<double>(*right)) ||
                                  (std::holds_alternative<std::string>(*left) && std::holds_alternative<std::string>(*right));
            if (bothNil || sameKind)
                return Value{binary->op == "=="};
        }
        return std::nullopt;
    }

    static bool SameKnown(const Value &a, const Value &b) {
        if (a.index() != b.index())
            return false;
        if (const auto *leftTable = std::get_if<std::shared_ptr<TableData>>(&a))
            return *leftTable == std::get<std::shared_ptr<TableData>>(b);
        return a == b;
    }

    static bool SameValue(const std::optional<Value> &a, const std::optional<Value> &b) {
        if (a.has_value() != b.has_value())
            return false;
        return !a || SameKnown(*a, *b);
    }

    struct AssignmentResult {
        bool ok = false;
        bool wroteTable = false;
    };

    AssignmentResult AssignTo(Scopes &scopes, const std::shared_ptr<Expression> &target, const Value &value, size_t outerDepth) {
        if (const auto *name = NameOf(target)) {
            for (size_t depth = scopes.size(); depth-- > 0;) {
                const auto found = scopes[depth].find(*name);
                if (found != scopes[depth].end()) {
                    found->second.value = value;
                    if (depth < outerDepth)
                        m_changes++;
                    return {true, false};
                }
            }
            return {false, false};
        }
        if (const auto member = NodeCast<MemberExpressionNode>(target)) {
            const auto base = Evaluate(member->table, scopes);
            const auto key = FieldKey(member->key);
            if (!base || !key)
                return {};
            const auto table = Table(*base);
            if (!table)
                return {};
            if (const auto *name = NameOf(member->table)) {
                for (size_t depth = scopes.size(); depth-- > 0;) {
                    if (scopes[depth].contains(*name)) {
                        if (depth < outerDepth)
                            m_changes++;
                        break;
                    }
                }
            }
            if (!SetTableValue(*table, Value{*key}, value))
                return {};
            return {true, true};
        }
        if (const auto index = NodeCast<IndexExpressionNode>(target)) {
            const auto base = Evaluate(index->left, scopes);
            const auto key = Evaluate(index->right, scopes);
            if (!base || !key)
                return {};
            const auto table = Table(*base);
            if (!table)
                return {};
            if (const auto *name = NameOf(index->left)) {
                for (size_t depth = scopes.size(); depth-- > 0;) {
                    if (scopes[depth].contains(*name)) {
                        if (depth < outerDepth)
                            m_changes++;
                        break;
                    }
                }
            }
            if (!SetTableValue(*table, *key, value))
                return {};
            return {true, true};
        }
        return {};
    }

    static void InvalidateUnknownTarget(Scopes &scopes, const std::shared_ptr<Expression> &target) {
        if (const auto *name = NameOf(target)) {
            for (auto scope = scopes.rbegin(); scope != scopes.rend(); ++scope) {
                const auto found = scope->find(*name);
                if (found != scope->end()) {
                    found->second.value.reset();
                    return;
                }
            }
            return;
        }
        const auto base = [&]() -> std::shared_ptr<Expression> {
            if (const auto member = NodeCast<MemberExpressionNode>(target))
                return member->table;
            if (const auto index = NodeCast<IndexExpressionNode>(target))
                return index->left;
            return nullptr;
        }();
        if (const auto *name = NameOf(base)) {
            for (auto scope = scopes.rbegin(); scope != scopes.rend(); ++scope) {
                const auto found = scope->find(*name);
                if (found != scope->end()) {
                    found->second.value.reset();
                    return;
                }
            }
        }
    }

    static void InvalidateTables(Scopes &scopes) {
        for (auto &scope : scopes)
            for (auto &[_, slot] : scope)
                if (slot.value && Table(*slot.value))
                    slot.value.reset();
    }

    enum class Flow { Next, Break, Continue, Fail };

    bool EvaluateCondition(const std::shared_ptr<Expression> &condition, const Scopes &scopes, bool &truthy) const {
        const auto value = Evaluate(condition, scopes);
        if (!value)
            return false;
        truthy = Truthy(*value);
        return true;
    }

    Flow SimulateStatements(const std::vector<std::shared_ptr<Statement>> &body, Scopes &scopes, size_t outerDepth) {
        for (const auto &statement : body) {
            if (--m_budget < 0)
                return Flow::Fail;
            if (!statement)
                continue;
            switch (statement->nodeKind) {
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
                if (!declaration->extraIdentifiers.empty())
                    return Flow::Fail;
                const auto *name = NameOf(declaration->identifier);
                if (!name)
                    return Flow::Fail;
                std::optional<Value> value;
                if (declaration->value) {
                    const auto evaluated = Evaluate(declaration->value, scopes);
                    if (!evaluated)
                        return Flow::Fail;
                    value = *evaluated;
                } else
                    value = Value{std::monostate{}};
                scopes.back()[*name] = Slot{std::move(value), IdentifierOf(declaration->identifier), declaration.get()};
                break;
            }
            case ASTNodeKind::AssignmentStatement: {
                const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
                if (!assignment->extraLeft.empty() || !assignment->extraRight.empty())
                    return Flow::Fail;
                const auto value = Evaluate(assignment->right, scopes);
                if (!value)
                    return Flow::Fail;
                if (!AssignTo(scopes, assignment->left, *value, outerDepth).ok)
                    return Flow::Fail;
                break;
            }
            case ASTNodeKind::CompoundAssignment: {
                const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
                const auto left = Evaluate(compound->left, scopes);
                const auto right = Evaluate(compound->right, scopes);
                if (!left || !right)
                    return Flow::Fail;
                const auto combined = Evaluate(Fission::MakeShared<BinaryExpressionNode>(compound->op, compound->left, compound->right), scopes);
                if (!combined || !AssignTo(scopes, compound->left, *combined, outerDepth).ok)
                    return Flow::Fail;
                break;
            }
            case ASTNodeKind::ExpressionStatement: {
                const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
                if (!Evaluate(expression->expression, scopes))
                    return Flow::Fail;
                break;
            }
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                bool taken = false;
                if (!EvaluateCondition(branch->condition, scopes, taken))
                    return Flow::Fail;
                const auto &arm = taken ? branch->thenBranch : branch->elseBranch;
                if (!arm)
                    break;
                scopes.emplace_back();
                const Flow flow = SimulateStatements(arm->body, scopes, outerDepth);
                scopes.pop_back();
                if (flow != Flow::Next)
                    return flow;
                break;
            }
            case ASTNodeKind::BlockStatement: {
                const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
                scopes.emplace_back();
                const Flow flow = SimulateStatements(block->body, scopes, outerDepth);
                scopes.pop_back();
                if (flow != Flow::Next)
                    return flow;
                break;
            }
            case ASTNodeKind::BreakStatement:
                return Flow::Break;
            case ASTNodeKind::ContinueStatement:
                return Flow::Continue;
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
                const auto start = Evaluate(loop->startVariable, scopes);
                const auto limit = Evaluate(loop->maxIncreased, scopes);
                const auto step = loop->increaseBy ? Evaluate(loop->increaseBy, scopes) : std::optional<Value>{Value{1.0}};
                if (!start || !limit || !step)
                    return Flow::Fail;
                const auto a = Number(*start), b = Number(*limit), c = Number(*step);
                if (!a || !b || !c || !Finite(*a) || !Finite(*b) || !Finite(*c) || *c == 0)
                    return Flow::Fail;
                const auto *name = NameOf(loop->loopVariable);
                if (!name || !loop->lpLoopBody)
                    return Flow::Fail;
                const size_t scopeDepth = scopes.size();
                int iterations = 0;
                for (double at = *a; (*c > 0 ? at <= *b : at >= *b); at += *c) {
                    if (++iterations > 64 || --m_budget < 0)
                        return Flow::Fail;
                    scopes.emplace_back();
                    scopes.back()[*name] = Slot{Value{at}, IdentifierOf(loop->loopVariable), loop->loopVariable.get()};
                    const Flow flow = SimulateStatements(loop->lpLoopBody->body, scopes, scopeDepth);
                    scopes.pop_back();
                    if (flow == Flow::Break)
                        break;
                    if (flow == Flow::Continue)
                        continue;
                    if (flow != Flow::Next)
                        return flow;
                }
                break;
            }
            case ASTNodeKind::RepeatStatement: {
                const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
                if (!loop->body)
                    return Flow::Fail;
                const size_t scopeDepth = scopes.size();
                for (int pass = 0; pass < 64; ++pass) {
                    if (--m_budget < 0)
                        return Flow::Fail;
                    scopes.emplace_back();
                    const Flow flow = SimulateStatements(loop->body->body, scopes, scopeDepth);
                    if (flow == Flow::Break) {
                        scopes.pop_back();
                        break;
                    }
                    if (flow == Flow::Continue) {
                        scopes.pop_back();
                        continue;
                    }
                    if (flow != Flow::Next) {
                        scopes.pop_back();
                        return flow;
                    }
                    bool done = false;
                    if (!EvaluateCondition(loop->condition, scopes, done)) {
                        scopes.pop_back();
                        return Flow::Fail;
                    }
                    scopes.pop_back();
                    if (done)
                        break;
                    if (pass == 63)
                        return Flow::Fail;
                }
                break;
            }
            case ASTNodeKind::WhileStatement: {
                const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
                if (!loop->body)
                    return Flow::Fail;
                const size_t scopeDepth = scopes.size();
                for (int pass = 0; pass < 64; ++pass) {
                    bool enter = false;
                    if (!EvaluateCondition(loop->condition, scopes, enter))
                        return Flow::Fail;
                    if (!enter)
                        break;
                    scopes.emplace_back();
                    const Flow flow = SimulateStatements(loop->body->body, scopes, scopeDepth);
                    scopes.pop_back();
                    if (flow == Flow::Break)
                        break;
                    if (flow == Flow::Continue)
                        continue;
                    if (flow != Flow::Next)
                        return flow;
                    if (pass == 63)
                        return Flow::Fail;
                }
                break;
            }
            default:
                return Flow::Fail;
            }
        }
        return Flow::Next;
    }

    static void CollectReadExpression(const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &reads) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            reads.insert(*name);
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            if (function->lpFunctionBody)
                for (const auto &statement : function->lpFunctionBody->body)
                    CollectReadStatement(statement, reads, nullptr);
            return;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            CollectReadExpression(call->callee, reads);
            for (const auto &argument : call->arguments)
                CollectReadExpression(argument, reads);
            for (const auto &ret : call->rets)
                if (ret && !NameOf(ret))
                    CollectReadExpression(ret, reads);
            return;
        }
        if (const auto method = NodeCast<NameCallExpressionNode>(expression)) {
            CollectReadExpression(method->calledOn, reads);
            for (const auto &argument : method->arguments)
                CollectReadExpression(argument, reads);
            for (const auto &ret : method->rets)
                if (ret && !NameOf(ret))
                    CollectReadExpression(ret, reads);
            return;
        }
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            for (const auto &entry : table->expressions) {
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    const auto key = FieldKey(pair->left);
                    if (!key)
                        CollectReadExpression(pair->left, reads);
                    CollectReadExpression(pair->right, reads);
                    continue;
                }
                CollectReadExpression(entry, reads);
            }
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectReadExpression(child, reads); });
    }

    static void CollectReadTarget(const std::shared_ptr<Expression> &target, std::unordered_set<std::string> &reads) {
        if (!target)
            return;
        if (NameOf(target))
            return;
        if (const auto member = NodeCast<MemberExpressionNode>(target)) {
            CollectReadExpression(member->table, reads);
            CollectReadExpression(member->key, reads);
            return;
        }
        if (const auto index = NodeCast<IndexExpressionNode>(target)) {
            CollectReadExpression(index->left, reads);
            CollectReadExpression(index->right, reads);
            return;
        }
        CollectReadExpression(target, reads);
    }

    static void CollectReadStatement(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &reads, const Statement *skip) {
        if (!statement || statement.get() == skip)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            CollectReadExpression(declaration->value, reads);
            for (const auto &extra : declaration->extraValues)
                CollectReadExpression(extra, reads);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            CollectReadTarget(assignment->left, reads);
            CollectReadExpression(assignment->right, reads);
            for (const auto &extra : assignment->extraLeft)
                CollectReadTarget(extra, reads);
            for (const auto &extra : assignment->extraRight)
                CollectReadExpression(extra, reads);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            CollectReadExpression(compound->left, reads);
            CollectReadExpression(compound->right, reads);
            return;
        }
        case ASTNodeKind::ExpressionStatement:
            CollectReadExpression(std::static_pointer_cast<ExpressionStatementNode>(statement)->expression, reads);
            return;
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            CollectReadExpression(branch->condition, reads);
            if (branch->thenBranch)
                for (const auto &inner : branch->thenBranch->body)
                    CollectReadStatement(inner, reads, skip);
            if (branch->elseBranch)
                for (const auto &inner : branch->elseBranch->body)
                    CollectReadStatement(inner, reads, skip);
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            CollectReadExpression(loop->condition, reads);
            if (loop->body)
                for (const auto &inner : loop->body->body)
                    CollectReadStatement(inner, reads, skip);
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            if (loop->body)
                for (const auto &inner : loop->body->body)
                    CollectReadStatement(inner, reads, skip);
            CollectReadExpression(loop->condition, reads);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            CollectReadExpression(loop->startVariable, reads);
            CollectReadExpression(loop->maxIncreased, reads);
            CollectReadExpression(loop->increaseBy, reads);
            if (loop->lpLoopBody)
                for (const auto &inner : loop->lpLoopBody->body)
                    CollectReadStatement(inner, reads, skip);
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            CollectReadExpression(loop->generator, reads);
            if (loop->body)
                for (const auto &inner : loop->body->body)
                    CollectReadStatement(inner, reads, skip);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->lpFunctionBody)
                for (const auto &inner : function->lpFunctionBody->body)
                    CollectReadStatement(inner, reads, skip);
            return;
        }
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            for (const auto &inner : block->body)
                CollectReadStatement(inner, reads, skip);
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            for (const auto &value : ret->returnValues)
                CollectReadExpression(value, reads);
            return;
        }
        default:
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectReadExpression(expression, reads); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                for (const auto &inner : nested)
                    CollectReadStatement(inner, reads, skip);
            });
            return;
        }
    }

    static void CollectCapturedStatement(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &captured) {
        if (!statement)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            captured.insert(function->capturedNames.begin(), function->capturedNames.end());
            if (function->lpFunctionBody)
                CollectCapturedBlock(function->lpFunctionBody->body, captured);
            return;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectCapturedExpression(expression, captured); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { CollectCapturedBlock(nested, captured); });
    }

    static void CollectCapturedExpression(const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &captured) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            captured.insert(function->capturedNames.begin(), function->capturedNames.end());
            if (function->lpFunctionBody)
                CollectCapturedBlock(function->lpFunctionBody->body, captured);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectCapturedExpression(child, captured); });
    }

    static void CollectCapturedBlock(const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<std::string> &captured) {
        for (const auto &statement : body)
            CollectCapturedStatement(statement, captured);
    }

    static void CollectWritesTarget(const std::shared_ptr<Expression> &target, std::unordered_set<std::string> &writes) {
        if (!target)
            return;
        if (const auto *name = NameOf(target)) {
            writes.insert(*name);
            return;
        }
        if (const auto member = NodeCast<MemberExpressionNode>(target); member && NameOf(member->table))
            writes.insert(*NameOf(member->table));
        if (const auto index = NodeCast<IndexExpressionNode>(target); index && NameOf(index->left))
            writes.insert(*NameOf(index->left));
    }

    static void CollectLocalDeclarations(const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<std::string> &locals) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                if (const auto *name = NameOf(declaration->identifier))
                    locals.insert(*name);
                for (const auto &extra : declaration->extraIdentifiers)
                    if (const auto *name = NameOf(extra))
                        locals.insert(*name);
            }
            if (const auto loop = NodeCast<ForNumericNode>(statement)) {
                if (const auto *name = NameOf(loop->loopVariable))
                    locals.insert(*name);
                if (loop->lpLoopBody)
                    CollectLocalDeclarations(loop->lpLoopBody->body, locals);
            }
            if (const auto loop = NodeCast<ForGeneralNode>(statement)) {
                for (const auto &variable : loop->loopVariables)
                    if (const auto *name = NameOf(variable))
                        locals.insert(*name);
                if (loop->body)
                    CollectLocalDeclarations(loop->body->body, locals);
            }
            if (const auto branch = NodeCast<IfStatementNode>(statement)) {
                if (branch->thenBranch)
                    CollectLocalDeclarations(branch->thenBranch->body, locals);
                if (branch->elseBranch)
                    CollectLocalDeclarations(branch->elseBranch->body, locals);
            }
            if (const auto block = NodeCast<BlockStatementNode>(statement))
                CollectLocalDeclarations(block->body, locals);
            if (const auto whileLoop = NodeCast<WhileStatementNode>(statement); whileLoop && whileLoop->body)
                CollectLocalDeclarations(whileLoop->body->body, locals);
            if (const auto repeat = NodeCast<RepeatStatementNode>(statement); repeat && repeat->body)
                CollectLocalDeclarations(repeat->body->body, locals);
        }
    }

    static void CollectWritesStatement(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &writes, const Statement *skip) {
        if (!statement || statement.get() == skip)
            return;
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(subject)) {
            CollectWritesTarget(assignment->left, writes);
            for (const auto &extra : assignment->extraLeft)
                CollectWritesTarget(extra, writes);
        } else if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(subject)) {
            CollectWritesTarget(compound->left, writes);
        } else {
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                if (const auto call = NodeCast<CallExpressionNode>(expression))
                    for (const auto &ret : call->rets)
                        CollectWritesTarget(ret, writes);
                if (const auto method = NodeCast<NameCallExpressionNode>(expression))
                    for (const auto &ret : method->rets)
                        CollectWritesTarget(ret, writes);
            });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                for (const auto &inner : nested)
                    CollectWritesStatement(inner, writes, skip);
            });
        }
    }

    struct ReadCollector {
        std::vector<std::unordered_map<std::string, const void *>> scopes;
        std::unordered_set<const void *> reads;
        std::unordered_set<std::string> unbound;
        bool collectUnbound = false;

        void Push() { scopes.emplace_back(); }
        void Pop() { scopes.pop_back(); }
        void Bind(const std::shared_ptr<Expression> &name, const void *binding) {
            if (const auto *key = KnownLoopCleaner::NameOf(name); key && binding)
                scopes.back()[*key] = binding;
        }
        void BindName(const std::string &name, const void *binding) {
            if (!name.empty() && binding)
                scopes.back()[name] = binding;
        }
        void ReadName(const std::shared_ptr<Expression> &expression) {
            const auto *name = KnownLoopCleaner::NameOf(expression);
            if (!name)
                return;
            for (auto scope = scopes.rbegin(); scope != scopes.rend(); ++scope) {
                const auto found = scope->find(*name);
                if (found != scope->end()) {
                    reads.insert(found->second);
                    return;
                }
            }
            if (collectUnbound)
                unbound.insert(*name);
        }
        void CollectExpression(const std::shared_ptr<Expression> &expression) {
            if (!expression)
                return;
            if (KnownLoopCleaner::NameOf(expression)) {
                ReadName(expression);
                return;
            }
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                CollectFunction(*std::static_pointer_cast<FunctionDeclarationNode>(expression));
                return;
            }
            if (const auto call = NodeCast<CallExpressionNode>(expression)) {
                CollectExpression(call->callee);
                for (const auto &argument : call->arguments)
                    CollectExpression(argument);
                for (const auto &ret : call->rets)
                    if (!KnownLoopCleaner::NameOf(ret))
                        CollectExpression(ret);
                return;
            }
            if (const auto method = NodeCast<NameCallExpressionNode>(expression)) {
                CollectExpression(method->calledOn);
                for (const auto &argument : method->arguments)
                    CollectExpression(argument);
                for (const auto &ret : method->rets)
                    if (!KnownLoopCleaner::NameOf(ret))
                        CollectExpression(ret);
                return;
            }
            if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
                CollectExpression(member->table);
                if (!AsLiteral<StringLiteralNode>(member->key) && !FieldKey(member->key))
                    CollectExpression(member->key);
                return;
            }
            if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
                for (const auto &entry : table->expressions) {
                    if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                        if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                            CollectExpression(pair->left);
                        else if (const auto key = NodeCast<MemberExpressionNode>(pair->left); key && !key->table)
                            CollectExpression(key->key);
                        CollectExpression(pair->right);
                        continue;
                    }
                    CollectExpression(entry);
                }
                return;
            }
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectExpression(child); });
        }
        void CollectFunction(const FunctionDeclarationNode &function) {
            Push();
            for (const auto &[_, argument] : function.argumentsNames)
                if (argument)
                    Bind(argument->argumentName, argument.get());
            if (function.lpFunctionBody)
                CollectBlock(function.lpFunctionBody->body, nullptr);
            Pop();
        }
        void CollectTarget(const std::shared_ptr<Expression> &target) {
            if (!target)
                return;
            if (KnownLoopCleaner::NameOf(target))
                return;
            if (const auto member = NodeCast<MemberExpressionNode>(target)) {
                CollectExpression(member->table);
                if (!AsLiteral<StringLiteralNode>(member->key) && !FieldKey(member->key))
                    CollectExpression(member->key);
                return;
            }
            if (const auto index = NodeCast<IndexExpressionNode>(target)) {
                CollectExpression(index->left);
                CollectExpression(index->right);
                return;
            }
            CollectExpression(target);
        }
        void CollectBlock(const std::vector<std::shared_ptr<Statement>> &body, const Statement *skip) {
            for (const auto &statement : body)
                CollectStatement(statement, skip);
        }
        void CollectStatement(const std::shared_ptr<Statement> &statement, const Statement *skip) {
            if (!statement || statement.get() == skip)
                return;
            switch (statement->nodeKind) {
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
                CollectExpression(declaration->value);
                for (const auto &extra : declaration->extraValues)
                    CollectExpression(extra);
                Bind(declaration->identifier, declaration.get());
                for (const auto &extra : declaration->extraIdentifiers)
                    Bind(extra, extra.get());
                return;
            }
            case ASTNodeKind::AssignmentStatement: {
                const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
                CollectTarget(assignment->left);
                CollectExpression(assignment->right);
                for (const auto &extra : assignment->extraLeft)
                    CollectTarget(extra);
                for (const auto &extra : assignment->extraRight)
                    CollectExpression(extra);
                return;
            }
            case ASTNodeKind::CompoundAssignment: {
                const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
                CollectExpression(compound->left);
                CollectExpression(compound->right);
                return;
            }
            case ASTNodeKind::ExpressionStatement: {
                const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
                CollectExpression(expression->expression);
                if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                    for (const auto &ret : call->rets)
                        Bind(ret, ret.get());
                else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression); method && method->bIsLocalDeclaration)
                    for (const auto &ret : method->rets)
                        Bind(ret, ret.get());
                return;
            }
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                CollectExpression(branch->condition);
                if (branch->thenBranch) {
                    Push();
                    CollectBlock(branch->thenBranch->body, skip);
                    Pop();
                }
                if (branch->elseBranch) {
                    Push();
                    CollectBlock(branch->elseBranch->body, skip);
                    Pop();
                }
                return;
            }
            case ASTNodeKind::WhileStatement: {
                const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
                CollectExpression(loop->condition);
                if (loop->body) {
                    Push();
                    CollectBlock(loop->body->body, skip);
                    Pop();
                }
                return;
            }
            case ASTNodeKind::RepeatStatement: {
                const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
                if (loop->body) {
                    Push();
                    CollectBlock(loop->body->body, skip);
                    CollectExpression(loop->condition);
                    Pop();
                } else
                    CollectExpression(loop->condition);
                return;
            }
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
                CollectExpression(loop->startVariable);
                CollectExpression(loop->maxIncreased);
                CollectExpression(loop->increaseBy);
                if (loop->lpLoopBody) {
                    Push();
                    Bind(loop->loopVariable, loop->loopVariable.get());
                    CollectBlock(loop->lpLoopBody->body, skip);
                    Pop();
                }
                return;
            }
            case ASTNodeKind::ForGeneral: {
                const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
                CollectExpression(loop->generator);
                if (loop->body) {
                    Push();
                    for (const auto &variable : loop->loopVariables)
                        Bind(variable, variable.get());
                    CollectBlock(loop->body->body, skip);
                    Pop();
                }
                return;
            }
            case ASTNodeKind::FunctionDeclarationNode: {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->bIsLocalDeclaration)
                    BindName(function->functionName, function.get());
                CollectFunction(*function);
                return;
            }
            case ASTNodeKind::BlockStatement: {
                const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
                Push();
                CollectBlock(block->body, skip);
                Pop();
                return;
            }
            case ASTNodeKind::ReturnExpression: {
                const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
                for (const auto &value : ret->returnValues)
                    CollectExpression(value);
                return;
            }
            default:
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectExpression(expression); });
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                    Push();
                    CollectBlock(nested, skip);
                    Pop();
                });
                return;
            }
        }
    };

    std::unordered_set<const void *> CollectReadBindings(const Statement *skip) const {
        ReadCollector collector;
        collector.Push();
        if (m_functionRoot)
            for (const auto &root : *m_functionRoot)
                collector.CollectStatement(root, skip);
        return collector.reads;
    }

    // Forward binding pass: every identifier reference resolves to the declaration binding it names.
    void NoteBinding(const void *binding) { m_bindingOwner.try_emplace(binding, m_bindFunctions.back()); }

    void BindName(const std::string &name, const void *binding, const std::shared_ptr<Expression> &declarationExpr = nullptr) {
        if (!name.empty() && binding) {
            NoteBinding(binding);
            const auto id = m_nameIds.try_emplace(name, static_cast<uint32_t>(m_nameIds.size())).first->second;
            if (const auto [known, fresh] = m_bindingNameIds.try_emplace(binding, id); !fresh && known->second != id)
                known->second = kNoName;
            m_bindScopes.back()[name] = binding;
            if (declarationExpr)
                m_exprBind[declarationExpr.get()] = binding;
        }
    }

    const void *ResolveBinding(const std::string &name) const {
        for (auto scope = m_bindScopes.rbegin(); scope != m_bindScopes.rend(); ++scope) {
            const auto found = scope->find(name);
            if (found != scope->end())
                return found->second;
        }
        return nullptr;
    }

    void BindTarget(const std::shared_ptr<Expression> &target) {
        if (!target)
            return;
        if (const auto *name = NameOf(target)) {
            if (const auto binding = ResolveBinding(*name))
                m_exprBind[target.get()] = binding;
            return;
        }
        BindExpr(target);
    }

    void BindExpr(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            if (const auto binding = ResolveBinding(*name))
                m_exprBind[expression.get()] = binding;
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            BindFunction(*std::static_pointer_cast<FunctionDeclarationNode>(expression));
            return;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            BindExpr(call->callee);
            for (const auto &argument : call->arguments)
                BindExpr(argument);
            for (const auto &ret : call->rets) {
                if (call->bIsLocalDeclaration) {
                    if (const auto *name = NameOf(ret)) {
                        const void *binding = ret.get();
                        NoteBinding(binding);
                        m_bindScopes.back()[*name] = binding;
                        m_exprBind[ret.get()] = binding;
                    }
                } else
                    BindTarget(ret);
            }
            return;
        }
        if (const auto method = NodeCast<NameCallExpressionNode>(expression)) {
            BindExpr(method->calledOn);
            for (const auto &argument : method->arguments)
                BindExpr(argument);
            for (const auto &ret : method->rets) {
                if (method->bIsLocalDeclaration) {
                    if (const auto *name = NameOf(ret)) {
                        const void *binding = ret.get();
                        NoteBinding(binding);
                        m_bindScopes.back()[*name] = binding;
                        m_exprBind[ret.get()] = binding;
                    }
                } else
                    BindTarget(ret);
            }
            return;
        }
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            for (const auto &entry : table->expressions) {
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                        BindExpr(pair->left);
                    else if (const auto member = NodeCast<MemberExpressionNode>(pair->left); member && !member->table)
                        BindExpr(member->key);
                    BindExpr(pair->right);
                    continue;
                }
                BindExpr(entry);
            }
            return;
        }
        if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
            BindExpr(member->table);
            if (!AsLiteral<StringLiteralNode>(member->key) && !FieldKey(member->key))
                BindExpr(member->key);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { BindExpr(child); });
    }

    void BindFunction(const FunctionDeclarationNode &function) {
        const uint32_t entered = m_bindClock++;
        m_bindFunctions.push_back(entered);
        m_bindScopes.emplace_back();
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                BindName(NameOf(argument->argumentName) ? *NameOf(argument->argumentName) : std::string{}, argument.get(), argument->argumentName);
        if (function.lpFunctionBody)
            BindBlock(function.lpFunctionBody->body);
        m_bindScopes.pop_back();
        m_bindFunctions.pop_back();
        m_functionSpan.insert_or_assign(&function, std::pair{entered, m_bindClock});
    }

    void BindBlock(const std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &statement : body)
            BindStatement(statement);
    }

    void BindStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            BindExpr(declaration->value);
            for (const auto &extra : declaration->extraValues)
                BindExpr(extra);
            if (const auto *name = NameOf(declaration->identifier))
                BindName(*name, declaration.get(), declaration->identifier);
            for (const auto &extra : declaration->extraIdentifiers)
                if (const auto *name = NameOf(extra))
                    BindName(*name, extra.get(), extra);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            BindTarget(assignment->left);
            BindExpr(assignment->right);
            for (const auto &extra : assignment->extraLeft)
                BindTarget(extra);
            for (const auto &extra : assignment->extraRight)
                BindExpr(extra);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            BindTarget(compound->left);
            BindExpr(compound->right);
            return;
        }
        case ASTNodeKind::ExpressionStatement:
            BindExpr(std::static_pointer_cast<ExpressionStatementNode>(statement)->expression);
            return;
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            BindExpr(branch->condition);
            if (branch->thenBranch) {
                m_bindScopes.emplace_back();
                BindBlock(branch->thenBranch->body);
                m_bindScopes.pop_back();
            }
            if (branch->elseBranch) {
                m_bindScopes.emplace_back();
                BindBlock(branch->elseBranch->body);
                m_bindScopes.pop_back();
            }
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            BindExpr(loop->condition);
            if (loop->body) {
                m_bindScopes.emplace_back();
                BindBlock(loop->body->body);
                m_bindScopes.pop_back();
            }
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            if (loop->body) {
                m_bindScopes.emplace_back();
                BindBlock(loop->body->body);
                BindExpr(loop->condition);
                m_bindScopes.pop_back();
            } else
                BindExpr(loop->condition);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            BindExpr(loop->startVariable);
            BindExpr(loop->maxIncreased);
            BindExpr(loop->increaseBy);
            m_bindScopes.emplace_back();
            if (const auto *name = NameOf(loop->loopVariable))
                BindName(*name, loop->loopVariable.get(), loop->loopVariable);
            if (loop->lpLoopBody)
                BindBlock(loop->lpLoopBody->body);
            m_bindScopes.pop_back();
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            BindExpr(loop->generator);
            m_bindScopes.emplace_back();
            for (const auto &variable : loop->loopVariables)
                if (const auto *name = NameOf(variable))
                    BindName(*name, variable.get(), variable);
            if (loop->body)
                BindBlock(loop->body->body);
            m_bindScopes.pop_back();
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->bIsLocalDeclaration) {
                const std::string &name = function->functionName;
                if (!name.empty()) {
                    NoteBinding(function.get());
                    m_bindScopes.back()[name] = function.get();
                }
            }
            BindFunction(*function);
            return;
        }
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            m_bindScopes.emplace_back();
            BindBlock(block->body);
            m_bindScopes.pop_back();
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            for (const auto &value : ret->returnValues)
                BindExpr(value);
            return;
        }
        default:
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { BindExpr(expression); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                m_bindScopes.emplace_back();
                BindBlock(nested);
                m_bindScopes.pop_back();
            });
            return;
        }
    }

    void CollectBindings(const std::vector<std::shared_ptr<Statement>> &body) {
        m_exprBind.clear();
        m_bindScopes.clear();
        m_bindScopes.emplace_back();
        m_bindClock = 1;
        m_bindFunctions.assign(1, 0);
        m_bindingOwner.clear();
        m_functionSpan.clear();
        BindBlock(body);
        m_bindScopes.clear();
        m_bindFunctions.clear();
    }

    using LiveSet = boost::unordered_flat_set<const void *>;
    std::unordered_map<const Statement *, LiveSet> m_liveAfterByLoop;
    // loops recorded inside another loop, whose live-after a change behind them reaches through the back edge
    boost::unordered_flat_set<const Statement *> m_liveNested;
    bool m_liveChanged = false;
    LiveSet m_liveFallback;
    const std::vector<std::shared_ptr<Statement>> *m_liveCacheRoot = nullptr;
    bool m_liveCacheReady = false;
    bool m_collectLiveAfter = false;
    int m_liveDepth = 0;
    int m_liveFallbackDepth = 100000;

    void ResetLiveCache() {
        m_liveCacheReady = false;
        m_liveCacheRoot = nullptr;
        m_liveAfterByLoop.clear();
        m_liveNested.clear();
        m_liveChanged = false;
        m_liveSummaries.clear();
        m_containsLoop.clear();
        m_liveCaptures.clear();
    }

    // a change sits at or before the walk, which never rewrites code ahead of it: what is live after a later loop no other
    // loop encloses still holds, and only the rest is worked out again when asked for
    void InvalidateLiveCache() {
        m_liveChanged = true;
        m_liveSummaries.clear();
        m_containsLoop.clear();
        m_liveCaptures.clear();
    }

    // every statement's transfer is F(X) = gen | (X - kill), or gen alone when `all`, so a loop body reaches its fixpoint from
    // one application: F(L | F(L)) == F(L)
    struct LiveSummary {
        LiveSet gen, kill;
        bool all = false;
    };
    std::unordered_map<const void *, LiveSummary> m_liveSummaries;
    std::unordered_map<const Statement *, bool> m_containsLoop;
    mutable boost::unordered_node_map<const FunctionDeclarationNode *, LiveSet> m_liveCaptures;
    bool m_liveFreeCaptures = false;

    // only a loop records its live-after; a statement holding none is applied from its summary
    bool ContainsLoop(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        if (IsLoopStatement(statement))
            return true;
        if (const auto found = m_containsLoop.find(statement.get()); found != m_containsLoop.end())
            return found->second;
        bool found = false;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                found = found || ContainsLoop(inner);
        });
        m_containsLoop.emplace(statement.get(), found);
        return found;
    }

    static LiveSet ApplySummary(const LiveSummary &summary, LiveSet in) {
        if (summary.all)
            return summary.gen;
        for (const auto *killed : summary.kill)
            in.erase(killed);
        Merge(in, summary.gen);
        return in;
    }
    static void SummaryKill(LiveSummary &summary, const void *binding) {
        summary.gen.erase(binding);
        if (!summary.all)
            summary.kill.insert(binding);
    }
    // rest := first(rest(X))
    static void ComposeBefore(const LiveSummary &first, LiveSummary &rest) {
        if (first.all) {
            rest = first;
            return;
        }
        for (const auto *killed : first.kill)
            rest.gen.erase(killed);
        Merge(rest.gen, first.gen);
        if (!rest.all)
            Merge(rest.kill, first.kill);
    }
    static LiveSummary Compose(const LiveSummary &first, LiveSummary rest) {
        ComposeBefore(first, rest);
        return rest;
    }
    // a(X) | b(X)
    static LiveSummary Join(const LiveSummary &a, const LiveSummary &b) {
        LiveSummary out{a.gen, {}, a.all && b.all};
        Merge(out.gen, b.gen);
        if (!out.all) {
            if (a.all)
                out.kill = b.kill;
            else if (b.all)
                out.kill = a.kill;
            else
                for (const auto *killed : a.kill)
                    if (b.kill.contains(killed))
                        out.kill.insert(killed);
        }
        return out;
    }
    static LiveSummary Passing(LiveSet gen) { return {std::move(gen), {}, false}; }
    static LiveSummary Constant(LiveSet gen) { return {std::move(gen), {}, true}; }

    const LiveSummary &BodySummary(const std::vector<std::shared_ptr<Statement>> &body) {
        if (const auto found = m_liveSummaries.find(&body); found != m_liveSummaries.end())
            return found->second;
        LiveSummary summary;
        for (auto it = body.rbegin(); it != body.rend(); ++it)
            StatementSummary(*it, summary);
        return m_liveSummaries.emplace(&body, std::move(summary)).first->second;
    }

    // a condition is read again before every iteration, a for loop's bounds only once
    LiveSummary LoopSummary(const LiveSet &reads, const std::vector<std::shared_ptr<Statement>> *body, bool readEachIteration, bool repeat) {
        if (m_liveDepth >= m_liveFallbackDepth) {
            const LiveSummary loopLive = Passing(Union({reads, m_liveFallback}));
            if (!body)
                return loopLive;
            ++m_liveDepth;
            const LiveSummary inner = Compose(BodySummary(*body), loopLive);
            --m_liveDepth;
            return Join(loopLive, inner);
        }
        const LiveSummary own = Passing(reads);
        if (!body)
            return repeat ? Constant({}) : own;
        ++m_liveDepth;
        const LiveSummary bodyIn = Compose(BodySummary(*body), readEachIteration ? own : LiveSummary{});
        --m_liveDepth;
        return repeat ? bodyIn : Join(own, bodyIn);
    }

    // after := statement(after(X)), mirroring AnalyzeStatement
    void StatementSummary(const std::shared_ptr<Statement> &statement, LiveSummary &after) {
        if (!statement)
            return;
        const auto kill = [&](const void *binding) {
            if (binding)
                SummaryKill(after, binding);
        };
        const auto target = [&](const std::shared_ptr<Expression> &expression) {
            if (const auto binding = Bound(m_exprBind, expression))
                SummaryKill(after, binding);
            else
                AddTargetUses(expression, after.gen);
        };
        const auto read = [&](const std::shared_ptr<Expression> &expression) { AddExprUses(expression, after.gen); };
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            kill(Bound(m_exprBind, declaration->identifier));
            read(declaration->value);
            for (const auto &extra : declaration->extraValues)
                read(extra);
            for (const auto &extra : declaration->extraIdentifiers)
                kill(Bound(m_exprBind, extra));
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            target(assignment->left);
            read(assignment->right);
            for (const auto &extra : assignment->extraLeft)
                target(extra);
            for (const auto &extra : assignment->extraRight)
                read(extra);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            target(compound->left);
            read(compound->left);
            read(compound->right);
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression)) {
                for (const auto &ret : call->rets)
                    target(ret);
                read(call->callee);
                for (const auto &argument : call->arguments)
                    read(argument);
                return;
            }
            if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression)) {
                for (const auto &ret : method->rets)
                    target(ret);
                read(method->calledOn);
                for (const auto &argument : method->arguments)
                    read(argument);
                return;
            }
            read(expression->expression);
            return;
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            const LiveSummary thenSummary = branch->thenBranch ? BodySummary(branch->thenBranch->body) : LiveSummary{};
            const LiveSummary elseSummary = branch->elseBranch ? BodySummary(branch->elseBranch->body) : LiveSummary{};
            ComposeBefore(Join(Constant(ReadsExpression(branch->condition)), Join(thenSummary, elseSummary)), after);
            return;
        }
        case ASTNodeKind::BlockStatement:
            ComposeBefore(BodySummary(std::static_pointer_cast<BlockStatementNode>(statement)->body), after);
            return;
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            ComposeBefore(LoopSummary(ReadsExpression(loop->condition), loop->body ? &loop->body->body : nullptr, true, false), after);
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            ComposeBefore(LoopSummary(ReadsExpression(loop->condition), loop->body ? &loop->body->body : nullptr, true, true), after);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            LiveSet bounds = ReadsExpression(loop->startVariable);
            Merge(bounds, ReadsExpression(loop->maxIncreased));
            Merge(bounds, ReadsExpression(loop->increaseBy));
            ComposeBefore(LoopSummary(bounds, loop->lpLoopBody ? &loop->lpLoopBody->body : nullptr, false, false), after);
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            ComposeBefore(LoopSummary(ReadsExpression(loop->generator), loop->body ? &loop->body->body : nullptr, false, false), after);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode:
            AddFunctionCaptures(*std::static_pointer_cast<FunctionDeclarationNode>(statement), after.gen);
            return;
        case ASTNodeKind::ReturnExpression: {
            LiveSet out;
            for (const auto &value : std::static_pointer_cast<ReturnStatementNode>(statement)->returnValues)
                Merge(out, ReadsExpression(value));
            after = Constant(std::move(out));
            return;
        }
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
        case ASTNodeKind::Comment:
            return;
        default: {
            LiveSet reads;
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { Merge(reads, ReadsExpression(expression)); });
            LiveSummary own = Passing(std::move(reads));
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { own = Join(own, Compose(BodySummary(nested), own)); });
            ComposeBefore(own, after);
            return;
        }
        }
    }

    // a loop body's live-in at its fixpoint, walked once from there so the loops inside record their final live-after
    LiveSet LoopBodyIn(const std::vector<std::shared_ptr<Statement>> &body, const LiveSet &entry) {
        const LiveSet bodyIn = ApplySummary(BodySummary(body), entry);
        return AnalyzeStatements(body, Union({entry, bodyIn}));
    }

    static void Merge(LiveSet &into, const LiveSet &other) { into.insert(other.begin(), other.end()); }
    static LiveSet Union(std::initializer_list<LiveSet> sets) {
        LiveSet out;
        for (const auto &set : sets)
            Merge(out, set);
        return out;
    }

    static const void *Bound(const std::unordered_map<const Expression *, const void *> &map, const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return nullptr;
        const auto found = map.find(expression.get());
        return found == map.end() ? nullptr : found->second;
    }

    void AddExprUses(const std::shared_ptr<Expression> &expression, LiveSet &out) const {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (const auto binding = Bound(m_exprBind, expression); binding && Tracked(binding))
                out.insert(binding);
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            AddFunctionCaptures(*function, out);
            return;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            AddExprUses(call->callee, out);
            for (const auto &argument : call->arguments)
                AddExprUses(argument, out);
            return;
        }
        if (const auto method = NodeCast<NameCallExpressionNode>(expression)) {
            AddExprUses(method->calledOn, out);
            for (const auto &argument : method->arguments)
                AddExprUses(argument, out);
            return;
        }
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            for (const auto &entry : table->expressions) {
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                        AddExprUses(pair->left, out);
                    else if (const auto member = NodeCast<MemberExpressionNode>(pair->left); member && !member->table)
                        AddExprUses(member->key, out);
                    AddExprUses(pair->right, out);
                    continue;
                }
                AddExprUses(entry, out);
            }
            return;
        }
        if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
            AddExprUses(member->table, out);
            if (!AsLiteral<StringLiteralNode>(member->key) && !FieldKey(member->key))
                AddExprUses(member->key, out);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { AddExprUses(child, out); });
    }

    void AddAllMappedExpr(const std::shared_ptr<Expression> &expression, LiveSet &out) const {
        if (!expression)
            return;
        if (const auto binding = Bound(m_exprBind, expression); binding && Tracked(binding))
            out.insert(binding);
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                AddAllMappedStatements(function->lpFunctionBody->body, out);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { AddAllMappedExpr(child, out); });
    }

    void AddAllMappedStatements(const std::vector<std::shared_ptr<Statement>> &body, LiveSet &out) const {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { AddAllMappedExpr(expression, out); });
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                if (const auto binding = Bound(m_exprBind, declaration->identifier); binding && Tracked(binding))
                    out.insert(binding);
                AddAllMappedExpr(declaration->value, out);
            }
            if (const auto expression = AsExpression(statement))
                AddAllMappedExpr(expression, out);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { AddAllMappedStatements(nested, out); });
        }
    }

    void AddFunctionCaptures(const FunctionDeclarationNode &function, LiveSet &out) const {
        if (!function.lpFunctionBody)
            return;
        const auto span = m_liveFreeCaptures ? m_functionSpan.find(&function) : m_functionSpan.end();
        if (span == m_functionSpan.end()) {
            AddAllMappedStatements(function.lpFunctionBody->body, out);
            return;
        }
        // only the closure's free bindings: one declared inside it is never a binding the enclosing loops ask about
        auto [captures, fresh] = m_liveCaptures.try_emplace(&function);
        if (fresh) {
            LiveSet mentioned;
            AddAllMappedStatements(function.lpFunctionBody->body, mentioned);
            const auto [first, last] = span->second;
            for (const auto *binding : mentioned)
                if (const auto owner = m_bindingOwner.find(binding); owner == m_bindingOwner.end() || owner->second < first || owner->second >= last)
                    captures->second.insert(binding);
        }
        Merge(out, captures->second);
    }

    void AddTargetUses(const std::shared_ptr<Expression> &target, LiveSet &out) const {
        if (!target || Bound(m_exprBind, target))
            return;
        if (const auto member = NodeCast<MemberExpressionNode>(target)) {
            AddExprUses(member->table, out);
            if (!AsLiteral<StringLiteralNode>(member->key) && !FieldKey(member->key))
                AddExprUses(member->key, out);
            return;
        }
        if (const auto index = NodeCast<IndexExpressionNode>(target)) {
            AddExprUses(index->left, out);
            AddExprUses(index->right, out);
            return;
        }
        AddExprUses(target, out);
    }

    LiveSet ReadsExpression(const std::shared_ptr<Expression> &expression) const {
        LiveSet out;
        AddExprUses(expression, out);
        return out;
    }

    LiveSet AnalyzeStatement(const std::shared_ptr<Statement> &statement, LiveSet liveAfter) {
        if (!statement)
            return liveAfter;
        if (m_collectLiveAfter && IsLoopStatement(statement)) {
            m_liveAfterByLoop[statement.get()] = liveAfter;
            if (m_liveDepth > 0)
                m_liveNested.insert(statement.get());
        }
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            if (const auto binding = Bound(m_exprBind, declaration->identifier))
                liveAfter.erase(binding);
            const auto uses = ReadsExpression(declaration->value);
            Merge(liveAfter, uses);
            for (const auto &extra : declaration->extraValues)
                Merge(liveAfter, ReadsExpression(extra));
            for (const auto &extra : declaration->extraIdentifiers)
                if (const auto binding = Bound(m_exprBind, extra))
                    liveAfter.erase(binding);
            return liveAfter;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            if (const auto binding = Bound(m_exprBind, assignment->left))
                liveAfter.erase(binding);
            else
                AddTargetUses(assignment->left, liveAfter);
            Merge(liveAfter, ReadsExpression(assignment->right));
            for (const auto &extra : assignment->extraLeft) {
                if (const auto binding = Bound(m_exprBind, extra))
                    liveAfter.erase(binding);
                else
                    AddTargetUses(extra, liveAfter);
            }
            for (const auto &extra : assignment->extraRight)
                Merge(liveAfter, ReadsExpression(extra));
            return liveAfter;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            if (const auto binding = Bound(m_exprBind, compound->left))
                liveAfter.erase(binding);
            else
                AddTargetUses(compound->left, liveAfter);
            Merge(liveAfter, ReadsExpression(compound->left));
            Merge(liveAfter, ReadsExpression(compound->right));
            return liveAfter;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression)) {
                for (const auto &ret : call->rets) {
                    if (const auto binding = Bound(m_exprBind, ret))
                        liveAfter.erase(binding);
                    else
                        AddTargetUses(ret, liveAfter);
                }
                Merge(liveAfter, ReadsExpression(call->callee));
                for (const auto &argument : call->arguments)
                    Merge(liveAfter, ReadsExpression(argument));
                return liveAfter;
            }
            if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression)) {
                for (const auto &ret : method->rets) {
                    if (const auto binding = Bound(m_exprBind, ret))
                        liveAfter.erase(binding);
                    else
                        AddTargetUses(ret, liveAfter);
                }
                Merge(liveAfter, ReadsExpression(method->calledOn));
                for (const auto &argument : method->arguments)
                    Merge(liveAfter, ReadsExpression(argument));
                return liveAfter;
            }
            Merge(liveAfter, ReadsExpression(expression->expression));
            return liveAfter;
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            LiveSet result = ReadsExpression(branch->condition);
            if (branch->thenBranch)
                Merge(result, AnalyzeStatements(branch->thenBranch->body, liveAfter));
            else
                Merge(result, liveAfter);
            if (branch->elseBranch)
                Merge(result, AnalyzeStatements(branch->elseBranch->body, liveAfter));
            else
                Merge(result, liveAfter);
            return result;
        }
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            return AnalyzeStatements(block->body, liveAfter);
        }
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            const LiveSet condition = ReadsExpression(loop->condition);
            if (m_liveDepth >= m_liveFallbackDepth) {
                LiveSet loopLive = Union({liveAfter, condition, m_liveFallback});
                if (loop->body) {
                    ++m_liveDepth;
                    Merge(loopLive, AnalyzeStatements(loop->body->body, loopLive));
                    --m_liveDepth;
                }
                return loopLive;
            }
            LiveSet bodyIn;
            if (loop->body) {
                ++m_liveDepth;
                bodyIn = LoopBodyIn(loop->body->body, Union({liveAfter, condition}));
                --m_liveDepth;
            }
            return Union({liveAfter, condition, bodyIn});
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            const LiveSet condition = ReadsExpression(loop->condition);
            if (m_liveDepth >= m_liveFallbackDepth) {
                LiveSet loopLive = Union({liveAfter, condition, m_liveFallback});
                if (loop->body) {
                    ++m_liveDepth;
                    Merge(loopLive, AnalyzeStatements(loop->body->body, loopLive));
                    --m_liveDepth;
                }
                return loopLive;
            }
            LiveSet bodyIn;
            if (loop->body) {
                ++m_liveDepth;
                bodyIn = LoopBodyIn(loop->body->body, Union({liveAfter, condition}));
                --m_liveDepth;
            }
            return bodyIn;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            LiveSet bounds = ReadsExpression(loop->startVariable);
            Merge(bounds, ReadsExpression(loop->maxIncreased));
            Merge(bounds, ReadsExpression(loop->increaseBy));
            if (m_liveDepth >= m_liveFallbackDepth) {
                LiveSet loopLive = Union({bounds, liveAfter, m_liveFallback});
                if (loop->lpLoopBody) {
                    ++m_liveDepth;
                    Merge(loopLive, AnalyzeStatements(loop->lpLoopBody->body, loopLive));
                    --m_liveDepth;
                }
                return loopLive;
            }
            LiveSet bodyIn;
            if (loop->lpLoopBody) {
                ++m_liveDepth;
                bodyIn = LoopBodyIn(loop->lpLoopBody->body, liveAfter);
                --m_liveDepth;
            }
            return Union({bounds, liveAfter, bodyIn});
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            const LiveSet generator = ReadsExpression(loop->generator);
            if (m_liveDepth >= m_liveFallbackDepth) {
                LiveSet loopLive = Union({generator, liveAfter, m_liveFallback});
                if (loop->body) {
                    ++m_liveDepth;
                    Merge(loopLive, AnalyzeStatements(loop->body->body, loopLive));
                    --m_liveDepth;
                }
                return loopLive;
            }
            LiveSet bodyIn;
            if (loop->body) {
                ++m_liveDepth;
                bodyIn = LoopBodyIn(loop->body->body, liveAfter);
                --m_liveDepth;
            }
            return Union({generator, liveAfter, bodyIn});
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            AddFunctionCaptures(*function, liveAfter);
            return liveAfter;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            LiveSet out;
            for (const auto &value : ret->returnValues)
                Merge(out, ReadsExpression(value));
            return out;
        }
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
        case ASTNodeKind::Comment:
            return liveAfter;
        default:
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { Merge(liveAfter, ReadsExpression(expression)); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                Merge(liveAfter, AnalyzeStatements(nested, liveAfter));
            });
            return liveAfter;
        }
    }

    LiveSet AnalyzeStatements(const std::vector<std::shared_ptr<Statement>> &body, LiveSet liveAfter) {
        for (auto it = body.rbegin(); it != body.rend(); ++it)
            if (ContainsLoop(*it))
                liveAfter = AnalyzeStatement(*it, std::move(liveAfter));
            else {
                LiveSummary own;
                StatementSummary(*it, own);
                liveAfter = ApplySummary(own, std::move(liveAfter));
            }
        return liveAfter;
    }

    static int MaxLoopNesting(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return 0;
        const int own = IsLoopStatement(statement) ? 1 : 0;
        int deepest = 0;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                deepest = std::max(deepest, MaxLoopNesting(inner));
        });
        return own + deepest;
    }

    void EnsureLiveAfterCache() {
        if (m_liveCacheReady && m_liveCacheRoot == m_functionRoot)
            return;
        // liveness is per binding, so the analysis only follows those a loop's writes may name
        m_writtenStamp.resize(m_nameIds.size(), 0);
        ++m_liveEpoch;
        if (m_functionRoot) {
            std::unordered_set<std::string> written;
            for (const auto &root : *m_functionRoot)
                CollectWritesStatement(root, written, nullptr);
            for (const auto &name : written)
                if (const auto id = m_nameIds.find(name); id != m_nameIds.end())
                    m_writtenStamp[id->second] = m_liveEpoch;
        }
        m_liveFiltering = true;
        ComputeLiveAfter();
        m_liveFiltering = false;
    }

    void ComputeLiveAfter() {
        ResetLiveCache();
        m_liveCacheRoot = m_functionRoot;
        m_liveCacheReady = true;
        m_liveDepth = 0;
        int maxNesting = 0;
        if (m_functionRoot)
            for (const auto &root : *m_functionRoot)
                maxNesting = std::max(maxNesting, MaxLoopNesting(root));
        m_liveFallbackDepth = maxNesting > 32 ? 2 : 100000;
        m_liveFallback.clear();
        if (maxNesting > 32) {
            for (const auto *binding : CollectReadBindings(nullptr))
                if (Tracked(binding))
                    m_liveFallback.insert(binding);
        }
        if (m_functionRoot) {
            m_collectLiveAfter = true;
            m_liveFreeCaptures = true;
            AnalyzeStatements(*m_functionRoot, LiveSet{});
            m_liveFreeCaptures = false;
            m_collectLiveAfter = false;
        }
    }

    const LiveSet &LiveAfterFor(const Statement *target) {
        EnsureLiveAfterCache();
        auto found = m_liveAfterByLoop.find(target);
        if (m_liveChanged && (found == m_liveAfterByLoop.end() || m_liveNested.contains(target) || m_liveFallbackDepth != 100000)) {
            ResetLiveCache();
            EnsureLiveAfterCache();
            found = m_liveAfterByLoop.find(target);
        }
        if (found != m_liveAfterByLoop.end())
            return found->second;
        static const LiveSet empty;
        return empty;
    }

    static bool UnrollUnsupportedExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return true;
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || UnrollUnsupportedExpression(child); });
        return found;
    }

    static bool UnrollUnsupportedStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
        case ASTNodeKind::ReturnExpression:
        case ASTNodeKind::FunctionDeclarationNode:
            return true;
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            bool found = UnrollUnsupportedExpression(branch->condition);
            if (branch->thenBranch)
                for (const auto &inner : branch->thenBranch->body)
                    found = found || UnrollUnsupportedStatement(inner);
            if (branch->elseBranch)
                for (const auto &inner : branch->elseBranch->body)
                    found = found || UnrollUnsupportedStatement(inner);
            return found;
        }
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            for (const auto &inner : block->body)
                if (UnrollUnsupportedStatement(inner))
                    return true;
            return false;
        }
        default: {
            bool found = false;
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                found = found || UnrollUnsupportedExpression(expression);
            });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                for (const auto &inner : nested)
                    found = found || UnrollUnsupportedStatement(inner);
            });
            return found;
        }
        }
    }

    static bool NeedsIterationScope(const std::vector<std::shared_ptr<Statement>> &emitted) {
        for (const auto &statement : emitted) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::VariableDeclaration || statement->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                return true;
            if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
                if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                    return true;
                if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression); method && method->bIsLocalDeclaration)
                    return true;
            }
        }
        return false;
    }

    bool TryUnrollOnce(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const bool isWhile = statement->nodeKind == ASTNodeKind::WhileStatement;
        const bool isRepeat = statement->nodeKind == ASTNodeKind::RepeatStatement;
        if (!isWhile && !isRepeat)
            return false;
        const std::shared_ptr<BlockStatementNode> body = isWhile ? std::static_pointer_cast<WhileStatementNode>(statement)->body
                                                                 : std::static_pointer_cast<RepeatStatementNode>(statement)->body;
        if (!body || body->body.empty())
            return false;
        for (const auto &inner : body->body)
            if (UnrollUnsupportedStatement(inner))
                return false;
        if (isWhile) {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            const auto initial = Evaluate(loop->condition, m_scopes);
            if (!initial || !Truthy(*initial))
                return false;
        }
        const Scopes original = std::move(m_scopes);
        m_scopes = DeepCopyScopes(original);
        struct EmitScope {
            bool &flag;
            ~EmitScope() { flag = false; }
        } emitScope{m_emitting};
        m_emitting = true;
        std::vector<std::shared_ptr<Statement>> iteration;
        iteration.reserve(body->body.size());
        for (const auto &inner : body->body)
            iteration.push_back(CloneStatement(inner));
        bool ok = true;
        if (isWhile) {
            m_scopes.emplace_back();
            TransformBlock(iteration);
            m_scopes.pop_back();
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            const auto after = Evaluate(loop->condition, m_scopes);
            if (!after || Truthy(*after))
                ok = false;
        } else {
            m_scopes.emplace_back();
            TransformBlock(iteration);
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            const auto after = Evaluate(loop->condition, m_scopes);
            m_scopes.pop_back();
            if (!after || !Truthy(*after))
                ok = false;
        }
        if (!ok) {
            m_scopes = std::move(original);
            return false;
        }
        if (NeedsIterationScope(iteration)) {
            auto block = Fission::MakeShared<BlockStatementNode>();
            block->body = std::move(iteration);
            block->bEmitAsDoBlock = true;
            emitted.push_back(std::move(block));
        } else {
            for (auto &inner : iteration)
                emitted.push_back(std::move(inner));
        }
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    static std::shared_ptr<Expression> NegateCondition(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ")
            return unary->operand;
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    static bool SubstituteConstantsInExpr(
        std::shared_ptr<Expression> &expression, const std::unordered_map<const void *, Value> &constants,
        const std::unordered_map<const Expression *, const void *> &bindings, bool &changed
    ) {
        if (!expression)
            return true;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            const auto found = bindings.find(expression.get());
            if (found != bindings.end()) {
                const auto value = constants.find(found->second);
                if (value != constants.end()) {
                    expression = LiteralValue(value->second);
                    changed = true;
                }
            }
            return true;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            SubstituteConstantsInExpr(const_cast<std::shared_ptr<Expression> &>(child), constants, bindings, changed);
        });
        return true;
    }

    static bool FindExitGuard(const std::vector<std::shared_ptr<Statement>> &body, std::shared_ptr<IfStatementNode> &guard) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (const auto block = NodeCast<BlockStatementNode>(statement)) {
                if (FindExitGuard(block->body, guard))
                    return true;
                continue;
            }
            const auto branch = NodeCast<IfStatementNode>(statement);
            if (!branch || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.empty())
                continue;
            size_t lastReal = branch->thenBranch->body.size();
            while (lastReal > 0 && IsNoopStatement(branch->thenBranch->body[lastReal - 1]))
                --lastReal;
            if (lastReal == 0)
                continue;
            const auto &last = branch->thenBranch->body[lastReal - 1];
            if (!last || (last->nodeKind != ASTNodeKind::ReturnExpression && last->nodeKind != ASTNodeKind::BreakStatement))
                continue;
            guard = branch;
            return true;
        }
        return false;
    }

    static bool EraseExitGuard(std::vector<std::shared_ptr<Statement>> &body, const IfStatementNode *guard) {
        for (auto it = body.begin(); it != body.end(); ++it) {
            if (!*it)
                continue;
            if (it->get() == guard) {
                body.erase(it);
                return true;
            }
            if (const auto block = NodeCast<BlockStatementNode>(*it))
                if (EraseExitGuard(block->body, guard))
                    return true;
        }
        return false;
    }

    static bool HasOwnLoopControl(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
        case ASTNodeKind::ReturnExpression:
            return true;
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            return std::ranges::any_of(block->body, [](const auto &inner) { return HasOwnLoopControl(inner); });
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            if (branch->thenBranch && std::ranges::any_of(branch->thenBranch->body, [](const auto &inner) { return HasOwnLoopControl(inner); }))
                return true;
            if (branch->elseBranch && std::ranges::any_of(branch->elseBranch->body, [](const auto &inner) { return HasOwnLoopControl(inner); }))
                return true;
            return false;
        }
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
        case ASTNodeKind::FunctionDeclarationNode:
            return false;
        default:
            return false;
        }
    }

    void CollectDeclaredBindings(const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<const void *> &out) const {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                if (const auto binding = Bound(m_exprBind, declaration->identifier))
                    out.insert(binding);
                else
                    out.insert(declaration.get());
                for (const auto &extra : declaration->extraIdentifiers)
                    out.insert(extra.get());
            } else if (const auto loop = NodeCast<ForNumericNode>(statement)) {
                if (const auto binding = Bound(m_exprBind, loop->loopVariable))
                    out.insert(binding);
                if (loop->lpLoopBody)
                    CollectDeclaredBindings(loop->lpLoopBody->body, out);
            } else if (const auto loop = NodeCast<ForGeneralNode>(statement)) {
                for (const auto &variable : loop->loopVariables)
                    if (const auto binding = Bound(m_exprBind, variable))
                        out.insert(binding);
                if (loop->body)
                    CollectDeclaredBindings(loop->body->body, out);
            } else {
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { CollectDeclaredBindings(nested, out); });
            }
        }
    }

    static bool HasOwnLoopControlExcept(const std::shared_ptr<Statement> &statement, const Statement *skip) {
        if (!statement || statement.get() == skip)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
        case ASTNodeKind::ReturnExpression:
            return true;
        case ASTNodeKind::BlockStatement:
            return std::ranges::any_of(std::static_pointer_cast<BlockStatementNode>(statement)->body, [&](const auto &inner) { return HasOwnLoopControlExcept(inner, skip); });
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            if (branch->thenBranch && std::ranges::any_of(branch->thenBranch->body, [&](const auto &inner) { return HasOwnLoopControlExcept(inner, skip); }))
                return true;
            if (branch->elseBranch && std::ranges::any_of(branch->elseBranch->body, [&](const auto &inner) { return HasOwnLoopControlExcept(inner, skip); }))
                return true;
            return false;
        }
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
        case ASTNodeKind::FunctionDeclarationNode:
        case ASTNodeKind::VariableDeclaration:
            return false;
        default:
            return false;
        }
    }

    bool NormalizeBreakGuard(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &after) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body)
            return false;
        const auto literal = AsLiteral<BooleanLiteralNode>(loop->condition);
        if (!literal || !literal->value)
            return false;
        size_t guardIndex = loop->body->body.size();
        std::shared_ptr<IfStatementNode> guard;
        for (size_t index = 0; index < loop->body->body.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(loop->body->body[index]);
            if (!branch || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.empty())
                continue;
            size_t last = branch->thenBranch->body.size();
            while (last > 0 && IsNoopStatement(branch->thenBranch->body[last - 1]))
                --last;
            if (last == 0)
                continue;
            const auto &lastStatement = branch->thenBranch->body[last - 1];
            if (lastStatement && (lastStatement->nodeKind == ASTNodeKind::ReturnExpression || lastStatement->nodeKind == ASTNodeKind::BreakStatement)) {
                guardIndex = index;
                guard = branch;
                break;
            }
        }
        if (!guard || guardIndex == loop->body->body.size())
            return false;
        const auto condition = NegateCondition(guard->condition);
        if (std::ranges::any_of(loop->body->body, [&](const auto &inner) { return HasOwnLoopControlExcept(inner, guard.get()); }))
            return false;
        const auto initial = Evaluate(condition, m_scopes);
        if (!initial || !Truthy(*initial))
            return false;
        std::unordered_set<const void *> bodyDeclared;
        CollectDeclaredBindings(loop->body->body, bodyDeclared);
        const LiveSet conditionIds = ReadsExpression(guard->condition);
        for (const auto &binding : conditionIds)
            if (bodyDeclared.contains(binding))
                return false;
        std::vector<size_t> trailing;
        for (size_t index = guardIndex + 1; index < loop->body->body.size(); ++index) {
            const auto &inner = loop->body->body[index];
            if (IsNoopStatement(inner)) {
                trailing.push_back(index);
                continue;
            }
            const auto assignment = NodeCast<AssignmentStatementNode>(inner);
            const auto *target = assignment ? NameOf(assignment->left) : nullptr;
            const bool literalRhs = assignment && assignment->right &&
                                    (AsLiteral<NumberLiteralNode>(assignment->right) || AsLiteral<IntegerLiteralNode>(assignment->right) ||
                                     AsLiteral<StringLiteralNode>(assignment->right) || AsLiteral<BooleanLiteralNode>(assignment->right) ||
                                     AsLiteral<NilLiteralNode>(assignment->right));
            if (!assignment || !target || !assignment->extraLeft.empty() || !assignment->extraRight.empty() || !literalRhs)
                return false;
            const auto binding = m_exprBind.find(assignment->left.get());
            if (binding == m_exprBind.end())
                return false;
            ReadCollector collector;
            collector.Push();
            for (const auto &bodyStatement : loop->body->body)
                collector.CollectStatement(bodyStatement, nullptr);
            collector.Pop();
            if (collector.reads.contains(binding->second))
                return false;
            trailing.push_back(index);
        }
        // A guard arm that returns runs after the loop; statements it reads must exist outside the loop body.
        const auto &last = guard->thenBranch->body.back();
        if (last->nodeKind == ASTNodeKind::ReturnExpression) {
            LiveSet captures;
            AddAllMappedStatements(guard->thenBranch->body, captures);
            for (const auto &binding : captures)
                if (bodyDeclared.contains(binding))
                    return false;
            auto block = Fission::MakeShared<BlockStatementNode>();
            block->body = std::move(guard->thenBranch->body);
            block->bEmitAsDoBlock = true;
            after.push_back(std::move(block));
        } else if (guard->thenBranch->body.size() > 1) {
            auto block = Fission::MakeShared<BlockStatementNode>();
            block->body.assign(guard->thenBranch->body.begin(), guard->thenBranch->body.end() - 1);
            block->bEmitAsDoBlock = true;
            after.push_back(std::move(block));
        }
        std::sort(trailing.begin(), trailing.end(), std::greater<>());
        trailing.push_back(guardIndex);
        for (const size_t index : trailing)
            loop->body->body.erase(loop->body->body.begin() + static_cast<std::ptrdiff_t>(index));
        loop->condition = condition;
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    enum class UnrollFlow { Next, Break, Continue, Return, Invalid };

    static bool WritesLoopControl(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
            return true;
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            return std::ranges::any_of(block->body, [](const auto &inner) { return WritesLoopControl(inner); });
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            if (branch->thenBranch && std::ranges::any_of(branch->thenBranch->body, [](const auto &inner) { return WritesLoopControl(inner); }))
                return true;
            if (branch->elseBranch && std::ranges::any_of(branch->elseBranch->body, [](const auto &inner) { return WritesLoopControl(inner); }))
                return true;
            return false;
        }
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
        case ASTNodeKind::FunctionDeclarationNode:
            return false;
        default:
            return false;
        }
    }

    UnrollFlow TransformUnrolledStatement(std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &out) {
        if (!statement)
            return UnrollFlow::Next;
        switch (statement->nodeKind) {
        case ASTNodeKind::Comment:
        case ASTNodeKind::NoExpression:
            out.push_back(std::move(statement));
            return UnrollFlow::Next;
        case ASTNodeKind::ReturnExpression: {
            TransformStatement(statement, out);
            return UnrollFlow::Return;
        }
        case ASTNodeKind::BreakStatement:
            return UnrollFlow::Break;
        case ASTNodeKind::ContinueStatement:
            return UnrollFlow::Continue;
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            m_scopes.emplace_back();
            std::vector<std::shared_ptr<Statement>> nested;
            const auto flow = TransformUnrolledBlock(block->body, nested);
            m_scopes.pop_back();
            if (!nested.empty()) {
                block->body = std::move(nested);
                out.push_back(std::move(statement));
            }
            return flow;
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            TransformExpression(branch->condition);
            if (const auto condition = Evaluate(branch->condition, m_scopes)) {
                const auto &arm = Truthy(*condition) ? branch->thenBranch : branch->elseBranch;
                if (!arm)
                    return UnrollFlow::Next;
                m_scopes.emplace_back();
                std::vector<std::shared_ptr<Statement>> nested;
                const auto flow = TransformUnrolledBlock(arm->body, nested);
                m_scopes.pop_back();
                if (!nested.empty()) {
                    auto wrapped = Fission::MakeShared<BlockStatementNode>();
                    wrapped->body = std::move(nested);
                    wrapped->bEmitAsDoBlock = true;
                    out.push_back(std::move(wrapped));
                }
                return flow;
            }
            if (!branch->thenBranch && !branch->elseBranch) {
                const Scopes snapshot = DeepCopyScopes(m_scopes);
                MergeBranches(m_scopes, snapshot, snapshot);
                out.push_back(std::move(statement));
                return UnrollFlow::Next;
            }
            const auto original = KnownValues(m_scopes);
            std::vector<KnownValue> thenValues;
            std::vector<std::shared_ptr<Statement>> thenOut;
            std::vector<std::shared_ptr<Statement>> elseOut;
            UnrollFlow thenFlow = UnrollFlow::Next;
            UnrollFlow elseFlow = UnrollFlow::Next;
            if (branch->thenBranch) {
                SeedKnownValues(m_scopes, original);
                m_scopes.emplace_back();
                thenFlow = TransformUnrolledBlock(branch->thenBranch->body, thenOut);
                m_scopes.pop_back();
                if (branch->elseBranch)
                    thenValues = TakeKnownValues(m_scopes);
            }
            if (branch->elseBranch) {
                SeedKnownValues(m_scopes, original);
                m_scopes.emplace_back();
                elseFlow = TransformUnrolledBlock(branch->elseBranch->body, elseOut);
                m_scopes.pop_back();
            }
            if (thenFlow == UnrollFlow::Invalid || elseFlow == UnrollFlow::Invalid ||
                (thenFlow == UnrollFlow::Break || thenFlow == UnrollFlow::Continue) ||
                (elseFlow == UnrollFlow::Break || elseFlow == UnrollFlow::Continue)) {
                TakeKnownValues(m_scopes);
                SeedKnownValues(m_scopes, original);
                return UnrollFlow::Invalid;
            }
            if (branch->elseBranch)
                MergeKnownValues(m_scopes, branch->thenBranch ? thenValues : original, true);
            else
                MergeKnownValues(m_scopes, original, false);
            if (branch->thenBranch)
                branch->thenBranch->body = std::move(thenOut);
            if (branch->elseBranch)
                branch->elseBranch->body = std::move(elseOut);
            out.push_back(std::move(statement));
            if (thenFlow == UnrollFlow::Return && elseFlow == UnrollFlow::Return)
                return UnrollFlow::Return;
            return UnrollFlow::Next;
        }
        default: {
            const bool isLoop = statement->nodeKind == ASTNodeKind::WhileStatement || statement->nodeKind == ASTNodeKind::RepeatStatement ||
                                statement->nodeKind == ASTNodeKind::ForNumeric || statement->nodeKind == ASTNodeKind::ForGeneral;
            std::vector<std::shared_ptr<Statement>> single{std::move(statement)};
            TransformBlock(single);
            bool endsWithReturn = isLoop && !single.empty();
            const Statement *last = endsWithReturn ? single.back().get() : nullptr;
            while (const auto *block = dynamic_cast<const BlockStatementNode *>(last)) {
                if (block->body.empty()) {
                    last = nullptr;
                    break;
                }
                last = block->body.back().get();
            }
            endsWithReturn = endsWithReturn && last && last->nodeKind == ASTNodeKind::ReturnExpression;
            for (auto &inner : single)
                out.push_back(std::move(inner));
            return endsWithReturn ? UnrollFlow::Return : UnrollFlow::Next;
        }
        }
    }

    UnrollFlow TransformUnrolledBlock(std::vector<std::shared_ptr<Statement>> &body, std::vector<std::shared_ptr<Statement>> &out) {
        UnrollFlow flow = UnrollFlow::Next;
        for (auto &statement : body) {
            if (!statement)
                continue;
            flow = TransformUnrolledStatement(statement, out);
            if (flow != UnrollFlow::Next)
                break;
        }
        return flow;
    }

    bool HasKnownConditionTest(const std::vector<std::shared_ptr<Statement>> &body, const Scopes &scopes) const {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            switch (statement->nodeKind) {
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                if (Evaluate(branch->condition, scopes))
                    return true;
                if (branch->thenBranch && HasKnownConditionTest(branch->thenBranch->body, scopes))
                    return true;
                if (branch->elseBranch && HasKnownConditionTest(branch->elseBranch->body, scopes))
                    return true;
                return false;
            }
            case ASTNodeKind::BlockStatement:
                if (HasKnownConditionTest(std::static_pointer_cast<BlockStatementNode>(statement)->body, scopes))
                    return true;
                break;
            case ASTNodeKind::WhileStatement:
                if (const auto loop = std::static_pointer_cast<WhileStatementNode>(statement); loop->body && HasKnownConditionTest(loop->body->body, scopes))
                    return true;
                break;
            case ASTNodeKind::RepeatStatement:
                if (const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement); loop->body && HasKnownConditionTest(loop->body->body, scopes))
                    return true;
                break;
            case ASTNodeKind::ForNumeric:
                if (const auto loop = std::static_pointer_cast<ForNumericNode>(statement); loop->lpLoopBody && HasKnownConditionTest(loop->lpLoopBody->body, scopes))
                    return true;
                break;
            case ASTNodeKind::ForGeneral:
                if (const auto loop = std::static_pointer_cast<ForGeneralNode>(statement); loop->body && HasKnownConditionTest(loop->body->body, scopes))
                    return true;
                break;
            case ASTNodeKind::FunctionDeclarationNode:
                break;
            default:
                break;
            }
        }
        return false;
    }

    struct DispatchArm {
        std::shared_ptr<Expression> key;
        std::shared_ptr<BlockStatementNode> block;
    };

    static bool DispatchEquality(const std::shared_ptr<Expression> &condition, std::string &variable, std::shared_ptr<Expression> &key) {
        const auto binary = NodeCast<BinaryExpressionNode>(condition);
        if (!binary || binary->op != "==")
            return false;
        const auto literalKey = [](const std::shared_ptr<Expression> &expression) {
            return AsLiteral<NumberLiteralNode>(expression) || AsLiteral<IntegerLiteralNode>(expression) ||
                   AsLiteral<StringLiteralNode>(expression) || AsLiteral<BooleanLiteralNode>(expression);
        };
        if (const auto *left = NameOf(binary->left); left && literalKey(binary->right)) {
            variable = *left;
            key = binary->right;
            return true;
        }
        if (const auto *right = NameOf(binary->right); right && literalKey(binary->left)) {
            variable = *right;
            key = binary->left;
            return true;
        }
        return false;
    }

    static bool FlattenDispatchChain(const std::shared_ptr<IfStatementNode> &root, std::string &variable, std::vector<DispatchArm> &arms,
                                     std::shared_ptr<BlockStatementNode> &defaultArm) {
        auto current = root;
        while (current) {
            std::string currentVariable;
            std::shared_ptr<Expression> key;
            if (!DispatchEquality(current->condition, currentVariable, key))
                return false;
            if (variable.empty())
                variable = currentVariable;
            else if (variable != currentVariable)
                return false;
            if (!current->thenBranch)
                return false;
            arms.push_back(DispatchArm{key, current->thenBranch});
            if (!current->elseBranch)
                return true;
            std::shared_ptr<Statement> nested;
            for (const auto &inner : current->elseBranch->body) {
                if (IsNoopStatement(inner))
                    continue;
                if (nested)
                    return false;
                nested = inner;
            }
            if (const auto next = NodeCast<IfStatementNode>(nested)) {
                current = next;
                continue;
            }
            defaultArm = current->elseBranch;
            return true;
        }
        return false;
    }

    bool TryExtractDispatch(const std::shared_ptr<IfStatementNode> &root, std::string &variable, std::vector<DispatchArm> &arms,
                            std::shared_ptr<BlockStatementNode> &defaultArm) const {
        defaultArm = nullptr;
        if (!root)
            return false;
        if (FlattenDispatchChain(root, variable, arms, defaultArm))
            return true;
        // A range guard around an equality dispatch: every selected arm must satisfy the guard.
        if (root->elseBranch || !root->thenBranch)
            return false;
        std::shared_ptr<Statement> nested;
        for (const auto &inner : root->thenBranch->body) {
            if (IsNoopStatement(inner))
                continue;
            if (nested)
                return false;
            nested = inner;
        }
        const auto inner = NodeCast<IfStatementNode>(nested);
        if (!inner)
            return false;
        variable.clear();
        arms.clear();
        defaultArm = nullptr;
        if (!FlattenDispatchChain(inner, variable, arms, defaultArm) || defaultArm || arms.empty())
            return false;
        for (const auto &arm : arms) {
            const auto keyValue = Evaluate(arm.key, m_scopes);
            if (!keyValue)
                return false;
            Scopes probe = m_scopes;
            probe.emplace_back();
            probe.back()[variable] = Slot{*keyValue, nullptr, nullptr};
            const auto guard = Evaluate(root->condition, probe);
            if (!guard || !Truthy(*guard))
                return false;
        }
        return true;
    }

    static bool HasOuterLoopControl(const std::vector<std::shared_ptr<Statement>> &body, bool nestedLoop = false) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            switch (statement->nodeKind) {
            case ASTNodeKind::BreakStatement:
            case ASTNodeKind::ContinueStatement:
                if (!nestedLoop)
                    return true;
                break;
            case ASTNodeKind::BlockStatement:
                if (HasOuterLoopControl(std::static_pointer_cast<BlockStatementNode>(statement)->body, nestedLoop))
                    return true;
                break;
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                if (branch->thenBranch && HasOuterLoopControl(branch->thenBranch->body, nestedLoop))
                    return true;
                if (branch->elseBranch && HasOuterLoopControl(branch->elseBranch->body, nestedLoop))
                    return true;
                break;
            }
            case ASTNodeKind::WhileStatement:
                if (HasOuterLoopControl(std::static_pointer_cast<WhileStatementNode>(statement)->body->body, true))
                    return true;
                break;
            case ASTNodeKind::RepeatStatement:
                if (HasOuterLoopControl(std::static_pointer_cast<RepeatStatementNode>(statement)->body->body, true))
                    return true;
                break;
            case ASTNodeKind::ForNumeric:
                if (HasOuterLoopControl(std::static_pointer_cast<ForNumericNode>(statement)->lpLoopBody->body, true))
                    return true;
                break;
            case ASTNodeKind::ForGeneral:
                if (HasOuterLoopControl(std::static_pointer_cast<ForGeneralNode>(statement)->body->body, true))
                    return true;
                break;
            case ASTNodeKind::FunctionDeclarationNode:
                break;
            default:
                break;
            }
        }
        return false;
    }

    bool RewriteHandlerReturns(std::vector<std::shared_ptr<Statement>> &body, bool &hasReturn) {
        for (auto &statement : body) {
            if (!statement)
                continue;
            switch (statement->nodeKind) {
            case ASTNodeKind::ReturnExpression: {
                const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
                if (ret->returnValues.size() > 1)
                    return false;
                std::vector<std::shared_ptr<Expression>> values;
                values.push_back(Fission::MakeShared<BooleanLiteralNode>(true));
                if (!ret->returnValues.empty())
                    values.push_back(ret->returnValues.front());
                ret->returnValues = std::move(values);
                hasReturn = true;
                break;
            }
            case ASTNodeKind::BlockStatement:
                if (!RewriteHandlerReturns(std::static_pointer_cast<BlockStatementNode>(statement)->body, hasReturn))
                    return false;
                break;
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                if (branch->thenBranch && !RewriteHandlerReturns(branch->thenBranch->body, hasReturn))
                    return false;
                if (branch->elseBranch && !RewriteHandlerReturns(branch->elseBranch->body, hasReturn))
                    return false;
                break;
            }
            case ASTNodeKind::WhileStatement:
                if (!RewriteHandlerReturns(std::static_pointer_cast<WhileStatementNode>(statement)->body->body, hasReturn))
                    return false;
                break;
            case ASTNodeKind::RepeatStatement:
                if (!RewriteHandlerReturns(std::static_pointer_cast<RepeatStatementNode>(statement)->body->body, hasReturn))
                    return false;
                break;
            case ASTNodeKind::ForNumeric:
                if (!RewriteHandlerReturns(std::static_pointer_cast<ForNumericNode>(statement)->lpLoopBody->body, hasReturn))
                    return false;
                break;
            case ASTNodeKind::ForGeneral:
                if (!RewriteHandlerReturns(std::static_pointer_cast<ForGeneralNode>(statement)->body->body, hasReturn))
                    return false;
                break;
            default:
                break;
            }
        }
        return true;
    }

    static std::shared_ptr<Expression> NewIdentifier(const std::string &name, std::shared_ptr<Identifier> &sharedId) {
        if (!sharedId)
            sharedId = Fission::MakeShared<Identifier>(name);
        return Fission::MakeShared<IdentifierExpressionNode>(sharedId);
    }

    static void CollectMentionedStatement(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &names) {
        if (!statement)
            return;
        if (const auto expression = AsExpression(statement))
            if (const auto *name = NameOf(expression))
                names.insert(*name);
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            if (function->lpFunctionBody)
                for (const auto &inner : function->lpFunctionBody->body)
                    CollectMentionedStatement(inner, names);
            return;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectMentionedExpression(expression, names); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                CollectMentionedStatement(inner, names);
        });
    }

    static void CollectMentionedExpression(const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &names) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            names.insert(*name);
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                for (const auto &inner : function->lpFunctionBody->body)
                    CollectMentionedStatement(inner, names);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectMentionedExpression(child, names); });
    }

    bool TryReplaceStateMachine(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body || loop->body->body.empty())
            return false;
        size_t dispatchIndex = loop->body->body.size();
        std::shared_ptr<IfStatementNode> dispatch;
        for (size_t index = 0; index < loop->body->body.size(); ++index) {
            if (const auto branch = NodeCast<IfStatementNode>(loop->body->body[index])) {
                dispatch = branch;
                dispatchIndex = index;
            }
        }
        if (!dispatch || dispatchIndex + 1 != loop->body->body.size())
            return false;
        std::string variable;
        std::vector<DispatchArm> arms;
        std::shared_ptr<BlockStatementNode> defaultArm;
        if (!TryExtractDispatch(dispatch, variable, arms, defaultArm) || arms.empty())
            return false;
        for (const auto &arm : arms)
            if (!arm.block || HasOuterLoopControl(arm.block->body))
                return false;
        if (defaultArm && HasOuterLoopControl(defaultArm->body))
            return false;
        std::unordered_set<std::string> outerNames;
        for (const auto &scope : m_scopes)
            for (const auto &[name, _] : scope)
                outerNames.insert(name);
        for (size_t index = 0; index < dispatchIndex; ++index)
            if (loop->body->body[index])
                CollectLocalDeclarations(std::vector<std::shared_ptr<Statement>>{loop->body->body[index]}, outerNames);
        bool hasReturn = false;
        for (auto &arm : arms)
            if (!RewriteHandlerReturns(arm.block->body, hasReturn))
                return false;
        if (defaultArm && !RewriteHandlerReturns(defaultArm->body, hasReturn))
            return false;

        const std::string dispatchName = "__fission_dispatch_" + std::to_string(++m_dispatchId);
        std::shared_ptr<Identifier> dispatchId;
        const std::string returnedName = "__fission_returned_" + std::to_string(m_dispatchId);
        std::shared_ptr<Identifier> returnedId;
        const std::string resultName = "__fission_result_" + std::to_string(m_dispatchId);
        std::shared_ptr<Identifier> resultId;
        auto newBody = Fission::MakeShared<BlockStatementNode>();
        for (size_t index = 0; index < dispatchIndex; ++index)
            newBody->body.push_back(loop->body->body[index]);

        std::shared_ptr<Expression> dispatchInit;
        if (defaultArm) {
            dispatchInit = Fission::MakeShared<TableLiteralNode>();
        } else {
            auto metatable = Fission::MakeShared<TableLiteralNode>();
            auto noopBody = Fission::MakeShared<BlockStatementNode>();
            auto noopBodyReturn = Fission::MakeShared<BlockStatementNode>();
            auto noopReturnFunction = Fission::MakeShared<FunctionDeclarationNode>(
                "", 0, std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>>{}, false, noopBodyReturn, false
            );
            noopReturnFunction->bAnonymousInline = true;
            noopBody->body.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{noopReturnFunction}));
            m_addsFunction = true;
            auto noopHandler = Fission::MakeShared<FunctionDeclarationNode>(
                "", 0, std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>>{}, false, noopBody, false
            );
            noopHandler->bAnonymousInline = true;
            metatable->expressions.push_back(Fission::MakeShared<BinaryExpressionNode>("=", Fission::MakeShared<StringLiteralNode>("__index"), noopHandler));
            auto emptyTable = Fission::MakeShared<TableLiteralNode>();
            std::vector<std::shared_ptr<Expression>> setmetatableArgs{emptyTable, metatable};
            dispatchInit = Fission::MakeShared<CallExpressionNode>(
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("setmetatable")),
                setmetatableArgs, std::vector<std::shared_ptr<Expression>>{}, false, false
            );
        }
        newBody->body.push_back(Fission::MakeShared<VariableDeclarationNode>(NewIdentifier(dispatchName, dispatchId), dispatchInit));
        for (auto &arm : arms) {
            auto target = Fission::MakeShared<IndexExpressionNode>(NewIdentifier(dispatchName, dispatchId), CloneExpression(arm.key));
            auto function = Fission::MakeShared<FunctionDeclarationNode>(
                "", 0, std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>>{}, false, arm.block, false
            );
            function->bAnonymousInline = true;
            m_addsFunction = true;
            std::unordered_set<std::string> mentioned;
            CollectMentionedStatement(arm.block, mentioned);
            for (const auto &name : mentioned)
                if (outerNames.contains(name)) {
                    function->capturedNames.insert(name);
                    m_captured.insert(name);
                }
            newBody->body.push_back(Fission::MakeShared<AssignmentStatementNode>(target, function));
        }
        std::shared_ptr<Identifier> stateId;
        std::shared_ptr<Expression> callTarget = Fission::MakeShared<IndexExpressionNode>(
            NewIdentifier(dispatchName, dispatchId), NewIdentifier(variable, stateId)
        );
        if (defaultArm) {
            auto defaultFunction = Fission::MakeShared<FunctionDeclarationNode>(
                "", 0, std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>>{}, false, defaultArm, false
            );
            defaultFunction->bAnonymousInline = true;
            std::unordered_set<std::string> defaultMentioned;
            CollectMentionedStatement(defaultArm, defaultMentioned);
            for (const auto &name : defaultMentioned)
                if (outerNames.contains(name)) {
                    defaultFunction->capturedNames.insert(name);
                    m_captured.insert(name);
                }
            auto fallback = Fission::MakeShared<BinaryExpressionNode>("or", callTarget, defaultFunction);
            const std::string handlerName = "__fission_handler_" + std::to_string(m_dispatchId);
            std::shared_ptr<Identifier> handlerId;
            newBody->body.push_back(Fission::MakeShared<VariableDeclarationNode>(NewIdentifier(handlerName, handlerId), fallback));
            callTarget = NewIdentifier(handlerName, handlerId);
        }
        if (hasReturn) {
            auto call = Fission::MakeShared<CallExpressionNode>(callTarget, std::vector<std::shared_ptr<Expression>>{},
                                                               std::vector<std::shared_ptr<Expression>>{}, false, false);
            auto decl = Fission::MakeShared<VariableDeclarationNode>(NewIdentifier(returnedName, returnedId), call);
            decl->extraIdentifiers.push_back(NewIdentifier(resultName, resultId));
            newBody->body.push_back(decl);
            auto check = Fission::MakeShared<IfStatementNode>();
            check->condition = NewIdentifier(returnedName, returnedId);
            check->thenBranch = Fission::MakeShared<BlockStatementNode>();
            std::vector<std::shared_ptr<Expression>> returnValues{NewIdentifier(resultName, resultId)};
            check->thenBranch->body.push_back(Fission::MakeShared<ReturnStatementNode>(returnValues));
            newBody->body.push_back(check);
        } else {
            newBody->body.push_back(Fission::MakeShared<ExpressionStatementNode>(
                Fission::MakeShared<CallExpressionNode>(callTarget, std::vector<std::shared_ptr<Expression>>{},
                                                       std::vector<std::shared_ptr<Expression>>{}, false, false)
            ));
        }
        loop->body = newBody;
        InvalidateWrittenOuter(statement);
        emitted.clear();
        emitted.push_back(statement);
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    static bool HasLoopJumpControl(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
            return true;
        case ASTNodeKind::BlockStatement:
            return std::ranges::any_of(std::static_pointer_cast<BlockStatementNode>(statement)->body, [](const auto &inner) { return HasLoopJumpControl(inner); });
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            if (branch->thenBranch && std::ranges::any_of(branch->thenBranch->body, [](const auto &inner) { return HasLoopJumpControl(inner); }))
                return true;
            if (branch->elseBranch && std::ranges::any_of(branch->elseBranch->body, [](const auto &inner) { return HasLoopJumpControl(inner); }))
                return true;
            return false;
        }
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
        case ASTNodeKind::FunctionDeclarationNode:
            return false;
        default:
            return false;
        }
    }

    static void CollectDirectDeclaredNames(const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<std::string> &names) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                if (const auto *name = NameOf(declaration->identifier))
                    names.insert(*name);
                for (const auto &extra : declaration->extraIdentifiers)
                    if (const auto *name = NameOf(extra))
                        names.insert(*name);
            }
        }
    }

    void CollectDownstreamMentions(const std::vector<std::shared_ptr<Statement>> &body, const std::shared_ptr<Expression> &condition,
                                   std::unordered_set<std::string> &names) const {
        for (const auto &inner : body)
            CollectMentionedStatement(inner, names);
        CollectMentionedExpression(condition, names);
    }

    bool BuildHoistedPrefix(const std::vector<std::shared_ptr<Statement>> &prefix, const std::unordered_set<std::string> &downstream,
                            std::vector<std::shared_ptr<Statement>> &transformedPrefix, std::vector<std::shared_ptr<Statement>> &loopPrefixCopy,
                            bool &hoisted) {
        hoisted = false;
        for (const auto &inner : prefix) {
            if (!inner)
                continue;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(inner); declaration && declaration->extraIdentifiers.empty()) {
                const auto *name = NameOf(declaration->identifier);
                if (name && downstream.contains(*name)) {
                    if (declaration->bConst || m_captured.contains(*name))
                        return false;
                    hoisted = true;
                    transformedPrefix.push_back(inner);
                    auto value = declaration->value ? CloneExpression(declaration->value) : std::shared_ptr<Expression>(Fission::MakeShared<NilLiteralNode>());
                    loopPrefixCopy.push_back(Fission::MakeShared<AssignmentStatementNode>(CloneExpression(declaration->identifier), value));
                    continue;
                }
                transformedPrefix.push_back(inner);
                loopPrefixCopy.push_back(CloneStatement(inner));
                continue;
            }
            if (const auto wrapped = NodeCast<ExpressionStatementNode>(inner)) {
                const auto call = NodeCast<CallExpressionNode>(wrapped->expression);
                const auto method = NodeCast<NameCallExpressionNode>(wrapped->expression);
                if ((call && call->bIsLocalDeclaration && !call->rets.empty()) ||
                    (method && method->bIsLocalDeclaration && !method->rets.empty())) {
                    auto clone = CloneStatement(inner);
                    const auto clonedWrapped = NodeCast<ExpressionStatementNode>(clone);
                    if (const auto clonedCall = NodeCast<CallExpressionNode>(clonedWrapped->expression); clonedCall && clonedCall->bIsLocalDeclaration)
                        clonedCall->bIsLocalDeclaration = false;
                    else if (const auto clonedMethod = NodeCast<NameCallExpressionNode>(clonedWrapped->expression); clonedMethod && clonedMethod->bIsLocalDeclaration)
                        clonedMethod->bIsLocalDeclaration = false;
                    transformedPrefix.push_back(inner);
                    loopPrefixCopy.push_back(std::move(clone));
                    continue;
                }
            }
            transformedPrefix.push_back(inner);
            loopPrefixCopy.push_back(CloneStatement(inner));
        }
        return true;
    }

    bool TryConvertReturningLoop(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body || loop->body->body.empty())
            return false;
        const auto literal = AsLiteral<BooleanLiteralNode>(loop->condition);
        if (!literal || !literal->value)
            return false;
        size_t ifIndex = loop->body->body.size();
        while (ifIndex > 0 && IsNoopStatement(loop->body->body[ifIndex - 1]))
            --ifIndex;
        if (ifIndex == 0)
            return false;
        const auto branch = NodeCast<IfStatementNode>(loop->body->body[ifIndex - 1]);
        if (!branch || !branch->condition || !branch->thenBranch)
            return false;
        const auto lastIsReturn = [](const std::shared_ptr<BlockStatementNode> &block) {
            if (!block)
                return false;
            size_t last = block->body.size();
            while (last > 0 && IsNoopStatement(block->body[last - 1]))
                --last;
            return last > 0 && block->body[last - 1] && block->body[last - 1]->nodeKind == ASTNodeKind::ReturnExpression;
        };
        const bool thenReturns = lastIsReturn(branch->thenBranch);
        const bool elseReturns = lastIsReturn(branch->elseBranch);
        if (thenReturns == elseReturns)
            return false;
        const auto exitArm = thenReturns ? branch->thenBranch : branch->elseBranch;
        const auto continueArm = thenReturns ? branch->elseBranch : branch->thenBranch;
        if (!exitArm || (!thenReturns && !continueArm))
            return false;
        std::vector<std::shared_ptr<Statement>> prefix(loop->body->body.begin(), loop->body->body.begin() + static_cast<std::ptrdiff_t>(ifIndex - 1));
        for (const auto &inner : prefix)
            if (HasLoopJumpControl(inner))
                return false;
        const bool continueEmpty = !continueArm || std::ranges::all_of(continueArm->body, [](const auto &inner) { return IsNoopStatement(inner); });
        if (continueArm && !continueEmpty)
            for (const auto &inner : continueArm->body)
                if (HasLoopJumpControl(inner))
                    return false;
        for (const auto &inner : exitArm->body)
            if (HasLoopJumpControl(inner))
                return false;

        if (continueEmpty) {
            std::unordered_set<std::string> exitMentions;
            for (const auto &inner : exitArm->body)
                CollectMentionedStatement(inner, exitMentions);
            std::vector<std::shared_ptr<Statement>> hoistedDeclarations;
            std::vector<std::shared_ptr<Statement>> repeatBody;
            bool hoisted = false;
            for (const auto &inner : prefix) {
                if (!inner)
                    continue;
                if (const auto declaration = NodeCast<VariableDeclarationNode>(inner); declaration && declaration->extraIdentifiers.empty()) {
                    const auto *name = NameOf(declaration->identifier);
                    if (name && exitMentions.contains(*name)) {
                        if (declaration->bConst || m_captured.contains(*name))
                            return false;
                        hoisted = true;
                        auto hoistedDecl = Fission::MakeShared<VariableDeclarationNode>(CloneExpression(declaration->identifier), nullptr);
                        hoistedDecl->type = declaration->type;
                        hoistedDeclarations.push_back(std::move(hoistedDecl));
                        auto value = declaration->value ? CloneExpression(declaration->value) : std::shared_ptr<Expression>(Fission::MakeShared<NilLiteralNode>());
                        repeatBody.push_back(Fission::MakeShared<AssignmentStatementNode>(CloneExpression(declaration->identifier), value));
                        continue;
                    }
                }
                repeatBody.push_back(CloneStatement(inner));
            }
            auto repeat = Fission::MakeShared<RepeatStatementNode>();
            repeat->condition = thenReturns ? branch->condition : NegateCondition(branch->condition);
            repeat->body = Fission::MakeShared<BlockStatementNode>();
            repeat->body->body = std::move(repeatBody);
            std::vector<std::shared_ptr<Statement>> exitBody = exitArm->body;
            const bool wrap = hoisted;
            if (wrap)
                m_scopes.emplace_back();
            TransformBlock(hoistedDeclarations);
            TransformLoopBodyNormally(repeat);
            TransformExpression(repeat->condition);
            TransformBlock(exitBody);
            if (wrap)
                m_scopes.pop_back();
            emitted.clear();
            if (wrap) {
                auto wrapper = Fission::MakeShared<BlockStatementNode>();
                wrapper->bEmitAsDoBlock = true;
                for (auto &inner : hoistedDeclarations)
                    wrapper->body.push_back(std::move(inner));
                wrapper->body.push_back(std::move(repeat));
                for (auto &inner : exitBody)
                    wrapper->body.push_back(std::move(inner));
                emitted.push_back(std::move(wrapper));
            } else {
                emitted.push_back(std::move(repeat));
                for (auto &inner : exitBody)
                    emitted.push_back(std::move(inner));
            }
            ++m_changes;
        InvalidateLiveCache();
            return true;
        }

        if (!thenReturns && !continueEmpty) {
            const auto initial = Evaluate(branch->condition, m_scopes);
            std::unordered_set<std::string> prefixLocals;
            CollectDirectDeclaredNames(prefix, prefixLocals);
            bool safe = initial && Truthy(*initial) && !prefixLocals.empty();
            if (safe) {
                std::unordered_set<std::string> conditionMentions;
                CollectMentionedExpression(branch->condition, conditionMentions);
                for (const auto &name : prefixLocals)
                    if (conditionMentions.contains(name))
                        safe = false;
                for (const auto &inner : continueArm->body) {
                    if (IsNoopStatement(inner))
                        continue;
                    const auto assignment = NodeCast<AssignmentStatementNode>(inner);
                    const auto *target = assignment ? NameOf(assignment->left) : nullptr;
                    if (!assignment || !target || !prefixLocals.contains(*target) || m_captured.contains(*target) ||
                        !assignment->extraLeft.empty() || !assignment->extraRight.empty() || !assignment->right) {
                        safe = false;
                        break;
                    }
                }
            }
            if (safe) {
                std::unordered_set<std::string> exitMentions;
                for (const auto &inner : exitArm->body)
                    CollectMentionedStatement(inner, exitMentions);
                std::vector<std::shared_ptr<Statement>> hoistedDeclarations;
                std::vector<std::shared_ptr<Statement>> loopBody;
                for (const auto &inner : prefix) {
                    if (!inner)
                        continue;
                    if (const auto declaration = NodeCast<VariableDeclarationNode>(inner); declaration && declaration->extraIdentifiers.empty()) {
                        const auto *name = NameOf(declaration->identifier);
                        if (name && exitMentions.contains(*name)) {
                            if (declaration->bConst || m_captured.contains(*name)) {
                                safe = false;
                                break;
                            }
                            auto hoisted = Fission::MakeShared<VariableDeclarationNode>(CloneExpression(declaration->identifier), nullptr);
                            hoisted->type = declaration->type;
                            hoistedDeclarations.push_back(std::move(hoisted));
                            auto value = declaration->value ? CloneExpression(declaration->value) : std::shared_ptr<Expression>(Fission::MakeShared<NilLiteralNode>());
                            loopBody.push_back(Fission::MakeShared<AssignmentStatementNode>(CloneExpression(declaration->identifier), value));
                            continue;
                        }
                    }
                    loopBody.push_back(CloneStatement(inner));
                }
                if (safe) {
                    std::vector<std::shared_ptr<Statement>> exitBody = exitArm->body;
                    loop->condition = branch->condition;
                    loop->body->body = std::move(loopBody);
                    const bool wrap = !hoistedDeclarations.empty();
                    if (wrap)
                        m_scopes.emplace_back();
                    TransformBlock(hoistedDeclarations);
                    TransformLoopBodyNormally(statement);
                    TransformExpression(loop->condition);
                    TransformBlock(exitBody);
                    if (wrap)
                        m_scopes.pop_back();
                    emitted.clear();
                    if (wrap) {
                        auto wrapper = Fission::MakeShared<BlockStatementNode>();
                        wrapper->bEmitAsDoBlock = true;
                        for (auto &inner : hoistedDeclarations)
                            wrapper->body.push_back(std::move(inner));
                        wrapper->body.push_back(std::move(statement));
                        for (auto &inner : exitBody)
                            wrapper->body.push_back(std::move(inner));
                        emitted.push_back(std::move(wrapper));
                    } else {
                        emitted.push_back(std::move(statement));
                        for (auto &inner : exitBody)
                            emitted.push_back(std::move(inner));
                    }
                    ++m_changes;
        InvalidateLiveCache();
                    return true;
                }
            }
        }

        if (CountKnownControlBlock(prefix) > 0)
            return false;
        std::shared_ptr<Expression> continueCondition = thenReturns ? NegateCondition(branch->condition) : branch->condition;
        std::unordered_set<std::string> downstream;
        CollectDownstreamMentions(continueArm->body, branch->condition, downstream);
        CollectDownstreamMentions(exitArm->body, branch->condition, downstream);
        std::vector<std::shared_ptr<Statement>> transformedPrefix;
        std::vector<std::shared_ptr<Statement>> loopPrefixCopy;
        bool hoisted = false;
        if (!BuildHoistedPrefix(prefix, downstream, transformedPrefix, loopPrefixCopy, hoisted))
            return false;
        std::vector<std::shared_ptr<Statement>> continueBody = continueArm->body;
        for (auto &inner : loopPrefixCopy)
            continueBody.push_back(std::move(inner));
        std::vector<std::shared_ptr<Statement>> exitBody = exitArm->body;
        loop->condition = continueCondition;
        loop->body->body = std::move(continueBody);
        const bool wrap = hoisted;
        if (wrap)
            m_scopes.emplace_back();
        TransformBlock(transformedPrefix);
        TransformLoopBodyNormally(statement);
        TransformExpression(loop->condition);
        TransformBlock(exitBody);
        if (wrap)
            m_scopes.pop_back();
        emitted.clear();
        if (wrap) {
            auto wrapper = Fission::MakeShared<BlockStatementNode>();
            wrapper->bEmitAsDoBlock = true;
            for (auto &inner : transformedPrefix)
                wrapper->body.push_back(std::move(inner));
            wrapper->body.push_back(std::move(statement));
            for (auto &inner : exitBody)
                wrapper->body.push_back(std::move(inner));
            emitted.push_back(std::move(wrapper));
        } else {
            for (auto &inner : transformedPrefix)
                emitted.push_back(std::move(inner));
            emitted.push_back(std::move(statement));
            for (auto &inner : exitBody)
                emitted.push_back(std::move(inner));
        }
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    bool TryRotateGuardedLoop(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body || loop->body->body.empty())
            return false;
        const auto literal = AsLiteral<BooleanLiteralNode>(loop->condition);
        if (!literal || !literal->value)
            return false;
        size_t guardIndex = loop->body->body.size();
        std::shared_ptr<IfStatementNode> guard;
        for (size_t index = 0; index < loop->body->body.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(loop->body->body[index]);
            if (!branch || branch->elseBranch || !branch->thenBranch)
                continue;
            size_t lastReal = branch->thenBranch->body.size();
            while (lastReal > 0 && IsNoopStatement(branch->thenBranch->body[lastReal - 1]))
                --lastReal;
            if (lastReal != 1 || !branch->thenBranch->body[0] || branch->thenBranch->body[0]->nodeKind != ASTNodeKind::BreakStatement)
                continue;
            guardIndex = index;
            guard = branch;
            break;
        }
        if (!guard || guardIndex == loop->body->body.size())
            return false;
        std::vector<std::shared_ptr<Statement>> prefix(loop->body->body.begin(), loop->body->body.begin() + static_cast<std::ptrdiff_t>(guardIndex));
        std::vector<std::shared_ptr<Statement>> suffix(loop->body->body.begin() + static_cast<std::ptrdiff_t>(guardIndex) + 1, loop->body->body.end());
        for (const auto &inner : prefix)
            if (HasLoopJumpControl(inner))
                return false;
        for (const auto &inner : suffix)
            if (HasLoopJumpControl(inner))
                return false;
        std::unordered_set<std::string> downstream;
        CollectDownstreamMentions(suffix, guard->condition, downstream);
        std::vector<std::shared_ptr<Statement>> transformedPrefix;
        std::vector<std::shared_ptr<Statement>> prefixClones;
        bool hoisted = false;
        if (!BuildHoistedPrefix(prefix, downstream, transformedPrefix, prefixClones, hoisted))
            return false;
        const int postPrefixControls = CountKnownControlBlock(transformedPrefix) + CountKnownControlBlock(suffix) + CountKnownControlBlock(prefixClones);
        if (1 + postPrefixControls >= 3 + CountKnownControlBlock(prefix) + CountKnownControlBlock(suffix))
            return false;
        const bool wrap = hoisted;
        if (wrap)
            m_scopes.emplace_back();
        TransformBlock(transformedPrefix);
        loop->condition = NegateCondition(guard->condition);
        std::vector<std::shared_ptr<Statement>> newBody;
        newBody.reserve(suffix.size() + prefixClones.size());
        for (auto &inner : suffix)
            newBody.push_back(std::move(inner));
        for (auto &inner : prefixClones)
            newBody.push_back(std::move(inner));
        loop->body->body = std::move(newBody);
        TransformLoopBodyNormally(statement);
        if (wrap)
            m_scopes.pop_back();
        emitted.clear();
        if (wrap) {
            auto wrapper = Fission::MakeShared<BlockStatementNode>();
            wrapper->bEmitAsDoBlock = true;
            for (auto &inner : transformedPrefix)
                wrapper->body.push_back(std::move(inner));
            wrapper->body.push_back(std::move(statement));
            emitted.push_back(std::move(wrapper));
        } else {
            for (auto &inner : transformedPrefix)
                emitted.push_back(std::move(inner));
            emitted.push_back(std::move(statement));
        }
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    static bool HasDirectFunctionReturn(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::ReturnExpression:
            return true;
        case ASTNodeKind::FunctionDeclarationNode:
            return false;
        case ASTNodeKind::BlockStatement:
            return std::ranges::any_of(std::static_pointer_cast<BlockStatementNode>(statement)->body, [](const auto &inner) { return HasDirectFunctionReturn(inner); });
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            if (branch->thenBranch && std::ranges::any_of(branch->thenBranch->body, [](const auto &inner) { return HasDirectFunctionReturn(inner); }))
                return true;
            if (branch->elseBranch && std::ranges::any_of(branch->elseBranch->body, [](const auto &inner) { return HasDirectFunctionReturn(inner); }))
                return true;
            return false;
        }
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
            return false;
        default:
            return false;
        }
    }

    bool TryReplaceDispatchLoop(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body || loop->body->body.empty())
            return false;
        bool isDispatch = false;
        for (const auto &inner : loop->body->body) {
            if (const auto declaration = NodeCast<VariableDeclarationNode>(inner)) {
                if (const auto *name = NameOf(declaration->identifier); name && name->rfind("__fission_dispatch_", 0) == 0) {
                    isDispatch = true;
                    break;
                }
            }
        }
        if (!isDispatch)
            return false;
        const auto literal = AsLiteral<BooleanLiteralNode>(loop->condition);
        const bool always = literal && literal->value;
        if (!always) {
            if (HasDirectFunctionReturn(loop->body) || HasLoopJumpControl(loop->body))
                return false;
        } else if (HasLoopJumpControl(loop->body)) {
            return false;
        }
        const std::string loopName = "__fission_loop_" + std::to_string(++m_dispatchId);
        std::unordered_set<std::string> outerNames;
        for (const auto &scope : m_scopes)
            for (const auto &[name, _] : scope)
                outerNames.insert(name);
        std::unordered_set<std::string> mentioned;
        CollectMentionedStatement(loop->body, mentioned);
        if (!always)
            CollectMentionedExpression(loop->condition, mentioned);
        auto function = Fission::MakeShared<FunctionDeclarationNode>(
            loopName, 0, std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>>{}, false, loop->body, true
        );
        m_addsFunction = true;
        for (const auto &name : mentioned)
            if (outerNames.contains(name))
                function->capturedNames.insert(name);
        auto selfIdentifier = Fission::MakeShared<Identifier>(loopName);
        auto selfCall = [&]() {
            return Fission::MakeShared<CallExpressionNode>(
                Fission::MakeShared<IdentifierExpressionNode>(selfIdentifier), std::vector<std::shared_ptr<Expression>>{},
                std::vector<std::shared_ptr<Expression>>{}, false, false
            );
        };
        if (!always) {
            auto check = Fission::MakeShared<IfStatementNode>();
            check->condition = NegateCondition(loop->condition);
            check->thenBranch = Fission::MakeShared<BlockStatementNode>();
            check->thenBranch->body.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{}));
            loop->body->body.insert(loop->body->body.begin(), check);
        }
        bool replacedCheck = false;
        if (always && !loop->body->body.empty()) {
            const auto check = NodeCast<IfStatementNode>(loop->body->body.back());
            if (check && check->thenBranch && check->thenBranch->body.size() == 1) {
                const auto ret = NodeCast<ReturnStatementNode>(check->thenBranch->body.front());
                const auto id = check->condition ? NodeCast<IdentifierExpressionNode>(check->condition) : nullptr;
                if (ret && ret->returnValues.size() == 1 && id && id->identifier && id->identifier->name.rfind("__fission_returned_", 0) == 0) {
                    loop->body->body.pop_back();
                    auto trueTable = Fission::MakeShared<TableLiteralNode>();
                    trueTable->expressions.push_back(CloneExpression(ret->returnValues.front()));
                    auto falseTable = Fission::MakeShared<TableLiteralNode>();
                    falseTable->expressions.push_back(selfCall());
                    auto selection = Fission::MakeShared<BinaryExpressionNode>(
                        "or", Fission::MakeShared<BinaryExpressionNode>("and", CloneExpression(check->condition), trueTable), falseTable
                    );
                    auto selected = Fission::MakeShared<IndexExpressionNode>(selection, Fission::MakeShared<NumberLiteralNode>(1.0));
                    loop->body->body.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{selected}));
                    replacedCheck = true;
                }
            }
        }
        if (!replacedCheck)
            loop->body->body.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{selfCall()}));
        TransformFunction(*function);
        emitted.clear();
        emitted.push_back(std::move(function));
        auto call = Fission::MakeShared<CallExpressionNode>(
            Fission::MakeShared<IdentifierExpressionNode>(selfIdentifier), std::vector<std::shared_ptr<Expression>>{},
            std::vector<std::shared_ptr<Expression>>{}, false, false
        );
        if (always)
            emitted.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{call}));
        else
            emitted.push_back(Fission::MakeShared<ExpressionStatementNode>(call));
        InvalidateWrittenOuter(statement);
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    static bool HasLiteralEqualityTest(const std::vector<std::shared_ptr<Statement>> &body) {
        std::unordered_map<std::string, int> counts;
        std::function<void(const std::shared_ptr<Expression> &)> walkExpression;
        walkExpression = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                return;
            if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->op == "==") {
                const auto literal = [](const std::shared_ptr<Expression> &side) {
                    return AsLiteral<NumberLiteralNode>(side) || AsLiteral<IntegerLiteralNode>(side) || AsLiteral<StringLiteralNode>(side) ||
                           AsLiteral<BooleanLiteralNode>(side);
                };
                if (const auto *name = NameOf(binary->left); name && literal(binary->right))
                    ++counts[*name];
                else if (const auto *name = NameOf(binary->right); name && literal(binary->left))
                    ++counts[*name];
            }
            ForEachSubExpression(expression, walkExpression);
        };
        std::function<void(const std::shared_ptr<Statement> &)> walkStatement;
        walkStatement = [&](const std::shared_ptr<Statement> &statement) {
            if (!statement || statement->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                return;
            ForEachStatementExpression(statement, walkExpression);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                for (const auto &inner : nested)
                    walkStatement(inner);
            });
        };
        for (const auto &inner : body)
            walkStatement(inner);
        return std::ranges::any_of(counts, [](const auto &entry) { return entry.second >= 2; });
    }

    bool TryUnrollStateMachine(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const auto loopWhile = NodeCast<WhileStatementNode>(statement);
        const auto loopRepeat = NodeCast<RepeatStatementNode>(statement);
        if (!loopWhile)
            return false;
        const auto body = loopWhile->body;
        if (!body || body->body.empty())
            return false;
        const auto condition = loopWhile->condition;
        if (!condition)
            return false;
        const auto literalCondition = AsLiteral<BooleanLiteralNode>(condition);
        bool conditionAlways = literalCondition && literalCondition->value;
        if (!conditionAlways && NameOf(condition)) {
            const auto value = Evaluate(condition, m_scopes);
            conditionAlways = value && Truthy(*value);
        }
        if (!conditionAlways || !HasKnownConditionTest(body->body, m_scopes) || !HasLiteralEqualityTest(body->body))
            return false;
        const Scopes original = DeepCopyScopes(m_scopes);
        const bool wasEmitting = m_emitting;
        const bool wasSymbolic = m_symbolic;
        int normalControls = 0;
        {
            m_emitting = true;
            m_symbolic = false;
            std::vector<std::shared_ptr<Statement>> normal{CloneStatement(statement)};
            TransformBlock(normal);
            normalControls = CountKnownControlBlock(normal);
            m_scopes = original;
        }
        m_emitting = false;
        m_symbolic = true;
        std::vector<std::shared_ptr<Statement>> result;
        bool success = false;
        bool exited = false;
        for (size_t iteration = 0; iteration < 512; ++iteration) {
            Fission::CheckDecompileDeadline();
            if (loopWhile) {
                const auto current = Evaluate(condition, m_scopes);
                if (!current) {
                    success = false;
                    break;
                }
                if (!Truthy(*current)) {
                    success = true;
                    exited = true;
                    break;
                }
            }
            std::vector<std::shared_ptr<Statement>> clones;
            clones.reserve(body->body.size());
            for (const auto &inner : body->body)
                clones.push_back(CloneStatement(inner));
            m_scopes.emplace_back();
            std::vector<std::shared_ptr<Statement>> iterationOut;
            const auto flow = TransformUnrolledBlock(clones, iterationOut);
            m_scopes.pop_back();
            if (flow == UnrollFlow::Invalid) {
                success = false;
                break;
            }
            if (!iterationOut.empty()) {
                if (NeedsIterationScope(iterationOut)) {
                    auto scope = Fission::MakeShared<BlockStatementNode>();
                    scope->body = std::move(iterationOut);
                    scope->bEmitAsDoBlock = true;
                    result.push_back(std::move(scope));
                } else {
                    for (auto &inner : iterationOut)
                        result.push_back(std::move(inner));
                }
            }
            if (flow == UnrollFlow::Return || flow == UnrollFlow::Break) {
                success = true;
                exited = true;
                break;
            }
            if (flow == UnrollFlow::Continue)
                continue;
        }
        m_emitting = wasEmitting;
        m_symbolic = wasSymbolic;
        if (!success || !exited) {
            m_scopes = original;
            return false;
        }
        if (CountKnownControlBlock(result) >= normalControls) {
            m_scopes = original;
            return false;
        }
        if (!result.empty()) {
            if (!m_nestedCleanup && CountKnownControlBlock(result) > 0) {
                KnownLoopCleaner cleaner;
                cleaner.m_nestedCleanup = true;
                cleaner.Run(result);
            }
        }
        ++m_changes;
        InvalidateLiveCache();
        emitted = std::move(result);
        return true;
    }

    static bool IsNoopStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement || statement->nodeKind == ASTNodeKind::Comment)
            return true;
        if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement)) {
            if (!wrapped->expression || wrapped->expression->nodeKind == ASTNodeKind::NoExpression ||
                wrapped->expression->nodeKind == ASTNodeKind::Comment)
                return true;
        }
        return false;
    }

    bool TryUnrollTrailingBreak(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emitted) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body || loop->body->body.empty())
            return false;
        const auto literal = AsLiteral<BooleanLiteralNode>(loop->condition);
        if (!literal || !literal->value)
            return false;
        size_t breakIndex = loop->body->body.size();
        for (size_t index = 0; index < loop->body->body.size(); ++index)
            if (loop->body->body[index] && loop->body->body[index]->nodeKind == ASTNodeKind::BreakStatement) {
                breakIndex = index;
                break;
            }
        if (breakIndex == loop->body->body.size())
            return false;
        for (size_t index = 0; index < breakIndex; ++index)
            if (HasOwnLoopControl(loop->body->body[index]))
                return false;
        auto moved = std::move(loop->body->body);
        moved.resize(breakIndex);
        m_scopes.emplace_back();
        TransformBlock(moved);
        m_scopes.pop_back();
        if (NeedsIterationScope(moved)) {
            auto scope = Fission::MakeShared<BlockStatementNode>();
            scope->body = std::move(moved);
            scope->bEmitAsDoBlock = true;
            emitted.push_back(std::move(scope));
        } else {
            for (auto &inner : moved)
                emitted.push_back(std::move(inner));
        }
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    bool NextOverwritesVariable(const std::vector<std::shared_ptr<Statement>> &body, const Statement *statement, const std::string &name) const {
        for (size_t index = 0; index < body.size(); ++index) {
            if (body[index].get() == statement) {
                for (size_t next = index + 1; next < body.size(); ++next) {
                    if (IsNoopStatement(body[next]))
                        continue;
                    if (const auto assignment = NodeCast<AssignmentStatementNode>(body[next])) {
                        const auto *target = NameOf(assignment->left);
                        if (!target || *target != name)
                            return false;
                        std::unordered_set<std::string> mentioned;
                        CollectMentionedExpression(assignment->right, mentioned);
                        for (const auto &extra : assignment->extraRight)
                            CollectMentionedExpression(extra, mentioned);
                        return !mentioned.contains(name);
                    }
                    return false;
                }
                return false;
            }
            std::vector<std::shared_ptr<Statement>> nested;
            bool found = false;
            ForEachChildBlock(body[index], [&](const std::vector<std::shared_ptr<Statement>> &children) {
                if (!found && NextOverwritesVariable(children, statement, name))
                    found = true;
            });
            if (found)
                return true;
        }
        return false;
    }

    bool NextOverwritesVariable(const Statement *statement, const std::string &name) const {
        if (!m_functionRoot)
            return false;
        return NextOverwritesVariable(*m_functionRoot, statement, name);
    }

    static bool IsConstantTableExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (AsLiteral<NumberLiteralNode>(expression) || AsLiteral<IntegerLiteralNode>(expression) || AsLiteral<StringLiteralNode>(expression) ||
            AsLiteral<BooleanLiteralNode>(expression) || AsLiteral<NilLiteralNode>(expression))
            return true;
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            for (const auto &entry : table->expressions) {
                if (!entry)
                    return false;
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    const bool keyConstant = FieldKey(pair->left).has_value() || AsLiteral<NumberLiteralNode>(pair->left) ||
                                             AsLiteral<IntegerLiteralNode>(pair->left) || (pair->nodeKind == ASTNodeKind::TableBinaryExpression && IsConstantTableExpression(pair->left));
                    if (!keyConstant || !IsConstantTableExpression(pair->right))
                        return false;
                    continue;
                }
                if (!IsConstantTableExpression(entry))
                    return false;
            }
            return true;
        }
        return false;
    }

    static std::shared_ptr<Expression> FindConstantTableReplay(const std::shared_ptr<Statement> &statement, const std::string &name) {
        const auto loop = NodeCast<WhileStatementNode>(statement);
        if (!loop || !loop->body)
            return nullptr;
        for (auto it = loop->body->body.rbegin(); it != loop->body->body.rend(); ++it) {
            const auto assignment = NodeCast<AssignmentStatementNode>(*it);
            if (!assignment)
                continue;
            const auto *target = NameOf(assignment->left);
            if (!target || *target != name || !assignment->extraLeft.empty() || !assignment->extraRight.empty())
                continue;
            return IsConstantTableExpression(assignment->right) ? assignment->right : nullptr;
        }
        return nullptr;
    }

    static bool HasNestedControlStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::IfStatement:
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
        case ASTNodeKind::FunctionDeclarationNode:
            return true;
        case ASTNodeKind::BlockStatement:
            return std::ranges::any_of(std::static_pointer_cast<BlockStatementNode>(statement)->body, [](const auto &inner) { return HasNestedControlStatement(inner); });
        default:
            return false;
        }
    }

    bool TryRemoveLoop(const std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &emissions) {
        const bool isWhile = statement->nodeKind == ASTNodeKind::WhileStatement;
        const bool isRepeat = statement->nodeKind == ASTNodeKind::RepeatStatement;
        const bool isFor = statement->nodeKind == ASTNodeKind::ForNumeric;
        if (!isWhile && !isRepeat && !isFor)
            return false;
        const std::vector<std::shared_ptr<Statement>> *body = nullptr;
        if (isWhile) {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            if (const auto condition = Evaluate(loop->condition, m_scopes); condition && !Truthy(*condition))
                return true;
            if (!loop->body)
                return false;
            body = &loop->body->body;
        } else if (isRepeat) {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            if (!loop->body)
                return false;
            body = &loop->body->body;
        } else {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            if (!loop->lpLoopBody)
                return false;
            const auto start = Evaluate(loop->startVariable, m_scopes);
            const auto limit = Evaluate(loop->maxIncreased, m_scopes);
            const auto step = loop->increaseBy ? Evaluate(loop->increaseBy, m_scopes) : std::optional<Value>{Value{1.0}};
            if (start && limit && step) {
                const auto a = Number(*start), b = Number(*limit), c = Number(*step);
                if (a && b && c && *c != 0 && ((*c > 0 && *a > *b) || (*c < 0 && *a < *b)))
                    return true;
            }
            body = &loop->lpLoopBody->body;
        }
        if (!body || !m_functionRoot)
            return false;
        for (const auto &inner : *body)
            if (HasNestedControlStatement(inner))
                return false;
        // Outer locals the loop assigns must not be read after the loop.
        std::unordered_set<std::string> writes;
        for (const auto &inner : *body)
            CollectWritesStatement(inner, writes, nullptr);
        std::unordered_set<std::string> locals;
        CollectLocalDeclarations(*body, locals);
        struct OuterWrite {
            const std::string *name = nullptr;
            size_t depth = 0;
            const Slot *slot = nullptr;
        };
        std::vector<OuterWrite> outerWrites;
        outerWrites.reserve(writes.size());
        for (const auto &name : writes) {
            if (locals.contains(name))
                continue;
            bool foundOuter = false;
            for (size_t depth = m_scopes.size(); depth-- > 0;) {
                const auto found = m_scopes[depth].find(name);
                if (found == m_scopes[depth].end())
                    continue;
                if (!found->second.binding)
                    return false;
                outerWrites.push_back({&name, depth, &found->second});
                foundOuter = true;
                break;
            }
            if (!foundOuter)
                return false; // a global store or a value outside the tracked scopes
        }
        const LiveSet *liveAfter = nullptr;
        bool hasDeadOuterWrite = false;
        if (!outerWrites.empty()) {
            liveAfter = &LiveAfterFor(statement.get());
            for (const auto &outer : outerWrites)
                if (outer.slot->binding && !liveAfter->contains(outer.slot->binding) && !m_captured.contains(*outer.name))
                    hasDeadOuterWrite = true;
        }
        Scopes sim = DeepCopyScopes(m_scopes);
        m_budget = 2048;
        m_changes = 0;
        const std::vector<std::shared_ptr<Statement>> single{statement};
        if (SimulateStatements(single, sim, sim.size()) != Flow::Next)
            return false;
        // Preserve live scalar results the loop computed before dropping it.
        emissions.clear();
        for (const auto &outer : outerWrites) {
            const auto &name = *outer.name;
            const auto &oldSlot = *outer.slot;
            const bool captured = m_captured.contains(name);
            if (!oldSlot.binding || (!liveAfter->contains(oldSlot.binding) && !captured))
                continue;
            const auto newIt = sim[outer.depth].find(name);
            if (newIt == sim[outer.depth].end() || !newIt->second.value)
                return false;
            if (Table(*newIt->second.value)) {
                if (captured && NextOverwritesVariable(statement.get(), name))
                    continue;
                if (const auto replay = FindConstantTableReplay(statement, name); replay && oldSlot.id) {
                    emissions.push_back(Fission::MakeShared<AssignmentStatementNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(oldSlot.id), CloneExpression(replay)
                    ));
                    continue;
                }
                return false;
            }
            if (SameValue(oldSlot.value, newIt->second.value))
                continue;
            if (!captured && !hasDeadOuterWrite && !m_allowLiveLoopFold)
                return false;
            if (!oldSlot.id)
                return false;
            emissions.push_back(Fission::MakeShared<AssignmentStatementNode>(
                Fission::MakeShared<IdentifierExpressionNode>(oldSlot.id), LiteralValue(*newIt->second.value)
            ));
        }
        m_scopes = std::move(sim);
        ++m_changes;
        InvalidateLiveCache();
        return true;
    }

    void TransformFunction(FunctionDeclarationNode &function) {
        const auto *savedRoot = m_functionRoot;
        Scopes savedScopes = std::move(m_scopes);
        const bool savedLiveFold = m_allowLiveLoopFold;
        m_allowLiveLoopFold = function.functionName.empty() || function.bAnonymousInSource || function.bAnonymousInline;
        m_scopes.clear();
        m_scopes.emplace_back();
        if (function.lpFunctionBody) {
            std::unordered_set<std::string> argumentNames;
            for (const auto &[_, argument] : function.argumentsNames)
                if (argument)
                    if (const auto *name = NameOf(argument->argumentName))
                        argumentNames.insert(*name);
            struct CaptureUse {
                std::shared_ptr<Identifier> identifier;
                const void *binding = nullptr;
            };
            boost::unordered_flat_map<std::string_view, CaptureUse> uses;
            for (const auto &captured : function.capturedNames)
                if (!argumentNames.contains(captured))
                    uses.try_emplace(captured);
            size_t unbound = uses.size();
            std::function<void(const std::shared_ptr<Statement> &)> scanStatement;
            std::function<void(const std::shared_ptr<Expression> &)> scanExpression;
            scanExpression = [&](const std::shared_ptr<Expression> &expression) {
                if (!expression || unbound == 0)
                    return;
                if (const auto id = NodeCast<IdentifierExpressionNode>(expression); id && id->identifier) {
                    if (const auto use = uses.find(id->identifier->name); use != uses.end()) {
                        if (!use->second.binding) {
                            use->second.identifier = id->identifier;
                            if (const auto found = m_exprBind.find(expression.get()); found != m_exprBind.end() && found->second) {
                                use->second.binding = found->second;
                                --unbound;
                            }
                        }
                        return;
                    }
                }
                if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                    return;
                ForEachSubExpression(expression, scanExpression);
            };
            scanStatement = [&](const std::shared_ptr<Statement> &inner) {
                if (!inner || unbound == 0)
                    return;
                if (inner->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                    return;
                ForEachStatementExpression(inner, scanExpression);
                ForEachChildBlock(inner, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                    for (const auto &child : nested)
                        scanStatement(child);
                });
            };
            for (const auto &inner : function.lpFunctionBody->body)
                scanStatement(inner);
            for (const auto &captured : function.capturedNames) {
                if (argumentNames.contains(captured) || m_scopes.back().contains(captured))
                    continue;
                const auto &use = uses.find(captured)->second;
                m_scopes.back()[captured] = Slot{std::nullopt, use.identifier, use.binding};
            }
        }
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument) {
                if (const auto *name = NameOf(argument->argumentName))
                    m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(argument->argumentName), argument.get()};
            }
        if (function.lpFunctionBody) {
            m_functionRoot = &function.lpFunctionBody->body;
            TransformBlock(function.lpFunctionBody->body);
        }
        m_scopes = std::move(savedScopes);
        m_functionRoot = savedRoot;
        m_allowLiveLoopFold = savedLiveFold;
    }

    void TransformExpression(std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            TransformFunction(*std::static_pointer_cast<FunctionDeclarationNode>(expression));
            return;
        }
        if (expression->nodeKind == ASTNodeKind::CallExpression || expression->nodeKind == ASTNodeKind::MethodCallExpression) {
            const auto call = NodeCast<CallExpressionNode>(expression);
            const auto method = NodeCast<NameCallExpressionNode>(expression);
            auto &rets = call ? call->rets : method->rets;
            (void)rets;
            if (call) {
                TransformExpression(call->callee);
                for (auto &argument : call->arguments)
                    TransformExpression(argument);
                for (auto &ret : call->rets)
                    if (ret && !NameOf(ret))
                        TransformExpression(ret);
            } else {
                TransformExpression(method->calledOn);
                for (auto &argument : method->arguments)
                    TransformExpression(argument);
                for (auto &ret : method->rets)
                    if (ret && !NameOf(ret))
                        TransformExpression(ret);
            }
            InvalidateTables(m_scopes);
            for (auto &scope : m_scopes)
                for (auto &[name, slot] : scope)
                    if (m_captured.contains(name))
                        slot.value.reset();
            return;
        }
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            for (auto &entry : table->expressions) {
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                        TransformExpression(pair->left);
                    TransformExpression(pair->right);
                    continue;
                }
                TransformExpression(entry);
            }
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            TransformExpression(const_cast<std::shared_ptr<Expression> &>(child));
        });
    }

    void ApplyAssignment(Scopes &scopes, const std::shared_ptr<Expression> &left, const std::shared_ptr<Expression> &right, size_t outerDepth) {
        const auto value = Evaluate(right, scopes);
        if (value) {
            if (!AssignTo(scopes, left, *value, outerDepth).ok)
                InvalidateUnknownTarget(scopes, left);
        } else {
            InvalidateUnknownTarget(scopes, left);
        }
    }

    void InvalidateWrittenOuter(const std::shared_ptr<Statement> &statement) {
        std::unordered_set<std::string> writes;
        CollectWritesStatement(statement, writes, nullptr);
        std::unordered_set<std::string> locals;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { CollectLocalDeclarations(nested, locals); });
        if (const auto loop = NodeCast<ForNumericNode>(statement))
            if (const auto *name = NameOf(loop->loopVariable))
                locals.insert(*name);
        if (const auto loop = NodeCast<ForGeneralNode>(statement))
            for (const auto &variable : loop->loopVariables)
                if (const auto *name = NameOf(variable))
                    locals.insert(*name);
        for (const auto &name : writes) {
            if (locals.contains(name))
                continue;
            for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope) {
                const auto found = scope->find(name);
                if (found != scope->end()) {
                    found->second.value.reset();
                    break;
                }
            }
        }
        for (auto &scope : m_scopes)
            for (auto &[name, slot] : scope)
                if (m_captured.contains(name))
                    slot.value.reset();
    }

    void TransformLoopBodyNormally(const std::shared_ptr<Statement> &statement) {
        const Scopes saved = DeepCopyScopes(m_scopes);
        std::shared_ptr<BlockStatementNode> body;
        if (const auto loop = NodeCast<WhileStatementNode>(statement))
            body = loop->body;
        else if (const auto loop = NodeCast<RepeatStatementNode>(statement))
            body = loop->body;
        else if (const auto loop = NodeCast<ForNumericNode>(statement))
            body = loop->lpLoopBody;
        else if (const auto loop = NodeCast<ForGeneralNode>(statement))
            body = loop->body;
        if (!body)
            return;
        // A loop body sees the values the loop carries, not the entry constant it read once.
        InvalidateWrittenOuter(statement);
        m_scopes.emplace_back();
        if (const auto loop = NodeCast<ForNumericNode>(statement)) {
            if (const auto *name = NameOf(loop->loopVariable))
                m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(loop->loopVariable), loop->loopVariable.get()};
            TransformExpression(loop->startVariable);
            TransformExpression(loop->maxIncreased);
            TransformExpression(loop->increaseBy);
        } else if (const auto loop = NodeCast<ForGeneralNode>(statement)) {
            TransformExpression(loop->generator);
            for (const auto &variable : loop->loopVariables)
                if (const auto *name = NameOf(variable))
                    m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(variable), variable.get()};
        } else if (const auto loop = NodeCast<WhileStatementNode>(statement)) {
            TransformExpression(loop->condition);
        } else if (const auto loop = NodeCast<RepeatStatementNode>(statement)) {
            // condition sees body locals, handled after body below
        }
        TransformBlock(body->body);
        if (const auto loop = NodeCast<RepeatStatementNode>(statement))
            TransformExpression(loop->condition);
        m_scopes.pop_back();
        m_scopes = saved;
        InvalidateWrittenOuter(statement);
    }

    void MergeBranches(const Scopes &before, const Scopes &thenState, const Scopes &elseState) {
        static const std::optional<Value> kUnknown;
        Scopes merged;
        merged.reserve(before.size());
        for (size_t depth = 0; depth < before.size(); ++depth) {
            auto &scope = merged.emplace_back();
            for (const auto &[name, slot] : before[depth]) {
                const auto findIn = [&](const Scopes &where) -> const std::optional<Value> & {
                    if (depth < where.size()) {
                        const auto found = where[depth].find(name);
                        if (found != where[depth].end())
                            return found->second.value;
                    }
                    return kUnknown;
                };
                const auto &l = findIn(thenState);
                const auto &r = findIn(elseState);
                scope.emplace(name, Slot{SameValue(l, r) ? l : std::nullopt, slot.id, slot.binding});
            }
        }
        m_scopes = std::move(merged);
    }

    void TransformBlock(std::vector<std::shared_ptr<Statement>> &body) {
        std::vector<std::shared_ptr<Statement>> out;
        out.reserve(body.size());
        for (auto &original : body) {
            Fission::CheckDecompileDeadline();
            if (!original)
                continue;
            auto statement = original;
            if (statement->nodeKind == ASTNodeKind::WhileStatement || statement->nodeKind == ASTNodeKind::RepeatStatement ||
                statement->nodeKind == ASTNodeKind::ForNumeric || statement->nodeKind == ASTNodeKind::ForGeneral) {
                if (!m_emitting) {
                    std::vector<std::shared_ptr<Statement>> folded;
                    if (!m_symbolic && TryReplaceDispatchLoop(statement, folded)) {
                        for (auto &inner : folded)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (!m_symbolic && m_allowLoopFolding && TryRemoveLoop(statement, folded)) {
                        for (auto &inner : folded)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    std::vector<std::shared_ptr<Statement>> unrolled;
                    if (TryUnrollOnce(statement, unrolled)) {
                        for (auto &inner : unrolled)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (TryUnrollTrailingBreak(statement, unrolled)) {
                        for (auto &inner : unrolled)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (TryConvertReturningLoop(statement, unrolled)) {
                        for (auto &inner : unrolled)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (TryRotateGuardedLoop(statement, unrolled)) {
                        for (auto &inner : unrolled)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (TryUnrollStateMachine(statement, unrolled)) {
                        for (auto &inner : unrolled)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (TryReplaceStateMachine(statement, unrolled)) {
                        for (auto &inner : unrolled)
                            out.push_back(std::move(inner));
                        continue;
                    }
                    if (statement->nodeKind == ASTNodeKind::WhileStatement) {
                        std::vector<std::shared_ptr<Statement>> after;
                        if (NormalizeBreakGuard(statement, after)) {
                            std::vector<std::shared_ptr<Statement>> folded;
                            if (m_allowLoopFolding && TryRemoveLoop(statement, folded)) {
                                for (auto &inner : folded)
                                    out.push_back(std::move(inner));
                                for (auto &post : after)
                                    TransformStatement(post, out);
                                continue;
                            }
                            TransformLoopBodyNormally(statement);
                            out.push_back(std::move(statement));
                            for (auto &post : after)
                                TransformStatement(post, out);
                            continue;
                        }
                    }
                }
                TransformLoopBodyNormally(statement);
                if (statement->nodeKind == ASTNodeKind::WhileStatement) {
                    const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
                    const auto condition = Evaluate(loop->condition, m_scopes);
                    size_t last = loop->body ? loop->body->body.size() : 0;
                    while (last > 0 && IsNoopStatement(loop->body->body[last - 1]))
                        --last;
                    if (condition && Truthy(*condition) && last > 0 && loop->body->body[last - 1] &&
                        loop->body->body[last - 1]->nodeKind == ASTNodeKind::ReturnExpression && !HasLoopJumpControl(loop->body)) {
                        auto wrapper = Fission::MakeShared<BlockStatementNode>();
                        wrapper->bEmitAsDoBlock = true;
                        wrapper->body = std::move(loop->body->body);
                        out.push_back(std::move(wrapper));
                        ++m_changes;
        InvalidateLiveCache();
                        continue;
                    }
                }
                out.push_back(std::move(statement));
                continue;
            }
            TransformStatement(statement, out);
        }
        body = std::move(out);
    }

    void TransformStatement(std::shared_ptr<Statement> &statement, std::vector<std::shared_ptr<Statement>> &out) {
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            TransformExpression(declaration->value);
            for (auto &extra : declaration->extraValues)
                TransformExpression(extra);
            if (declaration->extraIdentifiers.empty()) {
                if (const auto *name = NameOf(declaration->identifier)) {
                    std::optional<Value> value;
                    if (declaration->value) {
                        if (const auto evaluated = Evaluate(declaration->value, m_scopes))
                            value = *evaluated;
                    } else
                        value = Value{std::monostate{}};
                    m_scopes.back()[*name] = Slot{std::move(value), IdentifierOf(declaration->identifier), declaration.get()};
                }
            } else {
                for (const auto &extra : declaration->extraIdentifiers)
                    if (const auto *name = NameOf(extra))
                        m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(extra), extra.get()};
            }
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            TransformExpression(assignment->right);
            for (auto &extra : assignment->extraRight)
                TransformExpression(extra);
            if (assignment->extraLeft.empty() && assignment->extraRight.empty()) {
                ApplyAssignment(m_scopes, assignment->left, assignment->right, 0);
            } else {
                InvalidateUnknownTarget(m_scopes, assignment->left);
                for (const auto &extra : assignment->extraLeft)
                    InvalidateUnknownTarget(m_scopes, extra);
            }
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            TransformExpression(compound->right);
            if (const auto left = Evaluate(compound->left, m_scopes); left) {
                if (const auto right = Evaluate(compound->right, m_scopes); right) {
                    if (const auto combined = Evaluate(Fission::MakeShared<BinaryExpressionNode>(compound->op, compound->left, compound->right), m_scopes);
                        combined && AssignTo(m_scopes, compound->left, *combined, 0).ok) {
                        out.push_back(std::move(statement));
                        return;
                    }
                }
            }
            InvalidateUnknownTarget(m_scopes, compound->left);
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
            TransformExpression(expression->expression);
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression)) {
                if (call->bIsLocalDeclaration) {
                    for (const auto &ret : call->rets)
                        if (const auto *name = NameOf(ret))
                            m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(ret), ret.get()};
                } else {
                    for (const auto &ret : call->rets)
                        InvalidateUnknownTarget(m_scopes, ret);
                }
            } else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression)) {
                if (method->bIsLocalDeclaration) {
                    for (const auto &ret : method->rets)
                        if (const auto *name = NameOf(ret))
                            m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(ret), ret.get()};
                } else {
                    for (const auto &ret : method->rets)
                        InvalidateUnknownTarget(m_scopes, ret);
                }
            }
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            TransformExpression(branch->condition);
            if (const auto condition = Evaluate(branch->condition, m_scopes)) {
                ++m_changes;
        InvalidateLiveCache();
                const auto &arm = Truthy(*condition) ? branch->thenBranch : branch->elseBranch;
                if (const auto block = arm) {
                    m_scopes.emplace_back();
                    TransformBlock(block->body);
                    m_scopes.pop_back();
                    if (!block->body.empty()) {
                        auto wrapped = Fission::MakeShared<BlockStatementNode>();
                        wrapped->body = std::move(block->body);
                        wrapped->bEmitAsDoBlock = true;
                        out.push_back(std::move(wrapped));
                    }
                }
                return;
            }
            if (!branch->thenBranch && !branch->elseBranch) {
                const Scopes snapshot = DeepCopyScopes(m_scopes);
                MergeBranches(m_scopes, snapshot, snapshot);
                out.push_back(std::move(statement));
                return;
            }
            const auto original = KnownValues(m_scopes);
            std::vector<KnownValue> thenValues;
            if (branch->thenBranch) {
                SeedKnownValues(m_scopes, original);
                m_scopes.emplace_back();
                TransformBlock(branch->thenBranch->body);
                m_scopes.pop_back();
                if (branch->elseBranch)
                    thenValues = TakeKnownValues(m_scopes);
            }
            if (branch->elseBranch) {
                SeedKnownValues(m_scopes, original);
                m_scopes.emplace_back();
                TransformBlock(branch->elseBranch->body);
                m_scopes.pop_back();
                MergeKnownValues(m_scopes, branch->thenBranch ? thenValues : original, true);
            } else {
                MergeKnownValues(m_scopes, original, false);
            }
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            TransformExpression(loop->generator);
            const Scopes saved = DeepCopyScopes(m_scopes);
            InvalidateWrittenOuter(statement);
            m_scopes.emplace_back();
            for (const auto &variable : loop->loopVariables)
                if (const auto *name = NameOf(variable))
                    m_scopes.back()[*name] = Slot{std::nullopt, IdentifierOf(variable), variable.get()};
            if (loop->body)
                TransformBlock(loop->body->body);
            m_scopes.pop_back();
            m_scopes = saved;
            InvalidateWrittenOuter(statement);
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            m_scopes.emplace_back();
            TransformBlock(block->body);
            m_scopes.pop_back();
            if (!block->body.empty())
                out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->bIsLocalDeclaration)
                m_scopes.back()[function->functionName] = Slot{std::nullopt, nullptr, function.get()};
            TransformFunction(*function);
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            for (auto &value : ret->returnValues)
                TransformExpression(value);
            out.push_back(std::move(statement));
            return;
        }
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
        case ASTNodeKind::Comment:
            out.push_back(std::move(statement));
            return;
        default: {
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                TransformExpression(const_cast<std::shared_ptr<Expression> &>(expression));
            });
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) {
                m_scopes.emplace_back();
                TransformBlock(nested);
                m_scopes.pop_back();
            });
            out.push_back(std::move(statement));
            return;
        }
        }
    }
};
