//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>

namespace Fission {

// Whether the last place of a list takes every value the expression gives, not one.
inline bool IsMultiValue(const std::shared_ptr<Expression> &expression) {
    if (const auto *call = NodeAs<CallExpressionNode>(expression))
        return !call->bAdjustToOne && !call->bReturnsOne;
    if (const auto *call = NodeAs<NameCallExpressionNode>(expression))
        return !call->bAdjustToOne;
    const auto *varArgs = NodeAs<VarArgExpression>(expression);
    return varArgs && !varArgs->bAdjustToOne;
}

// The expression, or a copy in parentheses where it could give more than one value.
inline std::shared_ptr<Expression> AdjustedToOne(const std::shared_ptr<Expression> &expression) {
    const auto adjusted = [&]<typename Node>(const Node &node) -> std::shared_ptr<Expression> {
        auto copy = MakeShared<Node>(node);
        copy->bAdjustToOne = true;
        return copy;
    };
    if (!IsMultiValue(expression))
        return expression;
    if (const auto *call = NodeAs<CallExpressionNode>(expression))
        return adjusted(*call);
    if (const auto *call = NodeAs<NameCallExpressionNode>(expression))
        return adjusted(*call);
    return adjusted(*NodeAs<VarArgExpression>(expression));
}

// What `local x = f()` stores: the call, without the names it declares. Any other expression is its own value.
inline std::shared_ptr<Expression> WithoutResults(const std::shared_ptr<Expression> &expression) {
    const auto bare = [&]<typename Node>(const Node &call) -> std::shared_ptr<Expression> {
        if (call.rets.empty())
            return expression;
        auto copy = MakeShared<Node>(call);
        copy->rets.clear();
        copy->retTypes.clear();
        copy->bIsLocalDeclaration = false;
        copy->bConst = false;
        copy->inlineCall = true;
        return copy;
    };
    if (const auto *call = NodeAs<CallExpressionNode>(expression))
        return bare(*call);
    if (const auto *call = NodeAs<NameCallExpressionNode>(expression))
        return bare(*call);
    return expression;
}

// All that running a piece of the program may do; what is not set here, it never does.
struct Effects {
    // variables, by their ids in the ScopeMap, sorted
    std::vector<uint32_t> reads, writes;
    // variables it brings into being, and those named inside the closures it makes
    std::vector<uint32_t> declares, captures;
    // variables it reads that a closure made later on may change
    std::vector<uint32_t> unshared;
    // touches a name the map does not know
    bool readsUnknown = false, writesUnknown = false;
    // a variable code elsewhere can change, or can see
    bool readsShared = false, writesShared = false;
    bool readsGlobals = false, writesGlobals = false;
    bool readsTables = false, writesTables = false;
    // runs code it does not show: a call, or an operation that may reach a metamethod
    bool calls = false;
    // may end in an error, or never end
    bool raises = false;
    // may go on elsewhere than after it
    bool leaves = false;
    // makes a new table or closure each time
    bool creates = false;

    // Whether it can be left out, or done and its value not used, without anyone knowing.
    [[nodiscard]] bool Unnoticed() const {
        return !calls && !raises && !leaves && writes.empty() && declares.empty() && !writesUnknown && !writesShared && !writesGlobals && !writesTables;
    }
    // Whether doing it twice in a row is doing it once.
    [[nodiscard]] bool Repeatable() const { return Unnoticed() && !creates; }

    static Effects Anything() {
        Effects effects;
        effects.readsUnknown = effects.writesUnknown = effects.readsShared = effects.writesShared = true;
        effects.readsGlobals = effects.writesGlobals = effects.readsTables = effects.writesTables = true;
        effects.calls = effects.raises = effects.leaves = effects.creates = true;
        return effects;
    }
};

// Whether two pieces that run one right after the other do the same in either order.
inline bool MaySwap(const Effects &a, const Effects &b) {
    const auto meet = [](const std::vector<uint32_t> &one, const std::vector<uint32_t> &other) {
        for (auto left = one.begin(), right = other.begin(); left != one.end() && right != other.end();) {
            if (*left == *right)
                return true;
            if (*left < *right)
                ++left;
            else
                ++right;
        }
        return false;
    };
    const auto blocks = [&](const Effects &one, const Effects &other) {
        if (one.leaves && !other.Unnoticed())
            return true;
        const bool otherSeen = other.writesShared || other.writesGlobals || other.writesTables || other.writesUnknown;
        if (one.raises && (other.raises || otherSeen))
            return true;
        if (one.calls && (otherSeen || other.calls || other.readsShared || other.readsGlobals || other.readsTables || other.readsUnknown))
            return true;
        if ((one.writesGlobals && (other.readsGlobals || other.writesGlobals)) || (one.writesTables && (other.readsTables || other.writesTables)))
            return true;
        if (one.writesUnknown && (other.readsUnknown || other.writesUnknown || !other.reads.empty() || !other.writes.empty() || !other.captures.empty()))
            return true;
        if (one.readsUnknown && !other.writes.empty())
            return true;
        return meet(one.writes, other.reads) || meet(one.writes, other.writes) || meet(one.declares, other.captures) || meet(one.unshared, other.captures);
    };
    return !blocks(a, b) && !blocks(b, a);
}

// The effects of code in one function of a program, and the order Luau runs it in. As stale as the map it reads.
class EffectModel {
  public:
    enum class Type : uint8_t { Unknown, Nil, Boolean, Number, Integer, String, Vector, Table, Function };

    // `function`: whose code this is about, an index into map.Functions()
    explicit EffectModel(const ScopeMap &map, uint32_t function = 0) : m_map(map), m_function(function) {}

    [[nodiscard]] Effects OfExpression(const std::shared_ptr<Expression> &expression) const {
        Effects effects;
        Add(expression, effects);
        return Sorted(std::move(effects));
    }

    [[nodiscard]] Effects OfStatement(const std::shared_ptr<Statement> &statement) const {
        Effects effects;
        AddStatement(statement, 0, effects);
        return Sorted(std::move(effects));
    }

    [[nodiscard]] Effects OfStatements(std::span<const std::shared_ptr<Statement>> statements) const {
        Effects effects;
        for (const auto &statement : statements)
            AddStatement(statement, 0, effects);
        return Sorted(std::move(effects));
    }

    // The type every evaluation gives, if it gives a value at all. Table only for one with no metatable.
    [[nodiscard]] Type TypeOf(const std::shared_ptr<Expression> &expression) const {
        uint32_t fuel = 64;
        return TypeOf(expression, fuel);
    }

    // A variable of the function's own: held in a register, not reached through an upvalue.
    [[nodiscard]] bool IsRegisterLocal(const std::shared_ptr<Expression> &expression) const {
        const uint32_t binding = m_map.Of(expression);
        return binding != ScopeMap::kNone && m_map.Bindings()[binding].function == m_function;
    }

    struct Arrival {
        // what has run by the time the value is taken
        Effects before;
        // the statement may never take it
        bool conditional = false;
    };

    // What `statement` runs before it takes the value of `slot`, one of its expressions. `bare`: the value is to come from a
    // register local, which an operation reads in place once its other operands have run. None where the slot runs more than once,
    // in a nested block, or in an order not known.
    [[nodiscard]] std::optional<Arrival> Before(const std::shared_ptr<Statement> &statement, const Expression *slot, bool bare = false) const {
        if (const auto *occurrence = m_map.Find(slot); occurrence && occurrence->access != ScopeMap::Access::Read)
            return std::nullopt;
        const auto operands = OperandsOf(statement);
        for (size_t index = 0; index < operands.size(); ++index) {
            std::vector<const std::shared_ptr<Expression> *> path;
            if (!FindPath(operands[index].expression, slot, path))
                continue;
            Arrival arrival;
            // the variables of `a, b = x, y` may be written as their values come
            if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement); assignment && !assignment->extraLeft.empty())
                for (const auto &operand : operands)
                    if (operand.target && operand.expression->nodeKind == ASTNodeKind::IdentifierExpression)
                        AddName(operand.expression.get(), true, arrival.before);
            AddPreceding(operands, index, bare && ReadLate(operands[index], path.size()), arrival.before);
            for (size_t level = 0; level + 1 < path.size(); ++level) {
                const auto inner = OperandsOf(*path[level], path[level + 1]->get(), arrival.conditional);
                const auto child = std::ranges::find(inner, *path[level + 1], &Operand::expression);
                if (child == inner.end())
                    return std::nullopt;
                AddPreceding(inner, static_cast<size_t>(child - inner.begin()), bare && ReadLate(*child, path.size() - level - 1), arrival.before);
            }
            arrival.before = Sorted(std::move(arrival.before));
            return arrival;
        }
        return std::nullopt;
    }

    // Whether `value`, now computed just before `between`, may be computed instead where `consumer` reads `slot`. `between` and the
    // consumer follow in one block. In the last place of a list, put AdjustedToOne(value).
    [[nodiscard]] bool CanMoveInto(
        const std::shared_ptr<Expression> &value, std::span<const std::shared_ptr<Statement>> between, const std::shared_ptr<Statement> &consumer,
        const std::shared_ptr<Expression> &slot
    ) const {
        const auto *place = m_map.Find(slot.get());
        if (!place || !m_map.MeansTheSameAt(value, place->at))
            return false;
        const auto moved = OfExpression(value);
        for (const auto &statement : between)
            if (!MaySwap(moved, OfStatement(statement)))
                return false;
        const auto arrival = Before(consumer, slot.get(), IsRegisterLocal(value));
        return arrival && (!arrival->conditional || moved.Unnoticed()) && MaySwap(moved, arrival->before);
    }

  private:
    // how an operation takes an operand that is a bare local: copied in its turn, in place when the operation runs, or either
    enum class Reading : uint8_t { Copied, InPlace, Either };
    struct Operand {
        std::shared_ptr<Expression> expression;
        Reading reading = Reading::Copied;
        // stored to last: only what finds the place runs in its turn
        bool target = false;
    };

    const ScopeMap &m_map;
    uint32_t m_function;
    // per function, the variables it takes from outside, and whether it names one unknown
    mutable boost::unordered_flat_map<uint32_t, std::pair<std::vector<uint32_t>, bool>> m_captures;

    static Effects Sorted(Effects effects) {
        for (auto *ids : {&effects.reads, &effects.writes, &effects.declares, &effects.captures, &effects.unshared}) {
            std::ranges::sort(*ids);
            ids->erase(std::unique(ids->begin(), ids->end()), ids->end());
        }
        return effects;
    }

    static void RunsCode(Effects &effects) { effects.calls = effects.raises = true; }

    static bool IsArithmetic(const std::string &op) {
        return op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^";
    }

    static bool IsComparison(const std::string &op) { return op == "==" || op == "~=" || op == "<" || op == "<=" || op == ">" || op == ">="; }

    // whether the operator neither raises nor runs a metamethod on such operands
    static bool IsPlain(const std::string &op, Type left, Type right) {
        const auto text = [](Type type) { return type == Type::Number || type == Type::String; };
        if (op == "and" || op == "or")
            return true;
        if (op == "==" || op == "~=")
            return left != Type::Unknown || right != Type::Unknown;
        if (op == "..")
            return text(left) && text(right);
        if (IsComparison(op))
            return left == right && text(left);
        return IsArithmetic(op) && left == right && (left == Type::Number || (left == Type::Vector && op != "%" && op != "^"));
    }

    [[nodiscard]] Type TypeOf(const std::shared_ptr<Expression> &expression, uint32_t &fuel) const {
        if (!expression || fuel == 0)
            return Type::Unknown;
        --fuel;
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue:
            switch (expression->literalKind) {
            case LiteralNodeKind::Nil:
                return Type::Nil;
            case LiteralNodeKind::Boolean:
                return Type::Boolean;
            case LiteralNodeKind::Number:
                return Type::Number;
            case LiteralNodeKind::Integer:
                return Type::Integer;
            case LiteralNodeKind::String:
                return Type::String;
            case LiteralNodeKind::Table:
                return Type::Table;
            case LiteralNodeKind::Vector:
                return Type::Vector;
            default:
                return Type::Unknown;
            }
        case ASTNodeKind::FunctionDeclarationNode:
            return Type::Function;
        case ASTNodeKind::IdentifierExpression: {
            const uint32_t binding = m_map.Of(expression);
            if (binding == ScopeMap::kNone || !m_map.IsConstant(binding))
                return Type::Unknown;
            const auto &variable = m_map.Bindings()[binding];
            if (variable.kind == ScopeMap::BindingKind::Function)
                return Type::Function;
            if (variable.kind == ScopeMap::BindingKind::LoopVariable)
                return variable.declaration && variable.declaration->nodeKind == ASTNodeKind::ForNumeric ? Type::Number : Type::Unknown;
            if (variable.kind != ScopeMap::BindingKind::Local)
                return Type::Unknown;
            if (!variable.initialized)
                return Type::Nil;
            const Type type = TypeOf(variable.value, fuel);
            return type == Type::Table && variable.escapes ? Type::Unknown : type;
        }
        case ASTNodeKind::UnaryExpression: {
            const auto *unary = static_cast<UnaryExpressionNode *>(expression.get());
            if (unary->op == "not ")
                return Type::Boolean;
            const Type operand = TypeOf(unary->operand, fuel);
            if (unary->op == "#")
                return operand == Type::String || operand == Type::Table ? Type::Number : Type::Unknown;
            return unary->op == "-" && (operand == Type::Number || operand == Type::Vector) ? operand : Type::Unknown;
        }
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            if (IsComparison(binary->op))
                return Type::Boolean;
            const Type left = TypeOf(binary->left, fuel), right = TypeOf(binary->right, fuel);
            if (binary->op == "and" || binary->op == "or")
                return left == right ? left : Type::Unknown;
            if (!IsPlain(binary->op, left, right))
                return Type::Unknown;
            return binary->op == ".." ? Type::String : left;
        }
        case ASTNodeKind::IfExpression: {
            const auto *choice = static_cast<IfExpressionNode *>(expression.get());
            const Type type = TypeOf(choice->thenExpr, fuel);
            return type == TypeOf(choice->elseExpr, fuel) ? type : Type::Unknown;
        }
        default:
            return Type::Unknown;
        }
    }

    // whether a store under the key cannot raise
    [[nodiscard]] bool IsStorableKey(const std::shared_ptr<Expression> &key) const {
        if (const auto number = AsLiteral<NumberLiteralNode>(key))
            return !IsNaNDouble(number->value);
        const Type type = TypeOf(key);
        if (type != Type::Number)
            return type != Type::Unknown && type != Type::Nil && type != Type::Vector;
        // a `for` ends before its counter is a NaN
        const uint32_t binding = m_map.Of(key);
        return binding != ScopeMap::kNone && m_map.Bindings()[binding].kind == ScopeMap::BindingKind::LoopVariable;
    }

    void AddRead(uint32_t binding, Effects &effects) const {
        effects.reads.push_back(binding);
        effects.readsShared |= m_map.ChangedByCall(binding, m_function);
        effects.readsUnknown |= m_map.Bindings()[binding].uncertain;
    }

    void AddWrite(uint32_t binding, Effects &effects) const {
        const auto &variable = m_map.Bindings()[binding];
        effects.writes.push_back(binding);
        effects.writesShared |= variable.captured || variable.uncertain;
        effects.writesUnknown |= variable.uncertain;
    }

    void AddName(const ASTNode *node, bool write, Effects &effects) const {
        const auto *occurrence = m_map.Find(node);
        if (occurrence && occurrence->binding != ScopeMap::kNone) {
            if (write)
                AddWrite(occurrence->binding, effects);
            else if (m_map.ChangedByCall(occurrence->binding, m_function) && m_map.ReadUnshared(*occurrence)) {
                effects.reads.push_back(occurrence->binding);
                effects.unshared.push_back(occurrence->binding);
            } else
                AddRead(occurrence->binding, effects);
            return;
        }
        if (!occurrence || !occurrence->global)
            (write ? effects.writesUnknown : effects.readsUnknown) = true;
        if (write)
            effects.writesGlobals = true;
        else if (occurrence && m_map.GlobalIsFixed(m_map.NameOf(*occurrence)))
            return;
        else
            effects.readsGlobals = true;
        if (m_map.GlobalsExposed())
            RunsCode(effects);
    }

    void AddDeclared(const ASTNode *node, Effects &effects) const {
        const uint32_t binding = m_map.Of(node);
        if (binding == ScopeMap::kNone) {
            effects.writesUnknown = true;
            return;
        }
        effects.declares.push_back(binding);
        effects.writes.push_back(binding);
        effects.writesUnknown |= m_map.Bindings()[binding].uncertain;
    }

    void AddClosure(const FunctionDeclarationNode *node, Effects &effects) const {
        effects.creates = true;
        const auto function = m_map.FunctionOf(node);
        if (!function) {
            effects.readsUnknown = true;
            return;
        }
        const auto [known, fresh] = m_captures.try_emplace(*function);
        auto &[captured, unknown] = known->second;
        if (fresh) {
            const auto &inside = m_map.Functions()[*function];
            const auto &all = m_map.Occurrences();
            for (auto at = std::ranges::lower_bound(all, inside.begin, {}, &ScopeMap::Occurrence::at); at != all.end() && at->at < inside.end; ++at)
                if (at->binding == ScopeMap::kNone)
                    unknown |= !at->global;
                else if (!m_map.WithinFunction(m_map.Bindings()[at->binding].function, *function))
                    captured.push_back(at->binding);
            std::ranges::sort(captured);
            captured.erase(std::unique(captured.begin(), captured.end()), captured.end());
        }
        effects.captures.insert(effects.captures.end(), captured.begin(), captured.end());
        effects.readsUnknown |= unknown;
    }

    void AddField(const std::shared_ptr<Expression> &base, const std::shared_ptr<Expression> &key, bool write, Effects &effects) const {
        if (const uint32_t binding = m_map.Of(base); binding != ScopeMap::kNone && TypeOf(base) == Type::Table) {
            // nothing but the variable leads to the table, so its fields are the variable's
            const bool captured = m_map.Bindings()[binding].captured;
            if (write)
                AddWrite(binding, effects);
            else
                AddRead(binding, effects);
            effects.readsShared |= captured;
            Add(key, effects);
            effects.raises |= write && !IsStorableKey(key);
            return;
        }
        const auto *library = write ? nullptr : NodeAs<IdentifierExpressionNode>(base);
        if (library && library->identifier && library->identifier->bIsGlobal && AsLiteral<StringLiteralNode>(key) &&
            m_map.LibraryIsFixed(library->identifier->name))
            return;
        Add(base, effects);
        Add(key, effects);
        if (!write && AsLiteral<TableLiteralNode>(base))
            return;
        (write ? effects.writesTables : effects.readsTables) = true;
        RunsCode(effects);
    }

    void AddTarget(const std::shared_ptr<Expression> &target, Effects &effects) const {
        if (!target)
            return;
        if (const auto *member = NodeAs<MemberExpressionNode>(target))
            AddField(member->table, member->key, true, effects);
        else if (const auto *index = NodeAs<IndexExpressionNode>(target))
            AddField(index->left, index->right, true, effects);
        else if (target->nodeKind == ASTNodeKind::IdentifierExpression)
            AddName(target.get(), true, effects);
        else
            Absorb(Effects::Anything(), effects);
    }

    void AddResults(const std::vector<std::shared_ptr<Expression>> &results, bool declares, Effects &effects) const {
        for (const auto &result : results)
            if (declares && result && result->nodeKind == ASTNodeKind::IdentifierExpression)
                AddDeclared(result.get(), effects);
            else
                AddTarget(result, effects);
    }

    static void Absorb(const Effects &from, Effects &into) {
        for (const auto ids : {&Effects::reads, &Effects::writes, &Effects::declares, &Effects::captures, &Effects::unshared})
            (into.*ids).insert((into.*ids).end(), (from.*ids).begin(), (from.*ids).end());
        for (const auto flag : {&Effects::readsUnknown, &Effects::writesUnknown, &Effects::readsShared, &Effects::writesShared, &Effects::readsGlobals,
                                &Effects::writesGlobals, &Effects::readsTables, &Effects::writesTables, &Effects::calls, &Effects::raises, &Effects::leaves,
                                &Effects::creates})
            into.*flag |= from.*flag;
    }

    void Add(const std::shared_ptr<Expression> &expression, Effects &effects) const {
        if (!expression)
            return;
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            AddName(expression.get(), false, effects);
            return;
        case ASTNodeKind::MemberExpression: {
            const auto *member = static_cast<MemberExpressionNode *>(expression.get());
            AddField(member->table, member->key, false, effects);
            return;
        }
        case ASTNodeKind::IndexExpression: {
            const auto *index = static_cast<IndexExpressionNode *>(expression.get());
            AddField(index->left, index->right, false, effects);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode:
            AddClosure(static_cast<FunctionDeclarationNode *>(expression.get()), effects);
            return;
        case ASTNodeKind::CallExpression: {
            const auto *call = static_cast<CallExpressionNode *>(expression.get());
            if (!call->bSpreadsVarArgs) {
                Add(call->callee, effects);
                for (const auto &argument : call->arguments)
                    Add(argument, effects);
                RunsCode(effects);
            }
            AddResults(call->rets, call->bIsLocalDeclaration, effects);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto *call = static_cast<NameCallExpressionNode *>(expression.get());
            Add(call->calledOn, effects);
            for (const auto &argument : call->arguments)
                Add(argument, effects);
            RunsCode(effects);
            AddResults(call->rets, call->bIsLocalDeclaration, effects);
            return;
        }
        case ASTNodeKind::UnaryExpression: {
            const auto *unary = static_cast<UnaryExpressionNode *>(expression.get());
            Add(unary->operand, effects);
            if (unary->op == "not ")
                return;
            const Type type = TypeOf(unary->operand);
            if (unary->op == "#" && type == Type::Table) {
                const uint32_t binding = m_map.Of(unary->operand);
                effects.readsShared |= binding != ScopeMap::kNone && m_map.Bindings()[binding].captured;
            } else if (!(unary->op == "#" && type == Type::String) && !(unary->op == "-" && (type == Type::Number || type == Type::Vector))) {
                effects.readsTables = true;
                RunsCode(effects);
            }
            return;
        }
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            // a constructor's `name = value`
            if (binary->op != "=") {
                Add(binary->left, effects);
                if (!IsPlain(binary->op, TypeOf(binary->left), TypeOf(binary->right)))
                    RunsCode(effects);
            }
            Add(binary->right, effects);
            return;
        }
        case ASTNodeKind::TableBinaryExpression: {
            const auto *entry = static_cast<TableBinaryExpressionNode *>(expression.get());
            Add(entry->left, effects);
            Add(entry->right, effects);
            effects.raises |= !IsStorableKey(entry->left);
            return;
        }
        case ASTNodeKind::IfExpression:
        case ASTNodeKind::LiteralValue:
            effects.creates |= expression->literalKind == LiteralNodeKind::Table;
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Add(child, effects); });
            return;
        case ASTNodeKind::CompoundAssignment: {
            const auto *compound = static_cast<CompoundBinaryExpressionNode *>(expression.get());
            Add(compound->right, effects);
            if (compound->left && compound->left->nodeKind == ASTNodeKind::IdentifierExpression)
                AddName(compound->left.get(), false, effects);
            else
                Add(compound->left, effects);
            if (!IsPlain(compound->op, TypeOf(compound->left), TypeOf(compound->right)))
                RunsCode(effects);
            AddTarget(compound->left, effects);
            return;
        }
        case ASTNodeKind::VarArgExpression:
        case ASTNodeKind::NoExpression:
        case ASTNodeKind::Comment:
            return;
        default:
            Absorb(Effects::Anything(), effects);
            return;
        }
    }

    void AddBlock(const std::shared_ptr<BlockStatementNode> &block, uint32_t loops, Effects &effects) const {
        if (block)
            for (const auto &statement : block->body)
                AddStatement(statement, loops, effects);
    }

    // `loops`: how many loops of the piece are around the statement
    void AddStatement(const std::shared_ptr<Statement> &statement, uint32_t loops, Effects &effects) const {
        if (!statement)
            return;
        CheckDecompileDeadline();
        switch (statement->nodeKind) {
        case ASTNodeKind::ExpressionStatement: {
            const std::shared_ptr<Statement> inner = static_cast<ExpressionStatementNode *>(statement.get())->expression;
            AddStatement(inner, loops, effects);
            return;
        }
        case ASTNodeKind::VariableDeclaration: {
            const auto *declaration = static_cast<VariableDeclarationNode *>(statement.get());
            Add(declaration->value, effects);
            for (const auto &value : declaration->extraValues)
                Add(value, effects);
            AddResults({declaration->identifier}, true, effects);
            AddResults(declaration->extraIdentifiers, true, effects);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto *assignment = static_cast<AssignmentStatementNode *>(statement.get());
            Add(assignment->right, effects);
            for (const auto &value : assignment->extraRight)
                Add(value, effects);
            AddTarget(assignment->left, effects);
            for (const auto &target : assignment->extraLeft)
                AddTarget(target, effects);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto *function = static_cast<FunctionDeclarationNode *>(statement.get());
            AddClosure(function, effects);
            if (function->bAnonymousInline || function->functionName.empty())
                return;
            if (function->functionName.find_first_of(".:") != std::string::npos) {
                AddName(function, false, effects);
                effects.readsTables = effects.writesTables = true;
                RunsCode(effects);
            } else if (function->bIsLocalDeclaration || function->bExported)
                AddDeclared(function, effects);
            else
                AddName(function, true, effects);
            return;
        }
        case ASTNodeKind::ClassDeclaration: {
            const auto *declaration = static_cast<ClassDeclarationNode *>(statement.get());
            Add(declaration->superclass, effects);
            for (const auto &method : declaration->methods)
                if (method)
                    AddClosure(method.get(), effects);
            effects.creates = true;
            RunsCode(effects);
            if (declaration->bLocal || declaration->bExported)
                AddDeclared(declaration, effects);
            else
                AddName(declaration, true, effects);
            return;
        }
        case ASTNodeKind::ReturnExpression:
            for (const auto &value : static_cast<ReturnStatementNode *>(statement.get())->returnValues)
                Add(value, effects);
            effects.leaves = true;
            return;
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
            effects.leaves |= loops == 0;
            return;
        case ASTNodeKind::IfStatement: {
            const auto *branch = static_cast<IfStatementNode *>(statement.get());
            Add(branch->condition, effects);
            AddBlock(branch->thenBranch, loops, effects);
            AddBlock(branch->elseBranch, loops, effects);
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto *loop = static_cast<WhileStatementNode *>(statement.get());
            Add(loop->condition, effects);
            AddBlock(loop->body, loops + 1, effects);
            effects.raises = true;
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto *loop = static_cast<RepeatStatementNode *>(statement.get());
            AddBlock(loop->body, loops + 1, effects);
            Add(loop->condition, effects);
            effects.raises = true;
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto *loop = static_cast<ForNumericNode *>(statement.get());
            Add(loop->startVariable, effects);
            Add(loop->maxIncreased, effects);
            Add(loop->increaseBy, effects);
            const auto step = AsLiteral<NumberLiteralNode>(loop->increaseBy);
            effects.raises |= TypeOf(loop->startVariable) != Type::Number || TypeOf(loop->maxIncreased) != Type::Number ||
                              (loop->increaseBy && (!step || step->value == 0));
            AddResults({loop->loopVariable}, true, effects);
            AddBlock(loop->lpLoopBody, loops + 1, effects);
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto *loop = static_cast<ForGeneralNode *>(statement.get());
            Add(loop->generator, effects);
            Add(loop->state, effects);
            Add(loop->index, effects);
            effects.readsTables = true;
            RunsCode(effects);
            AddResults(loop->loopVariables, true, effects);
            AddBlock(loop->body, loops + 1, effects);
            return;
        }
        case ASTNodeKind::BlockStatement:
            for (const auto &inner : static_cast<BlockStatementNode *>(statement.get())->body)
                AddStatement(inner, loops, effects);
            return;
        default:
            if (const auto expression = AsExpression(statement))
                Add(expression, effects);
            else
                Absorb(Effects::Anything(), effects);
            return;
        }
    }

    // `path`: from `expression` down to `slot`, both included
    static bool FindPath(const std::shared_ptr<Expression> &expression, const Expression *slot, std::vector<const std::shared_ptr<Expression> *> &path) {
        if (!expression)
            return false;
        path.push_back(&expression);
        bool found = expression.get() == slot;
        if (!found)
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || FindPath(child, slot, path); });
        if (!found)
            path.pop_back();
        return found;
    }

    // whether a bare local put `depth` steps into the operand is read only when the operation runs
    static bool ReadLate(const Operand &operand, size_t depth) { return operand.target ? depth == 2 : depth == 1 && operand.reading != Reading::Copied; }

    void AddOperand(const std::shared_ptr<Expression> &expression, Reading reading, Effects &effects) const {
        if (reading != Reading::InPlace || !IsRegisterLocal(expression))
            Add(expression, effects);
    }

    // what runs before operand `index` is taken; all the others when it is read last
    void AddPreceding(const std::vector<Operand> &operands, size_t index, bool last, Effects &effects) const {
        for (size_t at = 0; at < operands.size(); ++at) {
            if (at == index) {
                if (!last)
                    return;
                continue;
            }
            const auto &[expression, reading, target] = operands[at];
            if (!target)
                AddOperand(expression, reading, effects);
            else if (const auto *member = NodeAs<MemberExpressionNode>(expression)) {
                AddOperand(member->table, Reading::InPlace, effects);
                AddOperand(member->key, Reading::InPlace, effects);
            } else if (const auto *element = NodeAs<IndexExpressionNode>(expression)) {
                AddOperand(element->left, Reading::InPlace, effects);
                AddOperand(element->right, Reading::InPlace, effects);
            }
        }
    }

    // the operands of an expression in the order they run, up to the arm `child` is in
    static std::vector<Operand> OperandsOf(const std::shared_ptr<Expression> &expression, const Expression *child, bool &conditional) {
        std::vector<Operand> operands;
        const auto add = [&](const std::shared_ptr<Expression> &operand, Reading reading = Reading::Copied, bool target = false) {
            if (operand)
                operands.push_back(Operand{operand, reading, target});
        };
        const auto targets = [&](const auto &call) {
            if (!call.bIsLocalDeclaration)
                for (const auto &result : call.rets)
                    add(result, Reading::Copied, true);
        };
        switch (expression->nodeKind) {
        case ASTNodeKind::CallExpression: {
            const auto *call = static_cast<CallExpressionNode *>(expression.get());
            targets(*call);
            add(call->callee);
            // a builtin reads bare locals in place
            const auto *member = NodeAs<MemberExpressionNode>(call->callee);
            const auto *name = NodeAs<IdentifierExpressionNode>(member ? member->table : call->callee);
            const bool builtin = name && name->identifier && name->identifier->bIsGlobal;
            for (const auto &argument : call->arguments)
                add(argument, builtin ? Reading::Either : Reading::Copied);
            break;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto *call = static_cast<NameCallExpressionNode *>(expression.get());
            targets(*call);
            add(call->calledOn, Reading::InPlace);
            for (const auto &argument : call->arguments)
                add(argument);
            break;
        }
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            const bool chooses = binary->op == "and" || binary->op == "or";
            conditional |= chooses && binary->right.get() == child;
            const auto reading = chooses || binary->op == ".." ? Reading::Copied : Reading::InPlace;
            if (binary->op != "=")
                add(binary->left, reading);
            add(binary->right, reading);
            break;
        }
        case ASTNodeKind::TableBinaryExpression: {
            const auto *entry = static_cast<TableBinaryExpressionNode *>(expression.get());
            add(entry->left, Reading::Either);
            add(entry->right, Reading::Either);
            break;
        }
        case ASTNodeKind::IndexExpression: {
            const auto *index = static_cast<IndexExpressionNode *>(expression.get());
            add(index->left, Reading::InPlace);
            add(index->right, Reading::InPlace);
            break;
        }
        case ASTNodeKind::MemberExpression: {
            const auto *member = static_cast<MemberExpressionNode *>(expression.get());
            add(member->table, Reading::InPlace);
            add(member->key, Reading::InPlace);
            break;
        }
        case ASTNodeKind::UnaryExpression:
            add(static_cast<UnaryExpressionNode *>(expression.get())->operand);
            break;
        case ASTNodeKind::LiteralValue:
            if (const auto table = AsLiteral<TableLiteralNode>(expression))
                for (const auto &entry : table->expressions)
                    add(entry);
            break;
        case ASTNodeKind::IfExpression: {
            const auto *choice = static_cast<IfExpressionNode *>(expression.get());
            add(choice->condition);
            if (choice->condition.get() == child)
                break;
            conditional = true;
            add(choice->thenExpr.get() == child ? choice->thenExpr : choice->elseExpr);
            break;
        }
        default:
            break;
        }
        return operands;
    }

    // the expressions a statement runs once, in order; none for one with no such order
    static std::vector<Operand> OperandsOf(const std::shared_ptr<Statement> &statement) {
        std::vector<Operand> operands;
        const auto add = [&](const std::shared_ptr<Expression> &operand, Reading reading = Reading::Copied, bool target = false) {
            if (operand)
                operands.push_back(Operand{operand, reading, target});
        };
        if (!statement)
            return operands;
        switch (statement->nodeKind) {
        case ASTNodeKind::ExpressionStatement: {
            const std::shared_ptr<Statement> inner = static_cast<ExpressionStatementNode *>(statement.get())->expression;
            return OperandsOf(inner);
        }
        case ASTNodeKind::CallExpression:
        case ASTNodeKind::MethodCallExpression:
            add(AsExpression(statement));
            break;
        case ASTNodeKind::VariableDeclaration: {
            const auto *declaration = static_cast<VariableDeclarationNode *>(statement.get());
            add(declaration->value);
            for (const auto &value : declaration->extraValues)
                add(value);
            break;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto *assignment = static_cast<AssignmentStatementNode *>(statement.get());
            add(assignment->left, Reading::Copied, true);
            for (const auto &target : assignment->extraLeft)
                add(target, Reading::Copied, true);
            add(assignment->right, Reading::Either);
            for (const auto &value : assignment->extraRight)
                add(value, Reading::Either);
            break;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto *compound = static_cast<CompoundBinaryExpressionNode *>(statement.get());
            const bool chooses = compound->op == "and" || compound->op == "or";
            if (chooses)
                break;
            const auto reading = compound->op == ".." ? Reading::Copied : Reading::InPlace;
            add(compound->left, Reading::Copied, true);
            add(compound->left, reading);
            add(compound->right, reading);
            break;
        }
        case ASTNodeKind::ReturnExpression:
            for (const auto &value : static_cast<ReturnStatementNode *>(statement.get())->returnValues)
                add(value);
            break;
        case ASTNodeKind::IfStatement:
            add(static_cast<IfStatementNode *>(statement.get())->condition);
            break;
        case ASTNodeKind::ForNumeric: {
            const auto *loop = static_cast<ForNumericNode *>(statement.get());
            add(loop->startVariable);
            add(loop->maxIncreased);
            add(loop->increaseBy);
            break;
        }
        case ASTNodeKind::ForGeneral: {
            const auto *loop = static_cast<ForGeneralNode *>(statement.get());
            add(loop->generator);
            add(loop->state);
            add(loop->index);
            break;
        }
        default:
            break;
        }
        return operands;
    }
};

} // namespace Fission
