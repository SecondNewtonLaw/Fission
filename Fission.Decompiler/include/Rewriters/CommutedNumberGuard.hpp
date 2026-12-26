//
// Created by Dottik on 14/12/2026.
//

// Luau at -O2 compiles `k + x` and `k * x` as `x + k` once x is typed a number, by an annotation or by the value its local
// was declared with, even where x is later given a non-number: a metamethod then gets its operands swapped. Drops every number
// annotation such an x is typed through, then splits `local x = v` into `local x` and `x = v` where the value alone types it.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/DeadCodeSupport.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class CommutedNumberGuard {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        Block(statements);
        std::optional<Fission::ScopeMap> built;
        // the compiler puts the number of a local never written again in place of it
        for (const auto &binary : m_namedFirst) {
            const auto values = m_initializers.find(*LocalName(binary->left));
            if (values == m_initializers.end() || std::ranges::none_of(values->second, Constant))
                continue;
            const auto &map = built ? *built : built.emplace(statements);
            const uint32_t binding = map.Of(binary->left);
            const auto *declaration = binding != Fission::ScopeMap::kNone && map.IsConstant(binding) ? Fission::SoleDeclaration(map, binding) : nullptr;
            if (declaration && Constant(declaration->value))
                m_foldedFirst.push_back(binary);
        }
        while (true) {
            ComputeTyped();
            std::unordered_set<std::string> names, seen, initialized;
            for (const auto &binary : m_commutable)
                if (Typed(binary->right))
                    Annotated(binary->right, names, seen, initialized);
            // a named number only costs annotations: a counter keeps its value in its declaration
            std::unordered_set<std::string> seenThere, kept;
            for (const auto &binary : m_foldedFirst)
                if (Typed(binary->right))
                    Annotated(binary->right, names, seenThere, kept);
            if (names.empty() && initialized.empty())
                return;
            for (const auto &name : names) {
                for (const auto &drop : m_slots[name])
                    drop();
                m_slots.erase(name);
            }
            if (!names.empty())
                continue;
            for (const auto &name : initialized) {
                auto &values = m_initializers[name];
                for (const auto &[value, split] : m_splits[name]) {
                    split();
                    std::erase(values, value);
                }
                m_splits.erase(name);
            }
        }
    }

  private:
    static bool IsNumberType(const std::shared_ptr<Expression> &type) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(type);
        return identifier && identifier->identifier && identifier->identifier->name == "number";
    }

    static const std::string *LocalName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && !identifier->identifier->bIsGlobal ? &identifier->identifier->name : nullptr;
    }

    static bool Arithmetic(const std::shared_ptr<BinaryExpressionNode> &binary) {
        static constexpr std::string_view operators[] = {"+", "-", "*", "/", "%", "//", "^"};
        return binary && binary->nodeKind == ASTNodeKind::BinaryExpression && std::ranges::contains(operators, binary->op);
    }

    // a call the compiler knows as a builtin returning a number
    static bool NumberBuiltin(const std::shared_ptr<CallExpressionNode> &call) {
        static constexpr std::string_view math[] = {"abs",  "acos", "asin", "atan2", "atan", "ceil", "cosh", "cos",   "deg",  "exp",  "floor", "fmod", "frexp",
                                                    "ldexp", "log10", "log", "max",  "min",  "modf", "pow",  "rad",   "sinh", "sin",  "sqrt",  "tanh", "tan",
                                                    "clamp", "sign", "round", "lerp"};
        static constexpr std::string_view bit32[] = {"arshift", "band",   "bnot",   "bor",   "bxor",   "btest",  "extract", "lrotate",
                                                     "lshift",  "replace", "rrotate", "rshift", "countlz", "countrz", "byteswap"};
        static constexpr std::string_view buffer[] = {"readi8", "readu8", "readi16", "readu16", "readi32", "readu32", "readf32", "readf64"};
        if (!call)
            return false;
        if (const auto *global = GlobalName(call->callee))
            return *global == "tonumber" || *global == "rawlen";
        const auto member = NodeCast<MemberExpressionNode>(call->callee);
        const auto *library = member ? GlobalName(member->table) : nullptr;
        const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        if (!library || !key)
            return false;
        if (*library == "math")
            return std::ranges::contains(math, key->value);
        if (*library == "bit32")
            return std::ranges::contains(bit32, key->value);
        if (*library == "buffer")
            return std::ranges::contains(buffer, key->value);
        if (*library == "string")
            return key->value == "byte" || key->value == "len";
        return *library == "vector" && (key->value == "magnitude" || key->value == "dot");
    }

    static const std::string *GlobalName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->bIsGlobal ? &identifier->identifier->name : nullptr;
    }

    // a number the compiler folds to a constant
    static bool Constant(const std::shared_ptr<Expression> &expression) {
        if (AsLiteral<NumberLiteralNode>(expression))
            return true;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "-" && Constant(unary->operand);
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        return Arithmetic(binary) && Constant(binary->left) && Constant(binary->right);
    }

    // the compiler types `expression` a number, by its rules over literals, arithmetic and annotated or initialized locals;
    // locals are taken by name, so any local of the name being typed types them all
    bool Typed(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
            return false;
        if (AsLiteral<NumberLiteralNode>(expression))
            return true;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "#" || (unary->op == "-" && Typed(unary->operand));
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression)
            return Arithmetic(binary) && Typed(binary->left) && Typed(binary->right);
        if (NumberBuiltin(NodeCast<CallExpressionNode>(expression)))
            return true;
        if (const auto pick = NodeCast<IfExpressionNode>(expression))
            return Typed(pick->thenExpr) && Typed(pick->elseExpr);
        const auto *name = LocalName(expression);
        return name && m_typed.contains(*name);
    }

    // the least set of typed names: annotated ones, then any whose value is typed once the names it reads are
    void ComputeTyped() {
        m_typed.clear();
        std::vector<std::string> work;
        for (const auto &[name, slots] : m_slots)
            if (!slots.empty() && m_typed.insert(name).second)
                work.push_back(name);
        const auto settle = [&](const std::string &name) {
            if (m_typed.contains(name))
                return;
            const auto values = m_initializers.find(name);
            if (values != m_initializers.end() && std::ranges::any_of(values->second, [&](const auto &value) { return Typed(value); })) {
                m_typed.insert(name);
                work.push_back(name);
            }
        };
        for (const auto &[name, _] : m_initializers)
            settle(name);
        while (!work.empty()) {
            const auto name = std::move(work.back());
            work.pop_back();
            if (const auto readers = m_readers.find(name); readers != m_readers.end())
                for (const auto &reader : readers->second)
                    settle(reader);
        }
    }

    // the annotated locals a typed `expression` takes its number type from, and the splittable ones a value alone types
    void Annotated(
        const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &names, std::unordered_set<std::string> &seen,
        std::unordered_set<std::string> &initialized
    ) const {
        if (!expression)
            return;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            Annotated(unary->operand, names, seen, initialized);
            return;
        }
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression)) {
            if (Arithmetic(binary)) {
                Annotated(binary->left, names, seen, initialized);
                Annotated(binary->right, names, seen, initialized);
            }
            return;
        }
        if (const auto pick = NodeCast<IfExpressionNode>(expression)) {
            Annotated(pick->thenExpr, names, seen, initialized);
            Annotated(pick->elseExpr, names, seen, initialized);
            return;
        }
        const auto *name = LocalName(expression);
        if (!name || !m_typed.contains(*name) || !seen.insert(*name).second)
            return;
        if (const auto slots = m_slots.find(*name); slots != m_slots.end() && !slots->second.empty())
            names.insert(*name);
        // a local only ever given numbers holds one whichever way the compiler orders it
        const auto stores = m_stores.find(*name);
        if (const auto splits = m_splits.find(*name); splits != m_splits.end() && !splits->second.empty() && stores != m_stores.end() &&
                                                      std::ranges::any_of(stores->second, [&](const auto &value) { return !Typed(value); }))
            initialized.insert(*name);
        if (const auto values = m_initializers.find(*name); values != m_initializers.end())
            for (const auto &value : values->second)
                if (Typed(value))
                    Annotated(value, names, seen, initialized);
    }

    // the local names `expression` reads where the compiler could type it
    static void Reads(const std::shared_ptr<Expression> &expression, std::vector<std::string> &names) {
        if (!expression)
            return;
        if (const auto *name = LocalName(expression)) {
            names.push_back(*name);
            return;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            Reads(unary->operand, names);
        else if (const auto binary = NodeCast<BinaryExpressionNode>(expression); Arithmetic(binary)) {
            Reads(binary->left, names);
            Reads(binary->right, names);
        } else if (const auto pick = NodeCast<IfExpressionNode>(expression)) {
            Reads(pick->thenExpr, names);
            Reads(pick->elseExpr, names);
        }
    }

    void Slot(const std::shared_ptr<Expression> &identifier, std::optional<std::shared_ptr<Expression>> &type) {
        const auto *name = LocalName(identifier);
        if (name && type && IsNumberType(*type))
            m_slots[*name].push_back([&type] { type.reset(); });
    }

    void Slot(const std::shared_ptr<Expression> &identifier, std::shared_ptr<Expression> &type) {
        const auto *name = LocalName(identifier);
        if (name && IsNumberType(type))
            m_slots[*name].push_back([&type] { type.reset(); });
    }

    void Initializer(const std::shared_ptr<Expression> &identifier, const std::shared_ptr<Expression> &value) {
        const auto *name = LocalName(identifier);
        if (!name || !value)
            return;
        m_initializers[*name].push_back(value);
        std::vector<std::string> reads;
        Reads(value, reads);
        for (const auto &read : reads)
            m_readers[read].push_back(*name);
    }

    // a value that names one of the locals reads another variable, which the bare declaration would hide
    static bool Splittable(const VariableDeclarationNode &declaration) {
        if (!declaration.value || declaration.bConst || declaration.bExported || declaration.extraIdentifiers.size() != declaration.extraValues.size())
            return false;
        const auto free = [&](const std::shared_ptr<Expression> &identifier) {
            const auto *name = LocalName(identifier);
            return name && !DeclarationHoister::ExpressionMentions(declaration.value, *name) &&
                   std::ranges::none_of(declaration.extraValues, [&](const auto &value) {
                       return !value || DeclarationHoister::ExpressionMentions(value, *name);
                   });
        };
        return free(declaration.identifier) && std::ranges::all_of(declaration.extraIdentifiers, free);
    }

    static void Split(std::vector<std::shared_ptr<Statement>> &statements, const std::shared_ptr<VariableDeclarationNode> &declaration) {
        const auto at = std::ranges::find(statements, std::static_pointer_cast<Statement>(declaration));
        // a body reached twice is split once
        if (at == statements.end() || !declaration->value)
            return;
        const auto target = [](const std::shared_ptr<Expression> &identifier) -> std::shared_ptr<Expression> {
            return Fission::MakeShared<IdentifierExpressionNode>(NodeCast<IdentifierExpressionNode>(identifier)->identifier);
        };
        auto store = Fission::MakeShared<AssignmentStatementNode>(target(declaration->identifier), std::exchange(declaration->value, nullptr));
        for (const auto &identifier : declaration->extraIdentifiers)
            store->extraLeft.push_back(target(identifier));
        store->extraRight = std::exchange(declaration->extraValues, {});
        statements.insert(at + 1, std::move(store));
    }

    // a later store into a local; a null value is one of unknown type
    void Store(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &value) {
        if (const auto *name = LocalName(target))
            m_stores[*name].push_back(value);
    }

    void Visit(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            for (auto &[_, argument] : function->argumentsNames)
                if (argument)
                    Slot(argument->argumentName, argument->type);
            if (function->lpFunctionBody)
                Block(function->lpFunctionBody->body);
            return;
        }
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression);
            binary && binary->nodeKind == ASTNodeKind::BinaryExpression && (binary->op == "+" || binary->op == "*") && !Constant(binary->right)) {
            if (Constant(binary->left))
                m_commutable.push_back(binary);
            else if (LocalName(binary->left))
                m_namedFirst.push_back(binary);
        }
        const auto results = [&](auto &call) {
            if (call.bIsLocalDeclaration)
                for (size_t index = 0; index < call.rets.size() && index < call.retTypes.size(); ++index)
                    Slot(call.rets[index], call.retTypes[index]);
        };
        if (auto *const call = NodeAs<CallExpressionNode>(expression))
            results(*call);
        else if (auto *const method = NodeAs<NameCallExpressionNode>(expression))
            results(*method);
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Visit(child); });
    }

    void Block(std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                // a dropped annotation leaves the local typed by its value
                Slot(declaration->identifier, declaration->type);
                Initializer(declaration->identifier, declaration->value);
                if (Splittable(*declaration)) {
                    const auto split = [&statements, declaration] { Split(statements, declaration); };
                    m_splits[*LocalName(declaration->identifier)].emplace_back(declaration->value, split);
                    for (size_t index = 0; index < declaration->extraIdentifiers.size(); ++index)
                        m_splits[*LocalName(declaration->extraIdentifiers[index])].emplace_back(declaration->extraValues[index], split);
                }
                for (size_t index = 0; index < declaration->extraIdentifiers.size(); ++index) {
                    if (index < declaration->extraTypes.size())
                        Slot(declaration->extraIdentifiers[index], declaration->extraTypes[index]);
                    if (index < declaration->extraValues.size())
                        Initializer(declaration->extraIdentifiers[index], declaration->extraValues[index]);
                }
            }
            const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
            const std::shared_ptr<Statement> bare = wrapped ? std::shared_ptr<Statement>(wrapped->expression) : statement;
            if (const auto assignment = NodeCast<AssignmentStatementNode>(bare)) {
                Store(assignment->left, assignment->right);
                for (size_t index = 0; index < assignment->extraLeft.size(); ++index)
                    Store(assignment->extraLeft[index], index < assignment->extraRight.size() ? assignment->extraRight[index] : nullptr);
            } else if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(bare)) {
                static constexpr std::string_view operators[] = {"+", "-", "*", "/", "%", "//", "^"};
                Store(compound->left, std::ranges::contains(operators, compound->op) ? compound->right : nullptr);
            } else if (const auto call = NodeCast<CallExpressionNode>(bare); call && !call->bIsLocalDeclaration) {
                for (const auto &target : call->rets)
                    Store(target, call->rets.size() == 1 ? std::static_pointer_cast<Expression>(call) : nullptr);
            } else if (const auto method = NodeCast<NameCallExpressionNode>(bare); method && !method->bIsLocalDeclaration) {
                for (const auto &target : method->rets)
                    Store(target, nullptr);
            }
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { Visit(slot); });
            if (const auto standalone = AsExpression(statement))
                Visit(standalone);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { Block(nested); });
        }
    }

    // per local name, what drops each number annotation it carries
    std::unordered_map<std::string, std::vector<std::function<void()>>> m_slots;
    std::unordered_map<std::string, std::vector<std::shared_ptr<Expression>>> m_initializers;
    std::unordered_map<std::string, std::vector<std::shared_ptr<Expression>>> m_stores;
    // per local name, each declaration's value with what splits it off into a store
    std::unordered_map<std::string, std::vector<std::pair<std::shared_ptr<Expression>, std::function<void()>>>> m_splits;
    std::vector<std::shared_ptr<BinaryExpressionNode>> m_commutable;
    // sums and products whose first operand is a local
    std::vector<std::shared_ptr<BinaryExpressionNode>> m_namedFirst;
    // those where the compiler puts a number in place of the local
    std::vector<std::shared_ptr<BinaryExpressionNode>> m_foldedFirst;
    // per local name, the locals whose value reads it
    std::unordered_map<std::string, std::vector<std::string>> m_readers;
    std::unordered_set<std::string> m_typed;
};
