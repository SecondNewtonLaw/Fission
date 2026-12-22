//
// Created by Dottik on 2/10/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/DeadCodeSupport.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

// Emits `const` for initialized locals no statement writes again.
class ConstLocalMarker {
  public:
    // what holds for every local one declaration makes
    struct Facts {
        // the declaration gives it a value, and nothing gives it another
        bool unwritten = false;
        // no nested function names it
        bool open = false;
        // every value it ever holds is a number
        bool number = false;
        // it holds a constructor only field and length reads ever touch
        bool sealed = false;
    };
    // by the address of the declaration's `bConst`
    using FactsByFlag = boost::unordered_flat_map<const bool *, Facts>;

    void Run(const std::vector<std::shared_ptr<Statement>> &statements) { Mark(Fission::ScopeMap{statements}); }

    static void Mark(const Fission::ScopeMap &map) {
        for (const auto &[flag, facts] : FactsOf(map))
            *const_cast<bool *>(flag) = facts.unwritten;
    }

    static FactsByFlag FactsOf(const Fission::ScopeMap &map) {
        const auto numbers = Numbers(map);
        FactsByFlag known;
        for (uint32_t id = 0; id < map.Bindings().size(); ++id) {
            const auto &variable = map.Bindings()[id];
            const bool *flag = variable.kind == Fission::ScopeMap::BindingKind::Local ? FlagOf(variable.declaration) : nullptr;
            if (!flag)
                continue;
            const auto *alone = Fission::SoleDeclaration(map, id);
            const bool unwritten = variable.initialized && map.IsConstant(id) && !Exported(variable.declaration);
            const bool sealed = unwritten && alone && AsLiteral<TableLiteralNode>(alone->value) && OnlyReadInto(map, id);
            auto &facts = known.try_emplace(flag, Facts{true, true, true, true}).first->second;
            facts = Facts{facts.unwritten && unwritten, facts.open && map.IsPrivate(id), facts.number && alone && numbers[id], facts.sealed && sealed};
        }
        return known;
    }

    static bool IsArithmetic(const std::string &op) {
        return op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^";
    }

    // by binding, whether every value the local ever holds is a number
    static std::vector<bool> Numbers(const Fission::ScopeMap &map) {
        const auto count = static_cast<uint32_t>(map.Bindings().size());
        std::vector<bool> numbers(count);
        std::vector<std::vector<uint32_t>> takers(count);
        std::vector<uint32_t> others;
        for (uint32_t id = 0; id < count; ++id) {
            std::vector<uint32_t> takenFrom;
            numbers[id] = HoldsNumbers(map, id, takenFrom);
            for (const uint32_t source : takenFrom)
                takers[source].push_back(id);
            if (!numbers[id])
                others.push_back(id);
        }
        while (!others.empty()) {
            const uint32_t source = others.back();
            others.pop_back();
            for (const uint32_t taker : takers[source])
                if (numbers[taker]) {
                    numbers[taker] = false;
                    others.push_back(taker);
                }
        }
        return numbers;
    }

    static const Statement *Unwrapped(const Statement *statement) {
        if (statement && statement->nodeKind == ASTNodeKind::ExpressionStatement)
            return static_cast<const ExpressionStatementNode *>(statement)->expression.get();
        return statement;
    }

  private:
    static const bool *FlagOf(const Statement *statement) {
        const auto *declaration = Unwrapped(statement);
        if (!declaration)
            return nullptr;
        switch (declaration->nodeKind) {
        case ASTNodeKind::VariableDeclaration:
            return &static_cast<const VariableDeclarationNode *>(declaration)->bConst;
        case ASTNodeKind::CallExpression:
            return &static_cast<const CallExpressionNode *>(declaration)->bConst;
        case ASTNodeKind::MethodCallExpression:
            return &static_cast<const NameCallExpressionNode *>(declaration)->bConst;
        default:
            return nullptr;
        }
    }

    static bool Exported(const Statement *declaration) {
        return declaration->nodeKind == ASTNodeKind::VariableDeclaration && static_cast<const VariableDeclarationNode *>(declaration)->bExported;
    }

    static bool OnlyReadInto(const Fission::ScopeMap &map, uint32_t id) {
        using Map = Fission::ScopeMap;
        return std::ranges::all_of(map.Bindings()[id].occurrences, [&](uint32_t index) {
            const auto &occurrence = map.Occurrences()[index];
            return occurrence.access == Map::Access::Declare ||
                   (occurrence.access == Map::Access::Read && (occurrence.use == Map::Use::FieldRead || occurrence.use == Map::Use::Length));
        });
    }

    // Whether the value is a number as long as the variables added to `takenFrom` hold one: arithmetic on numbers and `#` of a
    // fresh table or string run no metamethod.
    static bool IsNumber(const Fission::ScopeMap &map, const std::shared_ptr<Expression> &expression, std::vector<uint32_t> &takenFrom) {
        if (!expression)
            return false;
        if (AsLiteral<NumberLiteralNode>(expression))
            return true;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            const uint32_t binding = map.Of(expression);
            if (binding != Fission::ScopeMap::kNone)
                takenFrom.push_back(binding);
            return binding != Fission::ScopeMap::kNone;
        }
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression)) {
            if (unary->op == "#")
                return AsLiteral<TableLiteralNode>(unary->operand) || AsLiteral<StringLiteralNode>(unary->operand);
            return unary->op == "-" && IsNumber(map, unary->operand, takenFrom);
        }
        if (const auto *choice = NodeAs<IfExpressionNode>(expression))
            return IsNumber(map, choice->thenExpr, takenFrom) && IsNumber(map, choice->elseExpr, takenFrom);
        const auto *binary = expression->nodeKind == ASTNodeKind::BinaryExpression ? static_cast<const BinaryExpressionNode *>(expression.get()) : nullptr;
        return binary && IsArithmetic(binary->op) && IsNumber(map, binary->left, takenFrom) && IsNumber(map, binary->right, takenFrom);
    }

    // Whether every value the variable is given is a number as long as the variables added to `takenFrom` hold one.
    static bool HoldsNumbers(const Fission::ScopeMap &map, uint32_t id, std::vector<uint32_t> &takenFrom) {
        const auto &variable = map.Bindings()[id];
        const auto *declaration = Fission::SoleDeclaration(map, id);
        if (!declaration || variable.uncertain || !IsNumber(map, declaration->value, takenFrom))
            return false;
        return std::ranges::all_of(variable.occurrences, [&](uint32_t index) {
            const auto &occurrence = map.Occurrences()[index];
            if (occurrence.access == Fission::ScopeMap::Access::Declare || occurrence.access == Fission::ScopeMap::Access::Read)
                return true;
            if (const auto *store = Fission::SoleStore(occurrence))
                return IsNumber(map, store->right, takenFrom);
            const auto *writer = Unwrapped(occurrence.statement);
            if (!writer || writer->nodeKind != ASTNodeKind::CompoundAssignment)
                return false;
            const auto *compound = static_cast<const CompoundBinaryExpressionNode *>(writer);
            return compound->left.get() == occurrence.node && IsArithmetic(compound->op) && IsNumber(map, compound->right, takenFrom);
        });
    }
};
