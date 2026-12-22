//
// Created by Dottik on 9/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "Rewriters/DeadCodeSupport.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

// Drops every store to a local nothing reads, when each store's value is a literal, a local or a logical mix of them: a
// state variable left behind once its dispatcher is gone. Junk goes with the arithmetic nothing but junk reads, too.
class WriteOnlyLocalEliminator {
  public:
    using DeclarationSet = boost::unordered_flat_set<const Statement *>;

    // `junk`: the declarations of the locals that may be junk
    explicit WriteOnlyLocalEliminator(DeclarationSet junk) : m_junk(std::move(junk)) {}
    explicit WriteOnlyLocalEliminator(const bool anyIsJunk = false) : m_anyIsJunk(anyIsJunk) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) const {
        const Fission::ScopeMap map{statements};
        const Fission::EffectModel model{map};
        const auto numbers = m_anyIsJunk || !m_junk.empty() ? ConstLocalMarker::Numbers(map) : std::vector<bool>(map.Bindings().size());
        std::vector<uint32_t> spent;
        boost::unordered_flat_map<const Statement *, uint32_t> stores;
        for (uint32_t id = 0; id < map.Bindings().size(); ++id)
            if (OnlyStored(map, model, numbers, id)) {
                spent.push_back(id);
                for (const uint32_t index : map.Bindings()[id].occurrences)
                    if (map.Occurrences()[index].access != Fission::ScopeMap::Access::Read)
                        stores.emplace(map.Occurrences()[index].statement, id);
            }
        // what a store that stays reads stays
        std::vector<bool> kept(map.Bindings().size());
        std::vector<uint32_t> pending;
        boost::unordered_flat_map<uint32_t, std::vector<uint32_t>> sources;
        for (const uint32_t id : spent)
            for (const uint32_t index : map.Bindings()[id].occurrences) {
                const auto &occurrence = map.Occurrences()[index];
                if (occurrence.access != Fission::ScopeMap::Access::Read)
                    continue;
                if (const auto store = stores.find(occurrence.statement); store != stores.end())
                    sources[store->second].push_back(id);
                else if (!kept[id])
                    kept[id] = true, pending.push_back(id);
            }
        while (!pending.empty()) {
            const auto read = sources.find(pending.back());
            pending.pop_back();
            if (read == sources.end())
                continue;
            for (const uint32_t id : read->second)
                if (!kept[id])
                    kept[id] = true, pending.push_back(id);
        }
        boost::unordered_flat_set<const Statement *> dead;
        for (const auto &[store, id] : stores)
            if (!kept[id])
                dead.insert(store);
        if (dead.empty())
            return;
        auto erase = [&](std::vector<std::shared_ptr<Statement>> &body) {
            std::erase_if(body, [&](const std::shared_ptr<Statement> &statement) { return dead.contains(statement.get()); });
        };
        Fission::VisitEveryBlock(statements, erase);
    }

  private:
    DeclarationSet m_junk;
    bool m_anyIsJunk = false;

    [[nodiscard]] bool OnlyStored(const Fission::ScopeMap &map, const Fission::EffectModel &model, const std::vector<bool> &numbers, const uint32_t id) const {
        const auto &variable = map.Bindings()[id];
        const auto *declaration = Fission::SoleDeclaration(map, id);
        if (!declaration || declaration->bExported || declaration->bRetain || !map.IsPrivate(id))
            return false;
        const bool junk = m_anyIsJunk || m_junk.contains(variable.declaration);
        if (variable.reads != 0 && !(junk && numbers[id]))
            return false;
        const auto spent = [&](const std::shared_ptr<Expression> &value) {
            return IsSpent(model, value) || (junk && (IsReckoning(map, numbers, value) || IsList(value)));
        };
        return (!declaration->value || spent(declaration->value)) && std::ranges::all_of(variable.occurrences, [&](const uint32_t index) {
            const auto &occurrence = map.Occurrences()[index];
            if (occurrence.access == Fission::ScopeMap::Access::ReadWrite) {
                const Statement *update = ConstLocalMarker::Unwrapped(occurrence.statement);
                return junk && numbers[id] && update && update->nodeKind == ASTNodeKind::CompoundAssignment &&
                       IsReckoning(map, numbers, static_cast<const CompoundBinaryExpressionNode *>(update)->right);
            }
            const auto *store = Fission::SoleStore(occurrence);
            return occurrence.access != Fission::ScopeMap::Access::Write || (store && spent(store->right));
        });
    }

    // arithmetic on what surely are numbers
    static bool IsReckoning(const Fission::ScopeMap &map, const std::vector<bool> &numbers, const std::shared_ptr<Expression> &expression) {
        if (AsLiteral<NumberLiteralNode>(expression))
            return true;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression))
            return unary->op == "-" && IsReckoning(map, numbers, unary->operand);
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression))
            return ConstLocalMarker::IsArithmetic(binary->op) && IsReckoning(map, numbers, binary->left) && IsReckoning(map, numbers, binary->right);
        const uint32_t binding = expression ? map.Of(expression) : Fission::ScopeMap::kNone;
        return binding != Fission::ScopeMap::kNone && numbers[binding];
    }

    static bool IsList(const std::shared_ptr<Expression> &expression) {
        bool plain = AsLiteral<TableLiteralNode>(expression) != nullptr;
        if (plain)
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &item) { plain = plain && IsPlain(item); });
        return plain;
    }

    static bool IsSpent(const Fission::EffectModel &model, const std::shared_ptr<Expression> &value) {
        return IsPlain(value) && model.OfExpression(value).Unnoticed();
    }

    static bool IsPlain(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::LiteralValue)
            return expression->literalKind != LiteralNodeKind::Table && expression->literalKind != LiteralNodeKind::Vector;
        if (const auto *name = NodeAs<IdentifierExpressionNode>(expression))
            return name->identifier && !name->identifier->bIsGlobal;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression))
            return unary->op == "not " && IsPlain(unary->operand);
        const auto *binary = expression->nodeKind == ASTNodeKind::BinaryExpression ? static_cast<const BinaryExpressionNode *>(expression.get()) : nullptr;
        return binary && (binary->op == "and" || binary->op == "or") && IsPlain(binary->left) && IsPlain(binary->right);
    }
};
