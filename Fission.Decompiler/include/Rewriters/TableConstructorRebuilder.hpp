// Rebuilds a table literal that the lifter emitted as `local t = {}` followed by consecutive
// `t.field = value` stores. Storing consecutive fields into a fresh table has the same evaluation
// order as the constructor form, and the constructor lets the compiler use a constant table
// template (DUPTABLE) instead of NEWTABLE + SETTABLEKS per field.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/ReadPlace.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "FissionAllocator.hpp"
#include "LuauIdentifiers.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

class TableConstructorRebuilder : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        m_model.reset();
        m_map.reset();
        m_removed.clear();
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t index = 0; index + 1 < stmts.size(); ++index) {
            const auto *declaration = NodeAs<VariableDeclarationNode>(stmts[index]);
            const auto literal = declaration && declaration->extraIdentifiers.empty() ? AsLiteral<TableLiteralNode>(declaration->value) : nullptr;
            const uint32_t table = literal ? Map().Of(declaration->identifier) : ScopeMap::kNone;
            if (table == ScopeMap::kNone)
                continue;
            if (literal->expressions.empty()) {
                InlineListTemporaries(stmts, index, table);
                Rebuild(stmts, index, table, literal->newTableHashSize);
            } else {
                FillTemplateSlots(stmts, index, table, *literal);
            }
        }
    }

  private:
    using ScopeMap = Fission::ScopeMap;
    using Type = Fission::EffectModel::Type;

    // a local given one value and read once
    struct Temporary {
        std::shared_ptr<Expression> value;
        const ScopeMap::Occurrence *read = nullptr;
    };

    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // The program before the first change. Values only move into the constructor just above them, so every name left means what it did.
    std::optional<ScopeMap> m_map;
    std::optional<Fission::EffectModel> m_model;
    uint32_t m_modelFunction = 0;
    // the map tells nodes apart by address, so none is freed
    std::vector<std::shared_ptr<Statement>> m_removed;

    const ScopeMap &Map() {
        if (!m_map)
            m_map.emplace(*m_root);
        return *m_map;
    }

    // for the code of the function that declares the table
    const Fission::EffectModel &ModelOf(uint32_t table) {
        const uint32_t function = Map().Bindings()[table].function;
        if (!m_model || m_modelFunction != function) {
            m_model.emplace(Map(), function);
            m_modelFunction = function;
        }
        return *m_model;
    }

    // inside its own constructor the name would mean another variable
    bool NamesTable(const std::shared_ptr<Expression> &expression, uint32_t table) {
        return DeclarationHoister::ExpressionMentions(expression, Map().Bindings()[table].name);
    }

    // the key of `table[key] = value` or `table.key = value`
    std::shared_ptr<Expression> KeyOf(const std::shared_ptr<Statement> &statement, uint32_t table) {
        const auto *store = NodeAs<AssignmentStatementNode>(statement);
        if (!store || !store->right || !store->extraLeft.empty())
            return nullptr;
        if (const auto *member = NodeAs<MemberExpressionNode>(store->left))
            return Map().Of(member->table) == table ? member->key : nullptr;
        const auto *element = NodeAs<IndexExpressionNode>(store->left);
        return element && Map().Of(element->left) == table ? element->right : nullptr;
    }

    // the same, for a store the constructor can hold
    std::shared_ptr<Expression> FieldAt(const std::shared_ptr<Statement> &statement, uint32_t table) {
        const auto key = KeyOf(statement, table);
        return key && !NamesTable(key, table) && !NamesTable(static_cast<AssignmentStatementNode *>(statement.get())->right, table) ? key : nullptr;
    }

    std::optional<Temporary> TemporaryAt(const std::shared_ptr<Statement> &statement, uint32_t table) {
        std::shared_ptr<Expression> name, value;
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            if (declaration->type || declaration->bExported || !declaration->extraIdentifiers.empty())
                return std::nullopt;
            name = declaration->identifier;
            value = declaration->value;
        } else if (const auto *expression = NodeAs<ExpressionStatementNode>(statement)) {
            const auto take = [&](const auto &call) {
                if (!call.bIsLocalDeclaration || call.rets.size() != 1)
                    return;
                name = call.rets.front();
                value = Fission::WithoutResults(expression->expression);
            };
            if (const auto *call = NodeAs<CallExpressionNode>(expression->expression); call && !call->bSpreadsVarArgs)
                take(*call);
            else if (const auto *method = NodeAs<NameCallExpressionNode>(expression->expression))
                take(*method);
        }
        const auto &map = Map();
        const uint32_t binding = value ? map.Of(name) : ScopeMap::kNone;
        if (binding == ScopeMap::kNone || !map.IsPrivate(binding) || NamesTable(value, table))
            return std::nullopt;
        // its declaration, then the read
        const auto &uses = map.Bindings()[binding].occurrences;
        const auto *read = uses.size() == 2 ? &map.Occurrences()[uses.back()] : nullptr;
        return read && read->access == ScopeMap::Access::Read ? std::optional{Temporary{value, read}} : std::nullopt;
    }

    static std::shared_ptr<Expression> MakeEntry(const std::shared_ptr<Expression> &key, const std::shared_ptr<Expression> &value) {
        // The lifter spells constant keys as `name = value` when the name is a legal identifier.
        if (const auto text = AsLiteral<StringLiteralNode>(key); text && Fission::IsValidLuauIdentifier(text->value))
            return Fission::MakeShared<BinaryExpressionNode>(
                "=", Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text->value)), value
            );
        return Fission::MakeShared<TableBinaryExpressionNode>("=", key, value);
    }

    static bool IsKeyed(const std::shared_ptr<Expression> &entry) {
        const auto *field = NodeAs<BinaryExpressionNode>(entry);
        return field && field->op == "=";
    }

    // the string a constructor's entry is stored under, if it is one
    static std::optional<std::string> FieldName(const std::shared_ptr<Expression> &entry) {
        if (!IsKeyed(entry))
            return std::nullopt;
        const auto &key = static_cast<BinaryExpressionNode *>(entry.get())->left;
        if (const auto text = AsLiteral<StringLiteralNode>(key))
            return text->value;
        const auto *name = entry->nodeKind == ASTNodeKind::BinaryExpression ? NodeAs<IdentifierExpressionNode>(key) : nullptr;
        return name && name->identifier ? std::optional{name->identifier->name} : std::nullopt;
    }

    // Luau compiles 1..32 named records as a DUPTABLE template and any other keyed constructor as a NEWTABLE
    // sized by its item count, so a table lifted from a NEWTABLE keeps its stores unless the constructor
    // would compile back to that same NEWTABLE.
    static bool ReproducesNewTable(const TableLiteralNode &table, int32_t hashSize) {
        if (hashSize < 0 || std::ranges::none_of(table.expressions, IsKeyed))
            return true;
        bool records = true;
        for (const auto &entry : table.expressions) {
            const auto *keyed = NodeAs<TableBinaryExpressionNode>(entry);
            const auto *field = NodeAs<BinaryExpressionNode>(entry);
            if (!keyed && field && field->op == "=" && NodeAs<IdentifierExpressionNode>(field->left))
                continue;
            if (!keyed || AsLiteral<NumberLiteralNode>(keyed->left) || AsLiteral<IntegerLiteralNode>(keyed->left))
                return false;
            records = false;
        }
        const size_t count = table.expressions.size();
        if (records && count <= 32)
            return false;
        int32_t encoded = 1;
        while ((size_t{1} << (encoded - 1)) < count)
            ++encoded;
        return encoded == hashSize;
    }

    static bool IsPlainLiteral(const std::shared_ptr<Expression> &value) {
        const auto table = AsLiteral<TableLiteralNode>(value);
        return value && value->nodeKind == ASTNodeKind::LiteralValue && (!table || table->expressions.empty());
    }

    // The declaration at `index` takes in the statements after it, up to `next`.
    void Absorb(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, size_t next, const std::shared_ptr<TableLiteralNode> &literal) {
        const auto from = stmts.begin() + static_cast<std::ptrdiff_t>(index), to = stmts.begin() + static_cast<std::ptrdiff_t>(next);
        const auto declaration = Fission::MakeShared<VariableDeclarationNode>(*NodeAs<VariableDeclarationNode>(*from));
        declaration->value = literal;
        m_removed.insert(m_removed.end(), from, to);
        *from = declaration;
        stmts.erase(from + 1, to);
    }

    // A template constructor keeps `key = nil` for a field whose value needed control flow; the store right after it is that field.
    // The entries behind it must be literals of other fields, which are the same before and after the value.
    void FillTemplateSlots(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table, const TableLiteralNode &literal) {
        std::shared_ptr<TableLiteralNode> filled;
        size_t next = index + 1;
        for (; next < stmts.size(); ++next) {
            const auto key = FieldAt(stmts[next], table);
            const auto name = AsLiteral<StringLiteralNode>(key);
            if (!name)
                break;
            if (!filled)
                filled = Fission::MakeShared<TableLiteralNode>(literal);
            auto &entries = filled->expressions;
            const auto slot = std::ranges::find_if(entries, [&](const std::shared_ptr<Expression> &entry) {
                return FieldName(entry) == name->value && AsLiteral<NilLiteralNode>(static_cast<BinaryExpressionNode *>(entry.get())->right);
            });
            if (slot == entries.end() || !std::all_of(slot + 1, entries.end(), [&](const std::shared_ptr<Expression> &entry) {
                    const auto other = FieldName(entry);
                    return other && *other != name->value && IsPlainLiteral(static_cast<BinaryExpressionNode *>(entry.get())->right);
                }))
                break;
            *slot = MakeEntry(key, static_cast<AssignmentStatementNode *>(stmts[next].get())->right);
        }
        if (next > index + 1)
            Absorb(stmts, index, next, filled);
    }

    // an unrolled loop's copies store integer keys from one body line, below the table and the loop header; LoopReroller folds them back
    bool UnrolledCopy(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at, const Statement &declaration, uint32_t table) {
        const int32_t line = stmts[at]->sourceLine;
        const auto copies = [&](const std::shared_ptr<Statement> &statement) {
            const auto *store = NodeAs<AssignmentStatementNode>(statement);
            return store && !store->bListItem && store->sourceLine == line && AsLiteral<NumberLiteralNode>(KeyOf(statement, table)) != nullptr;
        };
        if (line < 0 || declaration.sourceLine < 0 || line <= declaration.sourceLine + 1 || !copies(stmts[at]))
            return false;
        for (size_t later = at + 1; later < stmts.size() && later <= at + 2; ++later)
            if (copies(stmts[later]))
                return true;
        return false;
    }

    // Everything the lifter left between a list's table and its SETLIST items is item work, evaluated in item order: temporaries the
    // items read once each, in order, go back into them.
    void InlineListTemporaries(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table) {
        std::vector<Temporary> temporaries;
        size_t at = index + 1;
        for (; at < stmts.size(); ++at) {
            const auto temporary = TemporaryAt(stmts[at], table);
            if (!temporary)
                break;
            temporaries.push_back(*temporary);
        }
        const size_t items = at;
        for (; at < stmts.size(); ++at) {
            const auto position = AsLiteral<NumberLiteralNode>(FieldAt(stmts[at], table));
            if (!position || position->value != static_cast<double>(at - items + 1) || !static_cast<AssignmentStatementNode *>(stmts[at].get())->bListItem)
                break;
        }
        const size_t end = at;
        if (temporaries.empty() || end == items)
            return;

        const auto &model = ModelOf(table);
        // what the items before `item` run, which a value read in it comes after once moved
        std::vector<Fission::Effects> earlier;
        std::vector<std::pair<std::shared_ptr<Expression> *, std::shared_ptr<Expression>>> moves;
        size_t item = items;
        uint32_t last = 0;
        for (const auto &[value, read] : temporaries) {
            if (read->at <= last)
                return;
            last = read->at;
            for (; item < end && stmts[item].get() != read->statement; ++item)
                earlier.push_back(model.OfExpression(static_cast<AssignmentStatementNode *>(stmts[item].get())->right));
            Fission::ReadPlace place;
            if (item == end || !Fission::FindRead(static_cast<AssignmentStatementNode *>(stmts[item].get())->right, read->node, place))
                return;
            const auto moved = model.OfExpression(value);
            const auto arrival = model.Before(stmts[item], place.slot->get(), model.IsRegisterLocal(value));
            if (!arrival || (arrival->conditional && !moved.Unnoticed()) || !Fission::MaySwap(moved, arrival->before) ||
                !std::ranges::all_of(earlier, [&](const Fission::Effects &effects) { return Fission::MaySwap(moved, effects); }))
                return;
            moves.emplace_back(place.slot, place.last ? Fission::AdjustedToOne(value) : value);
        }
        for (const auto &[slot, value] : moves) {
            m_removed.push_back(*slot);
            *slot = value;
        }
        const auto from = stmts.begin() + static_cast<std::ptrdiff_t>(index + 1), to = stmts.begin() + static_cast<std::ptrdiff_t>(items);
        m_removed.insert(m_removed.end(), from, to);
        stmts.erase(from, to);
    }

    // whether the key can name none of the first `items` positions, which a constructor fills last
    static bool IsOutside(const std::shared_ptr<Expression> &key, size_t items, const Fission::EffectModel &model) {
        if (const auto number = AsLiteral<NumberLiteralNode>(key))
            return number->value < 1 || number->value > static_cast<double>(items);
        const Type type = model.TypeOf(key);
        return type == Type::Boolean || type == Type::String || type == Type::Vector || type == Type::Table || type == Type::Function;
    }

    void Rebuild(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table, int32_t hashSize) {
        const auto &model = ModelOf(table);
        const auto built = Fission::MakeShared<TableLiteralNode>();
        auto &entries = built->expressions;
        // how many entries, the first ones, have no key
        size_t items = 0;
        size_t next = index + 1;
        while (next < stmts.size()) {
            // `local v = expr; t.k = v` is the same field as `t.k = expr`
            const bool staged = next + 1 < stmts.size() && NodeAs<VariableDeclarationNode>(stmts[next]);
            const size_t at = staged ? next + 1 : next;
            const auto key = FieldAt(stmts[at], table);
            if (!key || (!staged && UnrolledCopy(stmts, at, *stmts[index], table)))
                break;
            const auto *store = static_cast<AssignmentStatementNode *>(stmts[at].get());
            auto value = store->right;
            if (staged) {
                const auto temporary = TemporaryAt(stmts[next], table);
                // the constructor runs the key first
                if (!temporary || temporary->read->node != value.get() || !Fission::MaySwap(model.OfExpression(temporary->value), model.OfExpression(key)))
                    break;
                value = temporary->value;
            }
            // list items stored in order rebuild the list the compiler wrote with SETLIST
            const auto position = AsLiteral<NumberLiteralNode>(key);
            if (store->bListItem && position && items == entries.size() && position->value == static_cast<double>(items + 1)) {
                entries.push_back(value);
                ++items;
            } else if (items == 0 || IsOutside(key, items, model)) {
                entries.push_back(MakeEntry(key, value));
            } else {
                break;
            }
            next = at + 1;
        }
        if (entries.empty() || !ReproducesNewTable(*built, hashSize))
            return;
        // the SETLIST stored one value of a call it ended on; a constructor would spread it
        if (items == entries.size())
            entries.back() = Fission::AdjustedToOne(entries.back());
        Absorb(stmts, index, next, built);
    }
};
