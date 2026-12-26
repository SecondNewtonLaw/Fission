// Rebuilds a table literal that the lifter emitted as `local t = {}` followed by consecutive
// `t.field = value` stores. Storing consecutive fields into a fresh table has the same evaluation
// order as the constructor form, and the constructor lets the compiler use a constant table
// template (DUPTABLE) instead of NEWTABLE + SETTABLEKS per field.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/ReadPlace.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "LuauIdentifiers.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_set.hpp>

class TableConstructorRebuilder : public ASTRewriter {
  public:
    // `temporaries`: besides what surely was a constructor, only tables no local of the source need hold, those stored in a variable
    // already there or read once when whole
    explicit TableConstructorRebuilder(bool temporaries = false) : m_temporaries(temporaries) {}

    // whether a table took something in, or a name turned out to be no local of the source
    [[nodiscard]] bool Changed() const { return !m_removed.empty() || m_named; }

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        m_model.reset();
        m_map.reset();
        m_removed.clear();
        m_absorbed.clear();
        m_named = false;
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // a table comes before those it holds, so the inner ones are whole by its turn; `used`: the first statement below that is no temporary
        for (size_t index = stmts.size(), used = index; index-- > 0;) {
            const auto [name, literal] = CreationAt(stmts[index]);
            if (const uint32_t table = literal ? Map().Of(name) : ScopeMap::kNone; table != ScopeMap::kNone && index + 1 < stmts.size()) {
                const size_t before = stmts.size();
                size_t first = used;
                while (first < std::min(before, used + kLeadLimit) && !KeyOf(stmts[first], table) && !TailAt(stmts, first, table))
                    ++first;
                const bool joined = first < std::min(before, used + kLeadLimit) && Join(stmts, index, table, *literal);
                if (!joined && literal->expressions.empty() && (!m_temporaries || PassedOn(stmts, index, table)))
                    Rebuild(stmts, index, table, *literal);
                if (stmts.size() != before)
                    for (used = index + 1; used < stmts.size() && TemporaryAt(stmts[used]); ++used) {
                    }
            }
            if (!TemporaryAt(stmts[index]))
                used = index;
        }
    }

  private:
    using ScopeMap = Fission::ScopeMap;
    using Type = Fission::EffectModel::Type;

    // how many statements among a constructor's may be none of it
    static constexpr size_t kLeadLimit = 64;

    // a local given one value and read once
    struct Temporary {
        std::shared_ptr<Expression> value;
        const ScopeMap::Occurrence *read = nullptr;
        // its statement in the block
        size_t at = 0;
    };
    // one entry of a constructor that was written out: an item of its list, the list's open end, or a field
    struct Entry {
        // the statement that stores it, and the first of those that work it out
        size_t at, from;
        // how much of the list the statements ahead of it stored
        size_t stored;
        bool item;
        std::vector<Temporary> temporaries;
    };

    bool m_temporaries = false, m_named = false;
    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // The program before the first change. Values only move into the constructor just above them, so every name left means what it did.
    std::optional<ScopeMap> m_map;
    std::optional<Fission::EffectModel> m_model;
    uint32_t m_modelFunction = 0;
    // the map tells nodes apart by address, so none is freed
    std::vector<std::shared_ptr<Statement>> m_removed;
    // the stores a constructor took in
    boost::unordered_flat_set<const Statement *> m_absorbed;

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

    // The variable a statement gives a new table, declared by it or known to this function alone, and the table.
    std::pair<std::shared_ptr<Expression>, std::shared_ptr<TableLiteralNode>> CreationAt(const std::shared_ptr<Statement> &statement) {
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement); declaration && declaration->extraIdentifiers.empty())
            return {declaration->identifier, AsLiteral<TableLiteralNode>(declaration->value)};
        const auto *store = NodeAs<AssignmentStatementNode>(statement);
        auto literal = store && store->extraLeft.empty() && NodeAs<IdentifierExpressionNode>(store->left) ? AsLiteral<TableLiteralNode>(store->right) : nullptr;
        const uint32_t binding = literal ? Map().Of(store->left) : ScopeMap::kNone;
        if (binding == ScopeMap::kNone || !Map().IsPrivate(binding))
            return {};
        return {store->left, std::move(literal)};
    }

    // inside its own constructor the name would mean another variable, or what it held before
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

    // the open end of the table's list, packed into a local at `at` and moved into the table by the next statement: `table.pack(end)`
    std::shared_ptr<CallExpressionNode> TailAt(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at, uint32_t table) {
        const auto *packed = NodeAs<VariableDeclarationNode>(stmts[at]);
        const auto *moving = packed && packed->listTail && at + 1 < stmts.size() ? NodeAs<ExpressionStatementNode>(stmts[at + 1]) : nullptr;
        const auto *move = moving ? NodeAs<CallExpressionNode>(moving->expression) : nullptr;
        const auto pack = NodeCast<CallExpressionNode>(packed ? packed->value : nullptr);
        return move && move->arguments.size() == 5 && Map().Of(move->arguments.back()) == table && pack && pack->arguments.size() == 1 &&
                       !NamesTable(pack->arguments.front(), table)
                   ? pack
                   : nullptr;
    }

    // the name a statement TemporaryAt() takes declares
    static Identifier *NameAt(const std::shared_ptr<Statement> &statement) {
        const auto *declaration = NodeAs<VariableDeclarationNode>(statement);
        const auto expression = declaration ? nullptr : static_cast<ExpressionStatementNode *>(statement.get())->expression;
        const auto *call = NodeAs<CallExpressionNode>(expression);
        const auto &name = declaration ? declaration->identifier : call ? call->rets.front() : NodeAs<NameCallExpressionNode>(expression)->rets.front();
        return NodeAs<IdentifierExpressionNode>(name)->identifier.get();
    }

    std::optional<Temporary> TemporaryAt(const std::shared_ptr<Statement> &statement, uint32_t table = ScopeMap::kNone) {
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
        if (binding == ScopeMap::kNone || !map.IsPrivate(binding) || (table != ScopeMap::kNone && NamesTable(value, table)))
            return std::nullopt;
        // its declaration, then the read
        const auto &uses = map.Bindings()[binding].occurrences;
        const ScopeMap::Occurrence *read = nullptr;
        for (size_t use = 1; use < uses.size(); ++use) {
            const auto &occurrence = map.Occurrences()[uses[use]];
            if (m_absorbed.contains(occurrence.statement))
                continue;
            if (read)
                return std::nullopt;
            read = &occurrence;
        }
        return read && read->access == ScopeMap::Access::Read ? std::optional{Temporary{value, read, 0}} : std::nullopt;
    }

    static std::shared_ptr<Expression> MakeEntry(const std::shared_ptr<Expression> &key, const std::shared_ptr<Expression> &value) {
        // The lifter spells constant keys as `name = value` when the name is a legal identifier.
        if (const auto text = AsLiteral<StringLiteralNode>(key); text && Fission::IsValidLuauIdentifier(text->value))
            return Fission::MakeShared<BinaryExpressionNode>(
                "=", Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text->value)), value
            );
        return Fission::MakeShared<TableBinaryExpressionNode>("=", key, value);
    }

    // Luau compiles 1..32 named records as a DUPTABLE template and any other keyed constructor as a NEWTABLE
    // sized by its item count, so a table lifted from a NEWTABLE keeps its stores unless the constructor
    // would compile back to that same NEWTABLE. `numbered`: the room is for keys that are numbers, as unoptimized code makes it.
    static bool ReproducesNewTable(const TableLiteralNode &table, int32_t hashSize, int32_t arraySize, bool numbered = false) {
        if (hashSize < 0 || std::ranges::none_of(table.expressions, Fission::IsKeyedEntry) ||
            (arraySize > 0 && !std::ranges::all_of(table.expressions, Fission::IsKeyedEntry)))
            return true;
        const size_t count = table.expressions.size();
        size_t records = 0, indices = 0;
        for (const auto &entry : table.expressions) {
            const auto *keyed = NodeAs<TableBinaryExpressionNode>(entry);
            const auto *field = NodeAs<BinaryExpressionNode>(entry);
            if (!keyed && field && field->op == "=" && NodeAs<IdentifierExpressionNode>(field->left)) {
                ++records;
                continue;
            }
            const auto number = keyed ? AsLiteral<NumberLiteralNode>(keyed->left) : nullptr;
            if (arraySize == 0 && (!keyed || (!numbered && (number || AsLiteral<IntegerLiteralNode>(keyed->left)))))
                return false;
            indices += number && number->value == static_cast<double>(indices + 1);
        }
        if (records == count && count <= 32)
            return false;
        // keys counting up from 1 beside nothing but named fields are array items
        const bool counted = !numbered && indices > 0 && records + indices == count;
        const size_t hashed = counted ? records : count;
        int32_t encoded = hashed > 0;
        while (hashed > 0 && (size_t{1} << (encoded - 1)) < hashed)
            ++encoded;
        return encoded == hashSize && static_cast<size_t>(arraySize) == (counted ? indices : 0);
    }

    static bool IsPlainLiteral(const std::shared_ptr<Expression> &value) {
        const auto table = AsLiteral<TableLiteralNode>(value);
        return value && value->nodeKind == ASTNodeKind::LiteralValue && (!table || table->expressions.empty());
    }

    // Whether the table made at `index` goes to a variable already there, or is read whole once and otherwise only filled.
    bool PassedOn(const std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table) {
        if (!NodeAs<VariableDeclarationNode>(stmts[index]))
            return true;
        size_t reads = 0;
        for (const uint32_t use : Map().Bindings()[table].occurrences) {
            const auto &occurrence = Map().Occurrences()[use];
            reads += occurrence.access != ScopeMap::Access::Declare && occurrence.use != ScopeMap::Use::FieldWrite;
        }
        return Map().IsPrivate(table) &&
               (reads == 1 ||
                (reads == 2 && std::ranges::any_of(std::views::iota(index + 1, stmts.size()), [&](size_t at) { return TailAt(stmts, at, table) != nullptr; })));
    }

    // A table of up to 32 named fields and nothing else would come from a template: one with room made for them had its names in brackets.
    static void Bracket(std::vector<std::shared_ptr<Expression>> &entries) {
        const auto named = [](const std::shared_ptr<Expression> &entry) {
            return entry->nodeKind == ASTNodeKind::BinaryExpression && Fission::FieldName(entry).has_value();
        };
        if (entries.size() > 32 || !std::ranges::all_of(entries, named))
            return;
        for (auto &entry : entries)
            entry = Fission::MakeShared<TableBinaryExpressionNode>(
                "=", Fission::MakeShared<StringLiteralNode>(*Fission::FieldName(entry)), static_cast<BinaryExpressionNode *>(entry.get())->right
            );
    }

    // How many fields a constructor without a list had at most, more than half of them there; 0 where a source may have stored them one
    // by one. For those a compiler makes room only as it optimizes, and only in a local, by the names they are stored under.
    size_t RoomOf(const std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table, const TableLiteralNode &literal) {
        const int32_t encoded = literal.newTableHashSize;
        if (literal.newTableArraySize != 0 || encoded <= 0 || encoded >= 32)
            return literal.keyedBesideList;
        const auto first = std::find_if(stmts.begin() + static_cast<std::ptrdiff_t>(index) + 1, stmts.end(), [&](const auto &statement) {
            return KeyOf(statement, table) != nullptr;
        });
        const auto *store = first != stmts.end() ? NodeAs<AssignmentStatementNode>(*first) : nullptr;
        const auto *element = store ? NodeAs<IndexExpressionNode>(store->left) : nullptr;
        const auto *name = NodeAs<IdentifierExpressionNode>(CreationAt(stmts[index]).first);
        const size_t room = size_t{1} << (encoded - 1);
        const bool whole = (element && AsLiteral<StringLiteralNode>(element->right)) || (name && name->identifier && name->identifier->bTemporary);
        return whole || NamesStored(table, room / 2 + 1) <= room / 2 ? room : 0;
    }

    // how many stores to the table are of a name, up to `limit`
    size_t NamesStored(uint32_t table, size_t limit) {
        size_t names = 0;
        for (const uint32_t use : Map().Bindings()[table].occurrences) {
            const auto &occurrence = Map().Occurrences()[use];
            if (occurrence.use != ScopeMap::Use::FieldWrite)
                continue;
            const auto *store = occurrence.statement && occurrence.statement->nodeKind == ASTNodeKind::AssignmentStatement
                                    ? static_cast<const AssignmentStatementNode *>(occurrence.statement)
                                    : nullptr;
            const auto *member = store ? NodeAs<MemberExpressionNode>(store->left) : nullptr;
            const auto *element = store ? NodeAs<IndexExpressionNode>(store->left) : nullptr;
            names += AsLiteral<StringLiteralNode>(member ? member->key : element ? element->right : nullptr) != nullptr;
            if (names >= limit)
                break;
        }
        return names;
    }

    // The creation at `index` takes in the statements after it, up to `next`.
    void Absorb(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, size_t next, const std::shared_ptr<TableLiteralNode> &literal) {
        const auto from = stmts.begin() + static_cast<std::ptrdiff_t>(index), to = stmts.begin() + static_cast<std::ptrdiff_t>(next);
        std::shared_ptr<Statement> creation;
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(*from)) {
            auto copy = Fission::MakeShared<VariableDeclarationNode>(*declaration);
            copy->value = literal;
            creation = std::move(copy);
        } else {
            auto copy = Fission::MakeShared<AssignmentStatementNode>(*NodeAs<AssignmentStatementNode>(*from));
            copy->right = literal;
            creation = std::move(copy);
        }
        m_removed.insert(m_removed.end(), from, to);
        for (auto taken = from + 1; taken != to; ++taken)
            m_absorbed.insert(taken->get());
        *from = creation;
        stmts.erase(from + 1, to);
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

    // where the stores from `at` on end that a constructor wrote out, `at` for none: strings no loop makes, or keys going on over lines
    size_t WrittenOut(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at, uint32_t table) {
        const auto follows = [&](size_t index) {
            const auto before = AsLiteral<NumberLiteralNode>(KeyOf(stmts[index - 1], table)), key = AsLiteral<NumberLiteralNode>(KeyOf(stmts[index], table));
            const int32_t lines = stmts[index]->sourceLine - stmts[index - 1]->sourceLine;
            return before && key && key->value == before->value + 1 && (lines == 0 || lines == 1);
        };
        const auto text = [&](size_t index) { return AsLiteral<StringLiteralNode>(static_cast<AssignmentStatementNode *>(stmts[index].get())->right); };
        bool written = follows(at) && stmts[at]->sourceLine != stmts[at - 1]->sourceLine;
        size_t end = at + 1;
        for (; end < stmts.size() && follows(end); ++end) {
            const auto before = text(end - 1), after = text(end);
            written = written || stmts[end]->sourceLine != stmts[end - 1]->sourceLine || (before && after && before->value != after->value);
        }
        return written ? end : at;
    }

    static std::shared_ptr<Expression> Unadjusted(const std::shared_ptr<Expression> &expression) {
        const auto open = [&]<typename Node>(const Node *node) -> std::shared_ptr<Expression> {
            if (!node || !node->bAdjustToOne)
                return expression;
            auto copy = Fission::MakeShared<Node>(*node);
            copy->bAdjustToOne = false;
            return copy;
        };
        if (const auto *call = NodeAs<CallExpressionNode>(expression))
            return open(call);
        if (const auto *call = NodeAs<NameCallExpressionNode>(expression))
            return open(call);
        return open(NodeAs<VarArgExpression>(expression));
    }

    // Adds an entry at the end, or in the slot the template left for its field when nothing behind that has to wait for it.
    static void Place(std::vector<std::shared_ptr<Expression>> &entries, std::set<std::string> &unfilled, const std::shared_ptr<Expression> &entry) {
        const auto name = Fission::FieldName(entry);
        const auto slot = name && unfilled.erase(*name) != 0 ? std::ranges::find(entries, name, Fission::FieldName) : entries.end();
        const auto waits = [](const std::shared_ptr<Expression> &other) {
            return !IsPlainLiteral(Fission::IsKeyedEntry(other) ? static_cast<BinaryExpressionNode *>(other.get())->right : other);
        };
        if (slot != entries.end() && std::none_of(slot + 1, entries.end(), waits)) {
            *slot = entry;
            return;
        }
        if (slot != entries.end())
            entries.erase(slot);
        entries.push_back(entry);
    }

    // Only a constructor ends in SETLIST, and only one names fields in a template, so all from a table's creation to its last SETLIST or
    // template field is one constructor, its entries worked out in their order: list items wait in registers until the next field, which
    // is stored at once. Puts the entries written out below back. What stands among them and is no part of the table, a value two entries
    // share or the code of a call written out, goes ahead of it.
    bool Join(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table, const TableLiteralNode &literal) {
        // values worked out before the place they are read at could be
        std::vector<size_t> early;
        for (size_t round = 0; round < kLeadLimit; ++round) {
            const size_t known = early.size();
            if (Join(stmts, index, table, literal, early))
                return true;
            if (early.size() == known)
                break;
        }
        return false;
    }

    // Adds to `early` the temporaries that keep it from being whole.
    bool Join(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table, const TableLiteralNode &literal, std::vector<size_t> &early) {
        const auto positional = [](const std::shared_ptr<Expression> &entry) { return !Fission::IsKeyedEntry(entry); };
        const auto held = static_cast<size_t>(std::ranges::count_if(literal.expressions, positional));
        if (!literal.expressions.empty() && positional(literal.expressions.back()) && Fission::IsMultiValue(literal.expressions.back()))
            return false;

        std::vector<Entry> entries;
        std::vector<std::pair<size_t, Temporary>> waiting;
        size_t items = held, keyed = literal.expressions.size() - held, end = 0, kept = 0, fields = 0;
        const size_t room = RoomOf(stmts, index, table, literal);
        const bool unlisted = literal.newTableHashSize > 0 && literal.newTableArraySize == 0;
        auto unfilled = literal.unfilled;
        // nobody names a field twice in one constructor
        std::set<std::string> given;
        for (const auto &entry : literal.expressions)
            if (const auto name = Fission::FieldName(entry); name && !unfilled.contains(*name))
                given.insert(*name);
        const auto &model = ModelOf(table);
        std::vector<size_t> ahead;
        size_t placed = 0;
        std::vector<Fission::Effects> passed;
        size_t steps = size_t{1} << 12;
        // a temporary it cannot pass has to go ahead of it: `early` grows
        const auto goesAhead = [&](size_t at) {
            const auto kind = stmts[at]->nodeKind;
            if (kind == ASTNodeKind::Comment)
                return true;
            if (ahead.size() == kLeadLimit || Uses(stmts[at], table) ||
                (kind != ASTNodeKind::VariableDeclaration && kind != ASTNodeKind::ExpressionStatement && kind != ASTNodeKind::IfStatement &&
                 kind != ASTNodeKind::AssignmentStatement))
                return false;
            const auto moved = model.OfStatement(stmts[at]);
            if (moved.leaves)
                return false;
            if (passed.empty())
                for (const auto &entry : literal.expressions)
                    passed.push_back(model.OfExpression(Fission::FieldName(entry) ? static_cast<BinaryExpressionNode *>(entry.get())->right : entry));
            for (; placed < entries.size(); ++placed) {
                if (const auto key = KeyOf(stmts[entries[placed].at], table)) {
                    passed.push_back(model.OfExpression(key));
                    // nil is no key
                    passed.back().raises |= key->nodeKind != ASTNodeKind::LiteralValue;
                }
                if (const auto *store = NodeAs<AssignmentStatementNode>(stmts[entries[placed].at]))
                    passed.push_back(model.OfExpression(store->right));
            }
            const size_t settled = early.size();
            const auto passes = [&](const Temporary &temporary) {
                --steps;
                if (!Fission::MaySwap(model.OfExpression(temporary.value), moved))
                    early.push_back(temporary.at);
            };
            steps -= std::min(steps, passed.size());
            if (!std::ranges::all_of(passed, [&](const auto &effect) { return Fission::MaySwap(effect, moved); }))
                return false;
            for (const auto &temporary : waiting)
                if (steps > 0)
                    passes(temporary.second);
            for (const auto &entry : entries)
                for (const auto &temporary : entry.temporaries)
                    if (steps > 0)
                        passes(temporary);
            return steps > 0 && early.size() == settled && MayStandAbove(stmts[at], stmts[index]);
        };
        std::shared_ptr<CallExpressionNode> tail;
        const auto enter = [&](size_t at, bool item) {
            Entry entry{at, at, items, item, {}};
            std::erase_if(waiting, [&](const auto &temporary) {
                if (temporary.second.read->statement != stmts[at].get())
                    return false;
                if (entry.temporaries.empty())
                    entry.from = temporary.first;
                entry.temporaries.push_back(temporary.second);
                return true;
            });
            entries.push_back(std::move(entry));
        };
        for (size_t at = index + 1; at < stmts.size() && !tail; ++at) {
            if (tail = TailAt(stmts, at, table); tail) {
                if (static_cast<VariableDeclarationNode *>(stmts[at].get())->listTail != static_cast<int32_t>(items + 1))
                    return false;
                enter(at, true);
                end = at + 2;
                kept = entries.size();
            } else if (std::ranges::contains(early, at)) {
                if (!goesAhead(at))
                    return false;
                ahead.push_back(at);
            } else if (auto temporary = TemporaryAt(stmts[at], table)) {
                temporary->at = at;
                waiting.emplace_back(at, *temporary);
            } else if (const auto key = FieldAt(stmts[at], table)) {
                const bool item = static_cast<AssignmentStatementNode *>(stmts[at].get())->bListItem;
                if (const auto position = AsLiteral<NumberLiteralNode>(key); item && (!position || position->value != static_cast<double>(items + 1)))
                    break;
                enter(at, item);
                const auto name = AsLiteral<StringLiteralNode>(key);
                keyed += !item;
                const bool again = !item && name && !given.insert(name->value).second;
                if (item || (!again && name && unfilled.erase(name->value)) || (!again && (items > 0 || unlisted) && keyed <= room)) {
                    items += item;
                    fields = keyed;
                    end = at + 1;
                    kept = entries.size();
                }
            } else if (const size_t settled = early.size(); goesAhead(at)) {
                ahead.push_back(at);
            } else if (early.size() != settled) {
                return false;
            } else {
                break;
            }
        }
        for (size_t dropped = kept; dropped < entries.size(); ++dropped)
            for (const auto &temporary : entries[dropped].temporaries)
                waiting.emplace_back(temporary.at, temporary);
        entries.resize(kept);
        // no local of the source is declared inside a constructor, so what is left goes into what reads it
        bool left = false;
        for (const auto &temporary : waiting)
            if (temporary.first < end) {
                left = true;
                auto &name = *NameAt(stmts[temporary.first]);
                if (!name.bTemporary || name.bHeldRegister || name.bCopiedMerge)
                    m_named = true;
                else
                    early.push_back(temporary.first);
                name.bTemporary = true;
                name.bHeldRegister = name.bCopiedMerge = false;
            }
        if (!end || left || (unlisted && items == 0 && (fields <= room / 2 || StoredPast(stmts[end - 1], table))))
            return false;

        // an item with nothing left of its own stands anywhere before the next one
        size_t next = end;
        for (auto &entry : entries | std::views::reverse)
            if (entry.item) {
                if (entry.temporaries.empty())
                    entry.from = std::min(entry.from, next);
                else if (entry.from > next)
                    return false;
                next = entry.from;
            }

        std::erase_if(ahead, [&](size_t at) { return at >= end; });
        const auto places = [&](size_t at) -> std::vector<std::shared_ptr<Expression> *> {
            if (auto *declaration = NodeAs<VariableDeclarationNode>(stmts[at]))
                return {&NodeAs<CallExpressionNode>(declaration->value)->arguments.front()};
            auto *store = static_cast<AssignmentStatementNode *>(stmts[at].get());
            return {&store->left, &store->right};
        };
        std::vector<std::optional<Fission::Effects>> effects(end - index);
        const auto effectOf = [&](size_t at) -> const Fission::Effects & {
            auto &known = effects[at - index];
            if (!known)
                known = model.OfStatement(stmts[at]);
            return *known;
        };
        std::vector<bool> stores(end - index);
        for (const auto &entry : entries)
            stores[entry.at - index] = entry.item;
        std::vector<std::pair<std::shared_ptr<Expression> *, std::shared_ptr<Expression>>> moves;
        size_t fuel = size_t{1} << 16;
        for (const auto &entry : entries) {
            uint32_t last = 0;
            // the call packing the list's open end goes with it
            const auto reader = NodeAs<VariableDeclarationNode>(stmts[entry.at])
                                    ? std::shared_ptr<Statement>(Fission::MakeShared<ExpressionStatementNode>(*places(entry.at).front()))
                                    : stmts[entry.at];
            for (const auto &[value, read, at] : entry.temporaries) {
                Fission::ReadPlace place;
                const auto expressions = places(entry.at);
                if (read->at <= last || std::ranges::none_of(expressions, [&](auto *expression) { return Fission::FindRead(*expression, read->node, place); }))
                    return false;
                last = read->at;
                const auto moved = model.OfExpression(value);
                const auto arrival = model.Before(reader, place.slot->get(), model.IsRegisterLocal(value));
                if (!arrival || (arrival->conditional && !moved.Unnoticed()) || !Fission::MaySwap(moved, arrival->before)) {
                    early.push_back(at);
                    return false;
                }
                moves.emplace_back(place.slot, place.last ? Fission::AdjustedToOne(value) : value);
            }
            // the rest of it now runs ahead of what stood between
            size_t crossed = entry.from;
            for (size_t own = entry.temporaries.size(); own > 0; ++crossed)
                own -= !std::ranges::contains(ahead, crossed);
            if (crossed >= entry.at)
                continue;
            const auto rest = model.OfExpression(*places(entry.at).back());
            for (size_t at = crossed; at < entry.at; ++at)
                if (!stores[at - index] && !std::ranges::contains(ahead, at) && (fuel-- == 0 || !Fission::MaySwap(rest, effectOf(at))))
                    return false;
        }

        std::vector<const Entry *> order;
        for (const auto &entry : entries)
            order.push_back(&entry);
        std::ranges::stable_sort(order, {}, &Entry::from);
        // a constructor stores the items ahead of a field before it
        size_t listed = held;
        for (const auto *entry : order) {
            if (entry->item) {
                ++listed;
                continue;
            }
            if (entry->stored != listed && !IsOutside(KeyOf(stmts[entry->at], table), std::max(entry->stored, listed), model))
                return false;
        }

        for (const auto &[slot, value] : moves) {
            m_removed.push_back(*slot);
            *slot = value;
        }
        const auto built = Fission::MakeShared<TableLiteralNode>();
        built->unfilled = std::move(unfilled);
        for (const auto &entry : literal.expressions)
            built->expressions.push_back(Unadjusted(entry));
        auto open = literal.unfilled;
        for (const auto *entry : order) {
            const auto &value = *places(entry->at).back();
            const auto key = entry->item ? nullptr : KeyOf(stmts[entry->at], table);
            Place(built->expressions, open, key ? MakeEntry(key, value) : value);
        }
        if (unlisted)
            Bracket(built->expressions);
        if (!tail && positional(built->expressions.back()))
            built->expressions.back() = Fission::AdjustedToOne(built->expressions.back());
        std::vector<std::shared_ptr<Statement>> leading;
        for (const size_t at : ahead | std::views::reverse) {
            leading.insert(leading.begin(), stmts[at]);
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at));
        }
        Absorb(stmts, index, end - ahead.size(), built);
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index), leading.begin(), leading.end());
        return true;
    }

    // Whether what `statement` declares hides nothing named from `first` on; a local that would takes another name.
    bool MayStandAbove(const std::shared_ptr<Statement> &statement, const std::shared_ptr<Statement> &first) {
        const auto above = Map().SpanOf(first.get()), own = Map().SpanOf(statement.get());
        if (!above || !own)
            return false;
        const auto clears = [&](const std::shared_ptr<Expression> &name) {
            const uint32_t binding = Map().Of(name);
            if (binding == ScopeMap::kNone)
                return false;
            const std::string old = Map().Bindings()[binding].name;
            if (!Map().Spells(old, {above->begin, own->begin}))
                return true;
            const ScopeMap::Span scope{above->begin, Map().Bindings()[binding].end};
            for (int number = 2; number < 64; ++number)
                if (const std::string other = old + "_" + std::to_string(number); !m_map->Spells(other, scope) && m_map->Rename(binding, other))
                    return true;
            return false;
        };
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement))
            return clears(declaration->identifier) && std::ranges::all_of(declaration->extraIdentifiers, clears);
        if (!NodeAs<ExpressionStatementNode>(statement))
            return true;
        const auto &expression = static_cast<ExpressionStatementNode *>(statement.get())->expression;
        const auto results = [&](const auto *call) { return !call || !call->bIsLocalDeclaration || std::ranges::all_of(call->rets, clears); };
        return results(NodeAs<CallExpressionNode>(expression)) && results(NodeAs<NameCallExpressionNode>(expression));
    }

    bool StoredPast(const std::shared_ptr<Statement> &statement, uint32_t table) {
        const auto span = Map().SpanOf(statement.get());
        return !span || std::ranges::any_of(Map().Bindings()[table].occurrences, [&](uint32_t use) {
            const auto &occurrence = Map().Occurrences()[use];
            return occurrence.use == ScopeMap::Use::FieldWrite && occurrence.at >= span->end;
        });
    }

    bool Uses(const std::shared_ptr<Statement> &statement, uint32_t table) {
        const auto span = Map().SpanOf(statement.get());
        return !span || std::ranges::any_of(Map().Bindings()[table].occurrences, [&](uint32_t use) {
            const uint32_t at = Map().Occurrences()[use].at;
            return at >= span->begin && at < span->end;
        });
    }

    // whether the key can name none of the first `items` positions, which a constructor fills last
    static bool IsOutside(const std::shared_ptr<Expression> &key, size_t items, const Fission::EffectModel &model) {
        if (const auto number = AsLiteral<NumberLiteralNode>(key))
            return number->value < 1 || number->value > static_cast<double>(items);
        const Type type = model.TypeOf(key);
        return type == Type::Boolean || type == Type::String || type == Type::Vector || type == Type::Table || type == Type::Function;
    }

    void Rebuild(std::vector<std::shared_ptr<Statement>> &stmts, size_t index, uint32_t table, const TableLiteralNode &literal) {
        const auto &model = ModelOf(table);
        const auto built = Fission::MakeShared<TableLiteralNode>();
        auto &entries = built->expressions;
        // how many entries, the first ones, have no key
        size_t items = 0;
        size_t next = index + 1, written = next;
        // where each entry's store ends
        std::vector<size_t> ends;
        const size_t room = RoomOf(stmts, index, table, literal);
        const bool roomy = room > 0 && literal.newTableArraySize == 0;
        while (next < stmts.size()) {
            // `local v = expr; t.k = v` is the same field as `t.k = expr`
            const bool staged = next + 1 < stmts.size() && NodeAs<VariableDeclarationNode>(stmts[next]);
            const size_t at = staged ? next + 1 : next;
            const auto key = FieldAt(stmts[at], table);
            if (!key)
                break;
            if (!staged && !roomy && at >= written && UnrolledCopy(stmts, at, *stmts[index], table) && (written = WrittenOut(stmts, at, table)) == at)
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
            ends.push_back(next);
        }
        // `local t = {[1] = a}; t[2] = b`: the table was made for the first of the stores only
        const auto shorten = [&] {
            entries.pop_back();
            items = (std::min)(items, entries.size());
            next = ends[entries.size() - 1];
        };
        if (roomy) {
            while (literal.newTableHashSize > 0 && entries.size() > room)
                shorten();
            if (next > index + 1 && entries.size() <= room / 2 && StoredPast(stmts[next - 1], table))
                return;
            Bracket(entries);
        } else if (entries.size() <= 256) {
            while (entries.size() > 1 && !ReproducesNewTable(*built, literal.newTableHashSize, literal.newTableArraySize))
                shorten();
        }
        if (entries.empty() || !ReproducesNewTable(*built, literal.newTableHashSize, literal.newTableArraySize, roomy))
            return;
        // the SETLIST stored one value of a call it ended on; a constructor would spread it
        if (items == entries.size())
            entries.back() = Fission::AdjustedToOne(entries.back());
        Absorb(stmts, index, next, built);
    }
};
