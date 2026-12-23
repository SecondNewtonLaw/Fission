//
// Created by Dottik on 25/9/2026.
//

// Writes the table a chunk fills and returns frozen as the `export` declarations it was compiled from. Everything is decided before
// the tree changes: each key becomes a local, so no other variable of that name may read or be read in its place.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "LuauIdentifiers.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ExportDeclarationRewriter {
  public:
    static void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        if (statements.empty() || !FrozenTable(statements.back()))
            return;
        ExportDeclarationRewriter rewriter{statements};
        if (rewriter.Decide())
            rewriter.Apply();
    }

  private:
    using Statements = std::vector<std::shared_ptr<Statement>>;
    using Map = Fission::ScopeMap;

    // where a key's declaration comes from: its entry in the table, the assignment first giving it, or a function statement
    enum class Form : uint8_t { Entry, Value, Function };

    struct Key {
        std::string name;
        Form form = Form::Entry;
        // the statement its declaration takes the place of
        size_t at = 0;
        std::shared_ptr<Expression> value; // of the entry, if there is one
        std::optional<size_t> firstStore;  // top-level assignments only
        std::optional<size_t> folded;      // the assignment whose value the entry's declaration takes
        uint32_t source = Map::kNone;      // the local function the key is another name of
        uint32_t alias = Map::kNone;       // a variable always holding what the key holds
        uint32_t from = 0;                 // the point its declaration is in force from
        std::vector<size_t> uses;
    };

    // `T.key` where the program spells it
    struct Member {
        std::shared_ptr<Expression> *slot;
        std::string key;
        uint32_t at;
        uint32_t function;
        bool stored;
    };

    Statements &m_statements;
    Map m_map;
    uint32_t m_exports = Map::kNone;
    size_t m_table = 0;
    size_t m_entries = 0; // the first keys are the table's, in its order
    std::vector<Key> m_keys;
    std::unordered_map<std::string, size_t> m_index;
    std::vector<Member> m_members; // by point
    std::unordered_map<const Statement *, size_t> m_positions;
    std::unordered_set<size_t> m_dropped;

    explicit ExportDeclarationRewriter(Statements &statements) : m_statements(statements), m_map(ScopeAwareRenamer::Resolve(statements)) {
        for (size_t index = 0; index < statements.size(); ++index)
            m_positions.emplace(statements[index].get(), index);
    }

    // `T` of a final `return table.freeze(T)`
    static std::shared_ptr<Expression> FrozenTable(const std::shared_ptr<Statement> &last) {
        const auto *ret = NodeAs<ReturnStatementNode>(last);
        const auto *call = ret && ret->returnValues.size() == 1 ? NodeAs<CallExpressionNode>(ret->returnValues.front()) : nullptr;
        const auto *freeze = call ? NodeAs<MemberExpressionNode>(call->callee) : nullptr;
        const auto *library = freeze ? NodeAs<IdentifierExpressionNode>(freeze->table) : nullptr;
        const auto key = freeze ? AsLiteral<StringLiteralNode>(freeze->key) : nullptr;
        if (!library || !library->identifier || library->identifier->name != "table" || !key || key->value != "freeze" || call->arguments.size() != 1)
            return nullptr;
        const auto &table = call->arguments.front();
        return NodeAs<IdentifierExpressionNode>(table) ? table : nullptr;
    }

    static bool IsScalar(const std::shared_ptr<Expression> &value) {
        return AsLiteral<NumberLiteralNode>(value) || AsLiteral<IntegerLiteralNode>(value) || AsLiteral<StringLiteralNode>(value) ||
               AsLiteral<BooleanLiteralNode>(value) || AsLiteral<NilLiteralNode>(value);
    }

    [[nodiscard]] Map::Span SpanAt(size_t index) const { return m_map.SpanOf(m_statements[index].get()).value_or(Map::Span{}); }

    [[nodiscard]] AssignmentStatementNode *AssignmentAt(size_t index) const {
        auto *assignment = NodeAs<AssignmentStatementNode>(m_statements[index]);
        return assignment && assignment->extraLeft.empty() && assignment->extraRight.empty() ? assignment : nullptr;
    }

    [[nodiscard]] VariableDeclarationNode *DeclarationAt(size_t index) const {
        auto *declaration = NodeAs<VariableDeclarationNode>(m_statements[index]);
        return declaration && declaration->extraIdentifiers.empty() && declaration->extraValues.empty() ? declaration : nullptr;
    }

    // the key `T.key` names, or null
    [[nodiscard]] const std::string *KeyOf(const std::shared_ptr<Expression> &expression) const {
        const auto *member = NodeAs<MemberExpressionNode>(expression);
        if (!member || m_map.Of(member->table) != m_exports)
            return nullptr;
        const auto key = AsLiteral<StringLiteralNode>(member->key);
        return key ? &key->value : nullptr;
    }

    Key *Add(const std::string &name, Form form, size_t at) {
        if (!Fission::IsValidLuauIdentifier(name) || !m_index.try_emplace(name, m_keys.size()).second)
            return nullptr;
        auto &key = m_keys.emplace_back();
        key.name = name;
        key.form = form;
        key.at = at;
        return &key;
    }

    Key *Find(const std::string &name) {
        const auto found = m_index.find(name);
        return found == m_index.end() ? nullptr : &m_keys[found->second];
    }

    bool Decide() {
        m_exports = m_map.Of(FrozenTable(m_statements.back()));
        if (m_exports == Map::kNone || !m_map.IsConstant(m_exports))
            return false;
        const auto position = m_positions.find(m_map.Bindings()[m_exports].declaration);
        if (position == m_positions.end() || !DeclarationAt(position->second) || !AsLiteral<TableLiteralNode>(DeclarationAt(position->second)->value))
            return false;
        m_table = position->second;
        CollectMembers(m_statements);
        std::ranges::sort(m_members, {}, &Member::at);
        if (!CollectKeys() || m_keys.empty())
            return false;
        FindSources();
        FindFolds();
        DropLiteralLocals();
        return PlaceKeys() && ClearNames() && NameSources();
    }

    void CollectMembers(Statements &body) {
        for (auto &statement : body) {
            Fission::CheckDecompileDeadline();
            const auto expression = [&](const std::shared_ptr<Expression> &slot) { CollectMembersIn(const_cast<std::shared_ptr<Expression> &>(slot)); };
            if (const auto self = AsExpression(statement)) {
                if (const auto *function = NodeAs<FunctionDeclarationNode>(self); function && function->lpFunctionBody)
                    CollectMembers(function->lpFunctionBody->body);
                ForEachSubExpression(self, expression);
                continue;
            }
            ForEachStatementExpression(statement, expression);
            ForEachChildBlock(statement, [&](Statements &inner) { CollectMembers(inner); });
        }
    }

    void CollectMembersIn(std::shared_ptr<Expression> &slot) {
        if (const std::string *key = KeyOf(slot)) {
            const auto *table = m_map.Find(static_cast<const MemberExpressionNode &>(*slot).table.get());
            m_members.push_back({&slot, *key, table->at, table->function, table->use == Map::Use::FieldWrite});
            return;
        }
        if (const auto *function = NodeAs<FunctionDeclarationNode>(slot); function && function->lpFunctionBody)
            CollectMembers(function->lpFunctionBody->body);
        ForEachSubExpression(slot, [&](std::shared_ptr<Expression> &child) { CollectMembersIn(child); });
    }

    bool CollectKeys() {
        for (const auto &expression : AsLiteral<TableLiteralNode>(DeclarationAt(m_table)->value)->expressions) {
            const auto *entry = expression && expression->nodeKind == ASTNodeKind::BinaryExpression ? NodeAs<BinaryExpressionNode>(expression) : nullptr;
            const auto *name = entry && entry->op == "=" && entry->right ? NodeAs<IdentifierExpressionNode>(entry->left) : nullptr;
            Key *key = name && name->identifier ? Add(name->identifier->name, Form::Entry, m_table) : nullptr;
            if (!key)
                return false;
            key->value = entry->right;
        }
        m_entries = m_keys.size();

        size_t receivers = 0;
        for (size_t index = m_table + 1; index + 1 < m_statements.size(); ++index) {
            if (NodeAs<ClassDeclarationNode>(m_statements[index]))
                return false;
            if (const auto *function = NodeAs<FunctionDeclarationNode>(m_statements[index]); function && m_map.Of(function) == m_exports) {
                const size_t separator = function->functionName.find_first_of(".:");
                if (separator == std::string::npos || function->functionName[separator] != '.')
                    return false;
                const std::string name = function->functionName.substr(separator + 1);
                Key *key = Find(name);
                if (key ? key->form != Form::Entry || !IsScalar(key->value) : !(key = Add(name, Form::Function, index)))
                    return false;
                key->form = Form::Function;
                key->at = index;
                ++receivers;
                continue;
            }
            const auto *assignment = AssignmentAt(index);
            const std::string *name = assignment ? KeyOf(assignment->left) : nullptr;
            if (!name)
                continue;
            Key *key = Find(*name);
            if (!key && !(key = Add(*name, Form::Value, index)))
                return false;
            if (!key->firstStore)
                key->firstStore = index;
        }

        for (size_t index = 0; index < m_members.size(); ++index) {
            Key *key = Find(m_members[index].key);
            if (!key)
                return false;
            key->uses.push_back(index);
        }
        // but for the declaration and the return, nothing else may name the table
        return m_members.size() + receivers + 2 == m_map.Bindings()[m_exports].occurrences.size();
    }

    [[nodiscard]] size_t StoresOf(const Key &key) const {
        return static_cast<size_t>(std::ranges::count_if(key.uses, [&](size_t use) { return m_members[use].stored; }));
    }

    [[nodiscard]] bool IsTargetOf(const Member &member, const std::optional<size_t> &statement) const {
        const auto *assignment = statement ? AssignmentAt(*statement) : nullptr;
        return assignment && member.slot == &assignment->left;
    }

    // a key given one local function for good is that function's own name
    void FindSources() {
        std::unordered_set<uint32_t> claimed;
        for (auto &key : m_keys) {
            const size_t stores = StoresOf(key);
            if (key.form == Form::Function || (stores != 0 && (stores != 1 || !key.firstStore || (key.form == Form::Entry && !IsScalar(key.value)))))
                continue;
            const uint32_t local = m_map.Of(stores == 0 ? key.value : AssignmentAt(*key.firstStore)->right);
            if (local == Map::kNone || claimed.contains(local) || !m_map.IsConstant(local))
                continue;
            const size_t store = stores == 0 ? m_table : *key.firstStore;
            const auto declared = m_positions.find(m_map.Bindings()[local].declaration);
            if (declared == m_positions.end() || declared->second >= store)
                continue;
            const auto *function = NodeAs<FunctionDeclarationNode>(m_statements[declared->second]);
            if (!function || !function->bIsLocalDeclaration || m_map.Of(function) != local)
                continue;
            // the key holds nothing before the store: only the function itself may name it there, if nothing runs it yet
            const Map::Span own = SpanAt(declared->second), stored = SpanAt(store);
            bool recursive = false;
            const bool early = std::ranges::any_of(key.uses, [&](size_t use) {
                const Member &member = m_members[use];
                if (member.at > stored.end || IsTargetOf(member, key.firstStore))
                    return false;
                recursive = recursive || own.Holds(member.at);
                return !own.Holds(member.at);
            });
            if (early || (recursive && m_map.NamedIn(local, {own.end, stored.begin})))
                continue;
            claimed.insert(local);
            key.form = Form::Function;
            key.at = declared->second;
            key.source = local;
            if (stores != 0)
                m_dropped.insert(store);
        }
    }

    // An entry left nil takes the value of the assignment that follows the table, while values go on running in the same order.
    void FindFolds() {
        size_t next = 0;
        for (size_t index = m_table + 1; index + 1 < m_statements.size(); ++index) {
            if (NodeAs<CommentNode>(m_statements[index]))
                continue;
            const auto *assignment = AssignmentAt(index);
            const std::string *name = assignment ? KeyOf(assignment->left) : nullptr;
            const size_t position = name ? m_index.at(*name) : m_entries;
            if (position < next || position >= m_entries || m_keys[position].form != Form::Entry || !AsLiteral<NilLiteralNode>(m_keys[position].value))
                return;
            for (size_t later = position + 1; later < m_entries; ++later)
                if (m_keys[later].form == Form::Entry && !IsScalar(m_keys[later].value))
                    return;
            const Map::Span span = SpanAt(index);
            for (auto member = std::ranges::lower_bound(m_members, span.begin, {}, &Member::at); member != m_members.end() && member->at < span.end; ++member) {
                const size_t read = m_index.at(member->key);
                const bool declared = m_keys[read].form == Form::Function ? m_keys[read].at < m_table : read < position;
                if (member->slot != &assignment->left && !declared)
                    return;
            }
            m_keys[position].folded = index;
            m_dropped.insert(index);
            next = position + 1;
        }
    }

    // a constant kept in a local only for its entry, or left behind under the entry's name
    void DropLiteralLocals() {
        for (size_t index = 0; index < m_table; ++index) {
            const auto *declaration = DeclarationAt(index);
            const uint32_t local = declaration && IsScalar(declaration->value) ? m_map.Of(declaration->identifier) : Map::kNone;
            if (local == Map::kNone || !m_map.IsConstant(local))
                continue;
            const auto &variable = m_map.Bindings()[local];
            if (const Key *key = Find(variable.name); variable.occurrences.size() == 1 && key && key->form == Form::Entry)
                m_dropped.insert(index);
            if (variable.occurrences.size() != 2 || AsLiteral<NilLiteralNode>(declaration->value))
                continue;
            for (size_t entry = 0; entry < m_entries; ++entry)
                if (m_keys[entry].form == Form::Entry && !m_keys[entry].folded && m_map.Of(m_keys[entry].value) == local) {
                    m_keys[entry].value = declaration->value;
                    m_dropped.insert(index);
                }
        }
    }

    // the last point of a value that names something
    [[nodiscard]] uint32_t EndOf(const std::shared_ptr<Expression> &value) const {
        if (const auto *place = m_map.Find(value.get()))
            return place->at;
        if (const auto *function = NodeAs<FunctionDeclarationNode>(value))
            if (const auto id = m_map.FunctionOf(function))
                return m_map.Functions()[*id].end;
        uint32_t end = 0;
        ForEachSubExpression(value, [&](const std::shared_ptr<Expression> &child) { end = std::max(end, EndOf(child)); });
        return end;
    }

    // Finds where each declaration comes into force; false when a use of a key is ahead of it.
    bool PlaceKeys() {
        uint32_t reached = SpanAt(m_table).begin;
        for (auto &key : m_keys) {
            std::shared_ptr<Expression> held;
            std::optional<size_t> given;
            if (key.form == Form::Function) {
                key.from = SpanAt(key.at).begin;
            } else if (key.form == Form::Entry && !key.folded) {
                held = key.value;
                key.from = reached = std::max(reached, EndOf(held));
            } else {
                given = key.folded ? key.folded : key.firstStore;
                held = AssignmentAt(*given)->right;
                key.from = SpanAt(*given).end;
            }
            if (const uint32_t local = held ? m_map.Of(held) : Map::kNone; local != Map::kNone && m_map.IsConstant(local) && StoresOf(key) == (given ? 1U : 0U))
                key.alias = local;
            for (const size_t use : key.uses)
                if (m_members[use].at < key.from && !IsTargetOf(m_members[use], given))
                    return false;
        }
        return true;
    }

    // whether the key, by any name it goes by today, is named between two points
    [[nodiscard]] bool IsUsedIn(const Key &key, const Map::Span &span) const {
        const auto use = std::ranges::lower_bound(key.uses, span.begin, {}, [&](size_t index) { return m_members[index].at; });
        return (use != key.uses.end() && m_members[*use].at < span.end) || (key.source != Map::kNone && m_map.NamedIn(key.source, span));
    }

    // Moves other variables off each key's name where one would be taken for the other.
    bool ClearNames() {
        const Map::Span chunk{m_map.Functions().front().begin, m_map.Functions().front().end};
        std::vector<std::pair<uint32_t, const Key *>> rivals;
        for (const auto &key : m_keys) {
            std::unordered_set<uint32_t> judged;
            const auto isFixed = [&](const Map::Occurrence &place) {
                const uint32_t rival = place.binding;
                if (rival == Map::kNone)
                    return true;
                if (rival == m_exports || rival == key.source || rival == key.alias || !judged.insert(rival).second)
                    return false;
                const auto &variable = m_map.Bindings()[rival];
                if (variable.begin > key.from && !IsUsedIn(key, {variable.begin, variable.end}))
                    return false;
                rivals.emplace_back(rival, &key);
                using Kind = Map::BindingKind;
                return variable.uncertain || variable.exported ||
                       (variable.kind != Kind::Local && variable.kind != Kind::Function && variable.kind != Kind::LoopVariable);
            };
            for (const std::string &spelled : {key.name, std::string{kReservedNamePrefix} + key.name})
                if (m_map.AnyNamed(spelled, {key.from + 1, chunk.end}, isFixed))
                    return false;
        }

        int number = 2;
        const Key *last = nullptr;
        for (const auto &[rival, key] : rivals) {
            if (std::exchange(last, key) != key)
                number = 2;
            std::string free;
            do
                free = key->name + "_" + std::to_string(number++);
            while (m_index.contains(free) || m_map.Spells(free, chunk) || m_map.Spells(std::string{kReservedNamePrefix} + free, chunk));
            if (!m_map.Rename(rival, free))
                return false;
        }
        return true;
    }

    bool NameSources() {
        return std::ranges::all_of(m_keys, [&](const Key &key) { return key.source == Map::kNone || m_map.Rename(key.source, key.name, /*mayHide=*/true); });
    }

    static std::shared_ptr<Expression> NameOf(const std::string &key) {
        return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(key));
    }

    static std::shared_ptr<Statement> Export(const std::string &key, const std::shared_ptr<Expression> &value) {
        auto declaration = Fission::MakeShared<VariableDeclarationNode>(NameOf(key), value);
        declaration->bExported = true;
        return declaration;
    }

    void Apply() {
        const std::string table = m_map.Bindings()[m_exports].name;
        for (const auto &member : m_members) {
            *member.slot = NameOf(member.key);
            // the functions around it now reach the key's own local
            for (uint32_t at = member.function; m_map.Functions()[at].node; at = m_map.Functions()[at].parent)
                if (!m_map.Functions()[at].node->capturedNames.insert(member.key).second)
                    break;
        }
        std::unordered_map<size_t, const Key *> declaredAt;
        for (const auto &key : m_keys)
            if (key.form != Form::Entry)
                declaredAt.emplace(key.at, &key);

        Statements result;
        result.reserve(m_statements.size() + m_entries);
        for (size_t index = 0; index + 1 < m_statements.size(); ++index) {
            const auto &statement = m_statements[index];
            if (index == m_table) {
                for (size_t entry = 0; entry < m_entries; ++entry)
                    if (const Key &key = m_keys[entry]; key.form == Form::Entry)
                        result.push_back(Export(key.name, key.folded ? AssignmentAt(*key.folded)->right : key.value));
                continue;
            }
            const auto *comment = NodeAs<CommentNode>(statement);
            if (m_dropped.contains(index) || (comment && comment->bIsInformational && comment->comment.find(table) != std::string::npos))
                continue;
            const auto declared = declaredAt.find(index);
            if (declared == declaredAt.end()) {
                result.push_back(statement);
            } else if (auto *function = NodeAs<FunctionDeclarationNode>(statement)) {
                function->functionName = declared->second->name;
                function->bExported = true;
                function->bIsLocalDeclaration = false;
                result.push_back(statement);
            } else {
                result.push_back(Export(declared->second->name, AssignmentAt(index)->right));
            }
        }
        m_statements = std::move(result);
    }
};
