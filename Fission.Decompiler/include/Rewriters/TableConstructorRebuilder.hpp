// Rebuilds a table literal that the lifter emitted as `local t = {}` followed by consecutive
// `t.field = value` stores. Storing consecutive fields into a fresh table has the same evaluation
// order as the constructor form, and the constructor lets the compiler use a constant table
// template (DUPTABLE) instead of NEWTABLE + SETTABLEKS per field.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "LuauIdentifiers.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <functional>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <vector>

class TableConstructorRebuilder : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { RebuildBlock(stmts); }

  private:
    static bool IsEmptyTable(const std::shared_ptr<Expression> &expression) {
        const auto table = AsLiteral<TableLiteralNode>(expression);
        return table && table->expressions.empty();
    }

    static std::shared_ptr<Expression> FieldKey(const std::shared_ptr<Expression> &target, const std::string &name, bool &matches) {
        matches = false;
        if (const auto member = NodeCast<MemberExpressionNode>(target)) {
            const auto table = NodeCast<IdentifierExpressionNode>(member->table);
            if (!table || !table->identifier || table->identifier->name != name || !member->key)
                return nullptr;
            matches = true;
            return member->key;
        }
        if (const auto index = NodeCast<IndexExpressionNode>(target)) {
            const auto table = NodeCast<IdentifierExpressionNode>(index->left);
            if (!table || !table->identifier || table->identifier->name != name || !index->right)
                return nullptr;
            matches = true;
            return index->right;
        }
        return nullptr;
    }

    static std::shared_ptr<Expression> MakeEntry(const std::shared_ptr<Expression> &key, const std::shared_ptr<Expression> &value) {
        // The lifter spells constant keys as `name = value` when the name is a legal identifier.
        if (const auto text = AsLiteral<StringLiteralNode>(key); text && Fission::IsValidLuauIdentifier(text->value))
            return Fission::MakeShared<BinaryExpressionNode>(
                "=", Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text->value)), value
            );
        return Fission::MakeShared<TableBinaryExpressionNode>("=", key, value);
    }

    static std::optional<std::string> KeyText(const std::shared_ptr<Expression> &key) {
        if (const auto text = AsLiteral<StringLiteralNode>(key))
            return text->value;
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(key); identifier && identifier->identifier)
            return identifier->identifier->name;
        return std::nullopt;
    }

    // Luau compiles 1..32 named records as a DUPTABLE template and any other keyed constructor as a NEWTABLE
    // sized by its item count, so a table lifted from a NEWTABLE keeps its stores unless the constructor
    // would compile back to that same NEWTABLE.
    static bool IsKeyed(const std::shared_ptr<Expression> &entry) {
        const auto field = NodeCast<BinaryExpressionNode>(entry);
        return NodeCast<TableBinaryExpressionNode>(entry) || (field && field->op == "=");
    }

    static bool ReproducesNewTable(const TableLiteralNode &table, int32_t hashSize) {
        if (hashSize < 0 || std::ranges::none_of(table.expressions, IsKeyed))
            return true;
        bool records = true;
        for (const auto &entry : table.expressions) {
            const auto keyed = NodeCast<TableBinaryExpressionNode>(entry);
            const auto field = NodeCast<BinaryExpressionNode>(entry);
            if (!keyed && field && field->op == "=" && NodeCast<IdentifierExpressionNode>(field->left))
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

    // A template constructor keeps `key = nil` for a field whose value needed control flow; the store right
    // after it is that field. Later fields must be literals, which the source evaluated after it for free.
    static void FillTemplateSlots(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t index = 0; index + 1 < stmts.size(); ++index) {
            const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index]);
            const auto table = declaration ? AsLiteral<TableLiteralNode>(declaration->value) : nullptr;
            const auto identifier = declaration ? NodeCast<IdentifierExpressionNode>(declaration->identifier) : nullptr;
            if (!table || table->expressions.empty() || !identifier || !identifier->identifier)
                continue;
            const std::string name = identifier->identifier->name;
            while (index + 1 < stmts.size()) {
                const auto assignment = NodeCast<AssignmentStatementNode>(stmts[index + 1]);
                bool matches = false;
                const auto key = assignment ? FieldKey(assignment->left, name, matches) : nullptr;
                const auto text = matches ? KeyText(key) : std::nullopt;
                if (!text || !assignment->right || DeclarationHoister::ExpressionMentions(assignment->right, name))
                    break;
                auto &entries = table->expressions;
                const auto slot = std::ranges::find_if(entries, [&](const std::shared_ptr<Expression> &entry) {
                    const auto field = NodeCast<BinaryExpressionNode>(entry);
                    return field && field->op == "=" && KeyText(field->left) == text && AsLiteral<NilLiteralNode>(field->right);
                });
                if (slot == entries.end() || !std::all_of(slot + 1, entries.end(), [](const std::shared_ptr<Expression> &entry) {
                        const auto field = NodeCast<BinaryExpressionNode>(entry);
                        return field && IsPlainLiteral(field->right);
                    }))
                    break;
                std::static_pointer_cast<BinaryExpressionNode>(*slot)->right = assignment->right;
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index + 1));
            }
        }
    }

    // an unrolled loop's copies store integer keys from one body line, below the table and the loop header; LoopReroller folds them back
    static bool UnrolledCopy(const std::vector<std::shared_ptr<Statement>> &stmts, size_t at, const Statement &table, const std::string &name) {
        const auto storesKey = [&](const std::shared_ptr<Statement> &statement, int32_t line) {
            const auto assignment = NodeCast<AssignmentStatementNode>(statement);
            bool matches = false;
            const auto key = assignment && !assignment->bListItem && statement->sourceLine == line ? FieldKey(assignment->left, name, matches) : nullptr;
            return matches && AsLiteral<NumberLiteralNode>(key);
        };
        const int32_t line = stmts[at]->sourceLine;
        if (line < 0 || table.sourceLine < 0 || line <= table.sourceLine + 1 || !storesKey(stmts[at], line))
            return false;
        for (size_t later = at + 1; later < stmts.size() && later <= at + 2; ++later)
            if (storesKey(stmts[later], line))
                return true;
        return false;
    }

    static void RebuildBlock(std::vector<std::shared_ptr<Statement>> &stmts) {
        FillTemplateSlots(stmts);
        // per name, the last statement mentioning it, by position at build time; only statements before a query are
        // erased or changed afterwards, so a query position shifts by the erased count
        struct LastMentions {
            boost::unordered_flat_map<std::string, size_t> byName;
            std::optional<size_t> anyName;
            size_t erased = 0;
        };
        std::optional<LastMentions> last;
        const auto mentionedFrom = [&](size_t from, const std::string &mentioned) {
            if (!last) {
                last.emplace();
                DeclarationHoister::MentionCache mentions;
                for (size_t at = 0; at < stmts.size(); ++at) {
                    if (!stmts[at])
                        continue;
                    if (const auto &names = mentions.Of(stmts[at]); !names)
                        last->anyName = at;
                    else
                        for (const auto id : *names)
                            last->byName.insert_or_assign(mentions.Name(id), at);
                }
            }
            from += last->erased;
            if (last->anyName && *last->anyName >= from)
                return true;
            const auto found = last->byName.find(mentioned);
            return found != last->byName.end() && found->second >= from;
        };
        // everything the lifter left between a list's table and its SETLIST items is item work, evaluated in item order: a
        // temporary each item reads once, in order, goes back into its item
        // `local v = expr` or `local v = call(...)`: a single binding with its value
        struct Temporary {
            std::string name;
            std::shared_ptr<Expression> value;
            std::vector<std::shared_ptr<Expression>> *rets = nullptr;
        };
        const auto temporaryAt = [&](size_t at) -> std::optional<Temporary> {
            if (const auto declaration = NodeCast<VariableDeclarationNode>(stmts[at])) {
                const auto bound = NodeCast<IdentifierExpressionNode>(declaration->identifier);
                if (!declaration->value || declaration->type || !bound || !bound->identifier)
                    return std::nullopt;
                return Temporary{bound->identifier->name, declaration->value};
            }
            const auto statement = NodeCast<ExpressionStatementNode>(stmts[at]);
            const auto single = [](const auto &call) {
                const auto bound = call->rets.size() == 1 ? NodeCast<IdentifierExpressionNode>(call->rets.front()) : nullptr;
                return call->bIsLocalDeclaration && bound && bound->identifier ? std::optional<std::string>(bound->identifier->name) : std::nullopt;
            };
            if (const auto call = statement ? NodeCast<CallExpressionNode>(statement->expression) : nullptr; call && !call->bSpreadsVarArgs)
                if (const auto bound = single(call))
                    return Temporary{*bound, statement->expression, &call->rets};
            if (const auto call = statement ? NodeCast<NameCallExpressionNode>(statement->expression) : nullptr)
                if (const auto bound = single(call))
                    return Temporary{*bound, statement->expression, &call->rets};
            return std::nullopt;
        };
        // everything the lifter left between a list's table and its SETLIST items is item work, evaluated in item order: a
        // temporary each item reads once, in order, goes back into its item
        const auto inlineListTemporaries = [&](size_t index, const std::string &name) {
            const size_t first = index + 1;
            std::vector<Temporary> temporaries;
            while (first + temporaries.size() < stmts.size()) {
                auto temporary = temporaryAt(first + temporaries.size());
                if (!temporary || DeclarationHoister::ExpressionMentions(temporary->value, name))
                    break;
                temporaries.push_back(std::move(*temporary));
            }
            const size_t stores = first + temporaries.size();
            size_t end = stores;
            for (double position = 1; end < stmts.size(); ++end, ++position) {
                const auto assignment = NodeCast<AssignmentStatementNode>(stmts[end]);
                bool matches = false;
                const auto key = assignment ? FieldKey(assignment->left, name, matches) : nullptr;
                const auto at = key ? AsLiteral<NumberLiteralNode>(key) : nullptr;
                if (!matches || !assignment->bListItem || !at || at->value != position || !assignment->right ||
                    DeclarationHoister::ExpressionMentions(assignment->right, name))
                    break;
            }
            if (temporaries.empty() || end == stores)
                return;
            std::vector<std::shared_ptr<Expression> *> reads;
            std::function<void(std::shared_ptr<Expression> &)> collect = [&](std::shared_ptr<Expression> &expression) {
                if (expression && expression->nodeKind == ASTNodeKind::IdentifierExpression)
                    reads.push_back(&expression);
                else
                    ForEachSubExpression(expression, collect);
            };
            for (size_t at = stores; at < end; ++at)
                collect(std::static_pointer_cast<AssignmentStatementNode>(stmts[at])->right);
            std::vector<size_t> readAt;
            for (size_t t = 0; t < temporaries.size(); ++t) {
                const std::string &temporaryName = temporaries[t].name;
                std::optional<size_t> found;
                for (size_t read = 0; read < reads.size(); ++read)
                    if (const auto reader = std::static_pointer_cast<IdentifierExpressionNode>(*reads[read]);
                        reader->identifier && reader->identifier->name == temporaryName) {
                        if (found)
                            return;
                        found = read;
                    }
                const bool mentioned = std::ranges::any_of(std::views::iota(stores, end), [&](size_t store) {
                    return DeclarationHoister::ExpressionMentions(std::static_pointer_cast<AssignmentStatementNode>(stmts[store])->right, temporaryName);
                });
                if (!found || !mentioned || (!readAt.empty() && *found <= readAt.back()) || mentionedFrom(end, temporaryName) ||
                    std::ranges::any_of(temporaries.begin() + static_cast<std::ptrdiff_t>(t) + 1, temporaries.end(),
                                        [&](const Temporary &later) { return DeclarationHoister::ExpressionMentions(later.value, temporaryName); }))
                    return;
                readAt.push_back(*found);
            }
            for (size_t t = 0; t < temporaries.size(); ++t) {
                if (temporaries[t].rets) {
                    temporaries[t].rets->clear();
                    if (const auto call = NodeCast<CallExpressionNode>(temporaries[t].value))
                        call->inlineCall = true;
                    else if (const auto namecall = NodeCast<NameCallExpressionNode>(temporaries[t].value))
                        namecall->inlineCall = true;
                }
                *reads[readAt[t]] = temporaries[t].value;
            }
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(first), stmts.begin() + static_cast<std::ptrdiff_t>(stores));
            if (last)
                last->erased += temporaries.size();
        };
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index]);
            if (!declaration || !IsEmptyTable(declaration->value))
                continue;
            const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier);
            if (!identifier || !identifier->identifier)
                continue;
            const std::string name = identifier->identifier->name;
            inlineListTemporaries(index, name);

            const auto table = std::make_shared<TableLiteralNode>();
            size_t lastListItem = 0;
            std::vector<size_t> removed;
            size_t next = index + 1;
            while (next < stmts.size()) {
                if (const auto assignment = NodeCast<AssignmentStatementNode>(stmts[next])) {
                    bool matches = false;
                    const auto key = FieldKey(assignment->left, name, matches);
                    if (!matches || !key || !assignment->right)
                        break;
                    // A self-reference would bind to the outer binding inside the constructor.
                    if (DeclarationHoister::ExpressionMentions(key, name) || DeclarationHoister::ExpressionMentions(assignment->right, name))
                        break;
                    if (UnrolledCopy(stmts, next, *declaration, name))
                        break;
                    // list items stored in order rebuild the list the compiler wrote with SETLIST
                    const auto position = AsLiteral<NumberLiteralNode>(key);
                    if (assignment->bListItem && position && position->value == static_cast<double>(table->expressions.size() + 1) &&
                        std::ranges::none_of(table->expressions, IsKeyed)) {
                        table->expressions.push_back(assignment->right);
                        lastListItem = table->expressions.size();
                    } else
                        table->expressions.push_back(MakeEntry(key, assignment->right));
                    removed.push_back(next++);
                    continue;
                }
                // `local v = expr; t.k = v` is the same field as `t.k = expr`; inline the temporary.
                const auto temporary = NodeCast<VariableDeclarationNode>(stmts[next]);
                if (!temporary || !temporary->value || temporary->type || next + 1 >= stmts.size())
                    break;
                const auto temporaryIdentifier = NodeCast<IdentifierExpressionNode>(temporary->identifier);
                const auto assignment = NodeCast<AssignmentStatementNode>(stmts[next + 1]);
                if (!temporaryIdentifier || !temporaryIdentifier->identifier || !assignment || !assignment->right)
                    break;
                bool matches = false;
                const auto key = FieldKey(assignment->left, name, matches);
                const auto value = NodeCast<IdentifierExpressionNode>(assignment->right);
                if (!matches || !key || !value || !value->identifier || value->identifier->name != temporaryIdentifier->identifier->name)
                    break;
                if (DeclarationHoister::ExpressionMentions(key, name) || DeclarationHoister::ExpressionMentions(temporary->value, name))
                    break;
                // The temporary must be dead after this store; a later read would lose its binding.
                const std::string temporaryName = temporaryIdentifier->identifier->name;
                if (mentionedFrom(next + 2, temporaryName))
                    break;
                table->expressions.push_back(MakeEntry(key, temporary->value));
                removed.push_back(next);
                removed.push_back(next + 1);
                next += 2;
            }
            if (removed.empty())
                continue;
            if (const auto original = AsLiteral<TableLiteralNode>(declaration->value); original && !ReproducesNewTable(*table, original->newTableHashSize))
                continue;
            // the SETLIST stored one value of a call it ended on; a constructor would spread it
            if (lastListItem == table->expressions.size()) {
                if (const auto call = NodeCast<CallExpressionNode>(table->expressions.back()))
                    call->bAdjustToOne = true;
                else if (const auto namecall = NodeCast<NameCallExpressionNode>(table->expressions.back()))
                    namecall->bAdjustToOne = true;
                else if (NodeCast<VarArgExpression>(table->expressions.back()))
                    continue;
            }
            declaration->value = table;
            for (auto it = removed.rbegin(); it != removed.rend(); ++it)
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(*it));
            if (last)
                last->erased += removed.size();
        }
    }
};
