//
// Created by Dottik on 11/12/2026.
//

#pragma once

#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>

#include <algorithm>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// `a, b = b, a` computes each value straight into its local, except a local some later value reads: that one goes
// through a temporary moved in after every value, which lifts as `local t = b; b = a; a = t`. Folds such runs back.
class MultipleAssignmentFolder : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // a scope opened for a list's temporaries can leave the first of them outside
        const bool scoped = m_enclosingStatement && m_enclosingStatement->nodeKind == ASTNodeKind::BlockStatement &&
                            static_cast<const BlockStatementNode *>(m_enclosingStatement)->bEmitAsDoBlock;
        for (size_t index = stmts.size(); index-- > 0;)
            if (index < stmts.size())
                if (const auto *block = NodeAs<BlockStatementNode>(stmts[index]); block && block->bEmitAsDoBlock)
                    FoldAcross(stmts, index);
        FoldLists(stmts, !scoped);
        for (size_t index = 0; index + 1 < stmts.size(); ++index)
            JoinLine(stmts, index);
        // a scope opened only for the temporaries a fold removed opens nothing now
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto block = NodeCast<BlockStatementNode>(stmts[index]);
            if (!block || !block->bEmitAsDoBlock || std::ranges::none_of(block->body, [&](const auto &statement) { return m_folded.contains(statement.get()); }) ||
                std::ranges::any_of(block->body, [](const auto &statement) {
                    const auto function = NodeCast<FunctionDeclarationNode>(statement);
                    const auto expression = NodeCast<ExpressionStatementNode>(statement);
                    const auto call = expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr;
                    const auto method = expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr;
                    return NodeCast<VariableDeclarationNode>(statement) || (function && function->bIsLocalDeclaration) || (call && call->bIsLocalDeclaration) ||
                           (method && method->bIsLocalDeclaration);
                }))
                continue;
            auto body = std::move(block->body);
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
            stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index), body.begin(), body.end());
            index += body.size() - 1;
        }
        size_t next = 0;
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto before = stmts.size();
            FoldLocals(stmts, index);
            if (stmts.size() != before)
                next = index;
            if (index >= next)
                next = Fold(stmts, index);
        }
        LaterMentions mentions{&stmts};
        for (size_t index = 0; index < stmts.size(); ++index)
            if (AsStore(stmts[index]) && (index == 0 || !AsStore(stmts[index - 1])))
                index = FoldStores(stmts, index, mentions);
        for (size_t index = 0; index + 1 < stmts.size(); ++index)
            JoinDeclaredLine(stmts, index);
    }

  private:
    std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // the variables closures hold, and those they share by reference
    struct Held {
        std::unordered_set<std::string> names, shared;
    };
    std::unordered_map<const FunctionDeclarationNode *, Held> m_held;

    static void Holds(const FunctionDeclarationNode &function, Held &held) {
        held.names.insert(function.capturedNames.begin(), function.capturedNames.end());
        for (const auto &name : function.capturedNames)
            if (!function.valueCaptures.contains(name))
                held.shared.insert(name);
    }

    static void Holds(const std::shared_ptr<Expression> &expression, Held &held) {
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            Holds(*function, held);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Holds(child, held); });
    }

    static void Holds(const std::vector<std::shared_ptr<Statement>> &body, Held &held) {
        for (const auto &statement : body) {
            if (const auto *function = NodeAs<FunctionDeclarationNode>(statement)) {
                Holds(*function, held);
                continue;
            }
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { Holds(expression, held); });
            if (const auto expression = AsExpression(statement))
                Holds(expression, held);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { Holds(nested, held); });
        }
    }

    // what the closures made in the function around hold
    const Held &HeldHere() {
        const auto *function = m_functionStack.empty() ? nullptr : m_functionStack.back();
        const auto [held, fresh] = m_held.try_emplace(function);
        if (fresh)
            Holds(function ? function->lpFunctionBody->body : *m_root, held->second);
        return held->second;
    }

    // code a value runs can read and write such a variable without naming it
    bool HeldByClosure(const std::string &name) { return HeldHere().names.contains(name); }

    // whether code a value runs can change where the store goes, which a list works out ahead of every value
    bool PlaceMayChange(const std::shared_ptr<Expression> &target) {
        return std::ranges::any_of(TargetSlots(target), [&](const auto *slot) {
            const auto *read = NodeAs<IdentifierExpressionNode>(*slot);
            if (!read || !read->identifier)
                return (*slot)->nodeKind != ASTNodeKind::LiteralValue;
            const auto *function = m_functionStack.empty() ? nullptr : m_functionStack.back();
            const auto &name = read->identifier->name;
            return read->identifier->bIsGlobal || HeldHere().shared.contains(name) ||
                   (function && function->capturedNames.contains(name) && !function->valueCaptures.contains(name));
        });
    }

    static bool RunsCode(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        bool runs = false;
        const auto children = [&] {
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { runs = runs || RunsCode(child); });
            return runs;
        };
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
        case ASTNodeKind::FunctionDeclarationNode:
        case ASTNodeKind::VarArgExpression:
            return false;
        case ASTNodeKind::LiteralValue:
        case ASTNodeKind::IfExpression:
            return children();
        case ASTNodeKind::UnaryExpression:
            return static_cast<const UnaryExpressionNode *>(expression.get())->op != "not " || children();
        case ASTNodeKind::BinaryExpression: {
            const auto &op = static_cast<const BinaryExpressionNode *>(expression.get())->op;
            return (op != "and" && op != "or" && op != "=") || children();
        }
        default:
            return true;
        }
    }

    // how many statements from a forward-only cursor on mention each name; built on first use
    struct LaterMentions {
        explicit LaterMentions(std::vector<std::shared_ptr<Statement>> *statements) : stmts(statements) {}

        std::vector<std::shared_ptr<Statement>> *stmts;
        bool built = false;
        size_t cursor = 0, removed = 0;
        int opaque = 0;
        std::vector<std::optional<DeclarationHoister::NameSet>> sets;
        boost::unordered_flat_map<std::string, int> count;

        bool From(size_t from, const std::string &name) {
            if (!built) {
                built = true;
                sets.reserve(stmts->size());
                for (const auto &statement : *stmts) {
                    sets.push_back(DeclarationHoister::MentionedNames(statement));
                    if (!sets.back())
                        ++opaque;
                    else
                        for (const auto &mentioned : *sets.back())
                            ++count[mentioned];
                }
            }
            for (; cursor < from; ++cursor) {
                const auto &set = sets[cursor + removed];
                if (!set)
                    --opaque;
                else
                    for (const auto &mentioned : *set)
                        --count[mentioned];
            }
            const auto found = count.find(name);
            return opaque > 0 || (found != count.end() && found->second > 0);
        }

        // [start + 1, end) left the vector, all of it behind the cursor
        void Erased(size_t start, size_t end) {
            if (!built)
                return;
            removed += end - start - 1;
            cursor = start + 1;
        }
    };

    // A statement that computes one value of a list, or several with a call, into locals of its own.
    struct ListValue {
        std::vector<std::string> names;
        std::shared_ptr<Expression> value;
        bool declared = false;
    };

    std::optional<ListValue> AsListValue(const std::shared_ptr<Statement> &statement) const {
        if (const auto prep = AsPrep(statement))
            return ListValue{{prep->name}, prep->value, prep->declared};
        const auto *expression = NodeAs<ExpressionStatementNode>(statement);
        const auto called = [&]<typename Call>(const std::shared_ptr<Call> &call) -> std::optional<ListValue> {
            if (!call || call->rets.empty() || !call->bIsLocalDeclaration)
                return std::nullopt;
            if constexpr (requires { call->bSpreadsVarArgs; })
                if (call->bSpreadsVarArgs)
                    return std::nullopt;
            ListValue value{{}, nullptr, true};
            for (const auto &result : call->rets) {
                const auto *name = LocalName(result);
                if (!name)
                    return std::nullopt;
                value.names.push_back(*name);
            }
            const auto copy = Fission::MakeShared<Call>(*call);
            copy->rets.clear();
            copy->retTypes.clear();
            copy->inlineCall = true;
            value.value = copy;
            return value;
        };
        if (auto value = called(expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr))
            return value;
        return called(expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr);
    }

    // Whether a statement next to [start, end) stands on its line: the author packs statements, and two of them read like one list.
    static bool SharesLine(const std::vector<std::shared_ptr<Statement>> &stmts, const size_t start, const size_t end) {
        const int32_t line = stmts[end - 1]->sourceLine;
        return (start > 0 && stmts[start - 1]->sourceLine == line) || (end < stmts.size() && stmts[end]->sourceLine == line);
    }

    // `x, y = 1, 2` computes each value straight into its local, as two statements do; standing on one line, it was the one.
    void JoinLine(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at) {
        const auto assignment = [&](const size_t index) {
            const auto *candidate = index < stmts.size() ? NodeAs<AssignmentStatementNode>(stmts[index]) : nullptr;
            return candidate && candidate->right && candidate->sourceLine >= 0 && candidate->sourceLine == stmts[at]->sourceLine &&
                           candidate->inlineSource == stmts[at]->inlineSource
                       ? candidate
                       : nullptr;
        };
        std::vector<std::string> assigned;
        std::vector<const AssignmentStatementNode *> joined;
        for (size_t index = at;; ++index) {
            const auto *next = assignment(index);
            // an earlier local read here holds its new value, which no list gives
            if (!next || std::ranges::any_of(assigned, [&](const std::string &name) { return DeclarationHoister::Mentions(stmts[index], name); }))
                break;
            if (std::ranges::any_of(assigned, [&](const std::string &name) { return HeldByClosure(name); })) {
                bool runs = !LocalName(next->left) || RunsCode(next->right) || !next->extraLeft.empty();
                for (const auto &value : next->extraRight)
                    runs = runs || RunsCode(value);
                if (runs)
                    break;
            }
            const auto *name = next->extraLeft.empty() ? LocalName(next->left) : nullptr;
            if (!name && std::ranges::any_of(joined, [](const auto *before) { return RunsCode(before->right); }) &&
                (PlaceMayChange(next->left) || std::ranges::any_of(next->extraLeft, [&](const auto &target) { return PlaceMayChange(target); })))
                break;
            joined.push_back(next);
            // the stores come after every value
            if (!name)
                break;
            assigned.push_back(*name);
        }
        if (joined.size() < 2 || SharesLine(stmts, at, at + joined.size()))
            return;
        auto folded = Fission::MakeShared<AssignmentStatementNode>(joined.front()->left, joined.front()->right);
        folded->originPc = joined.front()->originPc;
        folded->sourceLine = joined.front()->sourceLine;
        folded->inlineSource = joined.front()->inlineSource;
        for (const auto *next : joined | std::views::drop(1)) {
            folded->extraLeft.push_back(next->left);
            folded->extraLeft.insert(folded->extraLeft.end(), next->extraLeft.begin(), next->extraLeft.end());
            folded->extraRight.push_back(next->right);
            folded->extraRight.insert(folded->extraRight.end(), next->extraRight.begin(), next->extraRight.end());
        }
        const auto count = static_cast<std::ptrdiff_t>(joined.size());
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at) + 1, stmts.begin() + static_cast<std::ptrdiff_t>(at) + count);
        stmts[at] = folded;
    }

    // `local a, b = x, y` compiles as two declarations do; standing on one line, it was the one.
    static void JoinDeclaredLine(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at) {
        const auto first = NodeCast<VariableDeclarationNode>(stmts[at]);
        if (!first || first->sourceLine < 0 || first->bExported || !first->extraIdentifiers.empty())
            return;
        std::vector<std::shared_ptr<Expression>> identifiers, values, types;
        std::vector<std::string> names;
        bool constant = true, valued = false;
        const auto take = [&](const std::shared_ptr<Expression> &identifier, const std::shared_ptr<Expression> &value) {
            const auto *local = NodeAs<IdentifierExpressionNode>(identifier);
            if (!local || !local->identifier ||
                (value && std::ranges::any_of(names, [&](const std::string &name) { return DeclarationHoister::ExpressionMentions(value, name); })))
                return false;
            names.push_back(local->identifier->name);
            identifiers.push_back(identifier);
            return true;
        };
        const auto stands = [&](const std::shared_ptr<Statement> &statement) { return statement->sourceLine == first->sourceLine; };
        const auto stop = static_cast<size_t>(std::find_if_not(stmts.begin() + static_cast<std::ptrdiff_t>(at), stmts.end(), stands) - stmts.begin());
        // several statements packed on a line are no list
        if (stop - at < 2 || (at > 0 && stands(stmts[at - 1])))
            return;
        for (size_t index = at; index < stop; ++index) {
            const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index]);
            if (!declaration) {
                // the last value a call, its results filling the names left
                const auto statement = NodeCast<ExpressionStatementNode>(stmts[index]);
                if (index + 1 != stop || !statement ||
                    (!CloseWithCall<CallExpressionNode>(statement->expression, 0, 0, identifiers, types, constant, take) &&
                     !CloseWithCall<NameCallExpressionNode>(statement->expression, 0, 0, identifiers, types, constant, take)))
                    return;
                values.push_back(statement->expression);
                valued = true;
                break;
            }
            if (declaration->bExported || declaration->inlineSource != first->inlineSource || !declaration->extraIdentifiers.empty() ||
                !take(declaration->identifier, declaration->value))
                return;
            values.push_back(declaration->value);
            types.push_back(declaration->type.value_or(nullptr));
            constant = constant && declaration->bConst;
            valued = valued || declaration->value;
        }
        if (valued)
            for (auto &value : values)
                if (!value)
                    value = Fission::MakeShared<NilLiteralNode>();
        first->value = values.front();
        first->extraIdentifiers.assign(identifiers.begin() + 1, identifiers.end());
        if (valued)
            first->extraValues.assign(values.begin() + 1, values.end());
        types.resize(identifiers.size());
        if (std::ranges::any_of(types | std::views::drop(1), [](const auto &type) { return type != nullptr; }))
            first->extraTypes.assign(types.begin() + 1, types.end());
        first->bConst = constant;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at) + 1, stmts.begin() + static_cast<std::ptrdiff_t>(stop));
    }

    // Puts the table or key a list computed for one of its targets back into that target.
    template <typename Slots> bool TakesPrefix(Slots &slots, const ListValue &made) const {
        if (made.names.size() != 1)
            return false;
        const auto &name = made.names.front();
        size_t mentions = 0;
        for (const auto &slot : slots)
            mentions += DeclarationHoister::ExpressionMentions(slot.target, name) + DeclarationHoister::ExpressionMentions(slot.value, name);
        if (mentions != 1)
            return false;
        for (auto &slot : slots) {
            std::shared_ptr<Expression> target;
            if (const auto *index = NodeAs<IndexExpressionNode>(slot.target))
                target = Fission::MakeShared<IndexExpressionNode>(*index);
            else if (const auto *member = NodeAs<MemberExpressionNode>(slot.target))
                target = Fission::MakeShared<MemberExpressionNode>(*member);
            const auto places = TargetSlots(target);
            for (size_t place = 0; place < places.size(); ++place)
                if (IsName(*places[place], name) && (place == 0 ? slot.ownTable : slot.ownKey)) {
                    *places[place] = made.value;
                    slot.target = target;
                    return true;
                }
        }
        return false;
    }

    static bool OpensList(const std::shared_ptr<Statement> &statement) {
        const auto *store = NodeAs<AssignmentStatementNode>(statement);
        return store && store->listStore >= 0 && store->listIndex == 0;
    }

    void FoldLists(std::vector<std::shared_ptr<Statement>> &stmts, const bool partial) {
        LaterMentions mentions{&stmts};
        for (size_t index = 0; index < stmts.size(); ++index)
            if (OpensList(stmts[index]))
                index = FoldList(stmts, index, partial, mentions);
    }

    // A scope opened for a list's temporaries can cut the list in two; the scope goes when the fold leaves it nothing to declare.
    void FoldAcross(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at) {
        auto &body = std::static_pointer_cast<BlockStatementNode>(stmts[at])->body;
        const auto head = std::ranges::find_if(body, OpensList);
        if (head == body.end())
            return;
        auto whole = stmts;
        whole.erase(whole.begin() + static_cast<std::ptrdiff_t>(at));
        whole.insert(whole.begin() + static_cast<std::ptrdiff_t>(at), body.begin(), body.end());
        LaterMentions mentions{&whole};
        const size_t folded = FoldList(whole, at + static_cast<size_t>(head - body.begin()), false, mentions);
        if (!m_folded.contains(whole[folded].get()))
            return FoldLists(body, true);
        // the scope keeps what it still declares, the list now inside it
        const size_t from = (std::min)(at, folded), after = stmts.size() - at - 1;
        // a list that runs on past the scope took what followed it
        const size_t to = (std::max)(whole.size() > after ? whole.size() - after : 0, folded + 1);
        const auto first = whole.begin() + static_cast<std::ptrdiff_t>(from), last = whole.begin() + static_cast<std::ptrdiff_t>(to);
        if (std::any_of(first, last, Declares)) {
            auto scope = Fission::MakeShared<BlockStatementNode>();
            scope->bEmitAsDoBlock = true;
            scope->body.assign(first, last);
            FoldLists(scope->body, true);
            *first = scope;
            whole.erase(first + 1, last);
        }
        stmts = std::move(whole);
    }

    static bool Declares(const std::shared_ptr<Statement> &statement) {
        bool declares = false;
        Fission::ForEachDeclaredName(statement, [&](const std::string &) { declares = true; });
        return declares;
    }

    // Joins the stores the lifter marked as one `a, b = x, y`, taking back the locals that held its values. Returns the index to resume after.
    // `partial`: also where a value was not found next to the stores
    size_t FoldList(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at, const bool partial, LaterMentions &mentions) {
        const auto &head = static_cast<const AssignmentStatementNode &>(*stmts[at]);
        const size_t count = head.listCount;
        if (at + count > stmts.size())
            return at;
        struct Slot {
            std::shared_ptr<Expression> target, value;
            bool owned = false, ownTable = false, ownKey = false, taken = false, spread = false;
        };
        std::vector<Slot> slots;
        for (size_t index = 0; index < count; ++index) {
            const auto *store = NodeAs<AssignmentStatementNode>(stmts[at + index]);
            if (!store || store->listStore != head.listStore || store->listIndex != index || !store->extraLeft.empty())
                return at;
            slots.push_back({store->left, store->right, store->bListValue, store->bListTable, store->bListKey});
        }
        // the target prefixes and values, nearest the stores first
        size_t start = at;
        std::vector<std::string> declared;
        // a local taken back may name another value later, which then declares it
        std::vector<std::pair<size_t, std::shared_ptr<Statement>>> redeclared;
        const auto free = [&](const std::string &name, const bool declares) {
            if (m_tailScopeExpr && DeclarationHoister::ExpressionMentions(m_tailScopeExpr, name))
                return false;
            if (!mentions.From(at + count, name))
                return true;
            const auto later = std::find_if(stmts.begin() + static_cast<std::ptrdiff_t>(at + count), stmts.end(), [&](const auto &statement) {
                return DeclarationHoister::Mentions(statement, name);
            });
            if (later == stmts.end() || DeclaresName(*later, name))
                return true;
            const auto write = NodeCast<AssignmentStatementNode>(*later);
            const auto *written = write && write->extraLeft.empty() ? LocalName(write->left) : nullptr;
            if (!written || *written != name || DeclarationHoister::ExpressionMentions(write->right, name))
                return false;
            if (declares)
                redeclared.emplace_back(static_cast<size_t>(later - stmts.begin()), Fission::MakeShared<VariableDeclarationNode>(write->left, write->right));
            return true;
        };
        // a variable from further out may be read where this block ends
        const auto reusable = [&](const std::string &name) {
            return free(name, false) && (std::ranges::contains(declared, name) ||
                                         std::any_of(stmts.begin(), stmts.begin() + static_cast<std::ptrdiff_t>(start - 1), [&](const auto &statement) {
                                             return DeclaresName(statement, name);
                                         }));
        };
        std::vector<std::shared_ptr<Expression>> values;
        while (start > 0) {
            const auto made = AsListValue(stmts[start - 1]);
            if (!made || std::ranges::any_of(made->names, [&](const std::string &name) {
                    return std::ranges::any_of(values, [&](const auto &value) { return DeclarationHoister::ExpressionMentions(value, name); });
                }))
                break;
            const auto &name = made->names.front();
            const auto slot =
                std::ranges::find_if(slots, [&](const Slot &candidate) { return candidate.owned && !candidate.taken && IsName(candidate.value, name); });
            if (!made->declared && !reusable(name)) {
                if (slot != slots.end())
                    slot->owned = false;
                break;
            }
            if (slot == slots.end()) {
                if (!TakesPrefix(slots, *made))
                    break;
                values.push_back(made->value);
                if (made->declared)
                    declared.push_back(name);
                --start;
                continue;
            }
            const auto position = static_cast<size_t>(slot - slots.begin());
            size_t mentions = 0;
            for (const auto &candidate : slots)
                for (const auto &each : made->names)
                    mentions += DeclarationHoister::ExpressionMentions(candidate.target, each) + DeclarationHoister::ExpressionMentions(candidate.value, each);
            // results past the first fill the slots after it, to the end
            bool fits = mentions == made->names.size() && (made->names.size() == 1 || position + made->names.size() == count);
            for (size_t index = 1; fits && index < made->names.size(); ++index)
                fits = IsName(slots[position + index].value, made->names[index]);
            if (!fits)
                break;
            slot->value = made->value;
            slot->taken = true;
            for (size_t index = 1; index < made->names.size(); ++index)
                slots[position + index].spread = slots[position + index].taken = true;
            values.push_back(made->value);
            if (made->declared)
                declared.insert(declared.end(), made->names.begin(), made->names.end());
            --start;
        }
        if (head.bListByLine && SharesLine(stmts, start, at + count))
            return at;
        const auto missing = [&](const Slot &slot) {
            const auto places = TargetSlots(slot.target);
            return (slot.owned && !slot.taken && LocalName(slot.value)) || (slot.ownTable && !places.empty() && LocalName(*places[0])) ||
                   (slot.ownKey && places.size() > 1 && LocalName(*places[1]));
        };
        if (!partial && std::ranges::any_of(slots, missing))
            return at;
        if (!std::ranges::all_of(declared, [&](const std::string &name) { return free(name, true); }))
            return at;
        for (auto &[index, declaration] : redeclared) {
            declaration->originPc = stmts[index]->originPc;
            declaration->sourceLine = stmts[index]->sourceLine;
            stmts[index] = std::move(declaration);
        }
        auto folded = Fission::MakeShared<AssignmentStatementNode>(slots.front().target, slots.front().value);
        folded->originPc = head.originPc;
        folded->sourceLine = head.sourceLine;
        folded->inlineSource = head.inlineSource;
        for (size_t index = 1; index < count; ++index) {
            folded->extraLeft.push_back(slots[index].target);
            if (!slots[index].spread)
                folded->extraRight.push_back(slots[index].value);
        }
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(start), stmts.begin() + static_cast<std::ptrdiff_t>(at + count - 1));
        stmts[start] = folded;
        m_folded.insert(folded.get());
        mentions.Erased(start, at + count);
        return start;
    }

    struct Entry {
        std::shared_ptr<Expression> target, value;
        // empty when the value went straight into its target
        std::string temporary;
    };

    // an annotated local is one the source declared, not a compiler temporary
    static bool HasDeclaredType(const VariableDeclarationNode &declaration) { return declaration.type && !declaration.bInferredType; }

    const std::string *LocalName(const std::shared_ptr<Expression> &expression) const {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier || identifier->identifier->bIsGlobal)
            return nullptr;
        // an upvalue is stored after every value is computed, not where its own value lands
        if (!m_functionStack.empty() && m_functionStack.back()->capturedNames.contains(identifier->identifier->name))
            return nullptr;
        return &identifier->identifier->name;
    }

    // `local a, b = f(), g()` reserves every target first, so a call short of the last runs above them and moves down
    static void FoldLocals(std::vector<std::shared_ptr<Statement>> &stmts, size_t start) {
        const auto first = NodeCast<VariableDeclarationNode>(stmts[start]);
        if (!first || first->listTemp < 0 || first->declRegister < 0)
            return;
        const auto count = static_cast<size_t>(first->listTemp - first->declRegister);
        std::vector<std::shared_ptr<Expression>> identifiers, values, types;
        std::vector<std::string> names;
        bool constant = true;
        const auto take = [&](const std::shared_ptr<Expression> &identifier, const std::shared_ptr<Expression> &value) {
            const auto local = NodeCast<IdentifierExpressionNode>(identifier);
            // the compiler foresees the fields of a table only where its statement declares nothing else
            if (const auto table = value && value->nodeKind == ASTNodeKind::LiteralValue ? NodeAs<TableLiteralNode>(value) : nullptr;
                table && table->expressions.empty() && (table->newTableHashSize > 0 || table->newTableArraySize > 0))
                return false;
            // a value sees the names outside the statement, never the ones it declares
            if (!local || !local->identifier ||
                (value && std::ranges::any_of(names, [&](const std::string &name) { return DeclarationHoister::ExpressionMentions(value, name); })))
                return false;
            names.push_back(local->identifier->name);
            identifiers.push_back(identifier);
            if (value)
                values.push_back(value);
            return true;
        };
        size_t at = start;
        for (; at < stmts.size() && identifiers.size() < count; ++at) {
            const auto declaration = NodeCast<VariableDeclarationNode>(stmts[at]);
            if (declaration && declaration->listTemp == first->listTemp &&
                declaration->declRegister == first->declRegister + static_cast<int16_t>(identifiers.size())) {
                if ((!NodeCast<CallExpressionNode>(declaration->value) && !NodeCast<NameCallExpressionNode>(declaration->value)) ||
                    declaration->bExported || !declaration->extraIdentifiers.empty() || !take(declaration->identifier, declaration->value))
                    return;
                types.resize(identifiers.size() - 1);
                types.push_back(declaration->type.value_or(nullptr));
                constant = constant && declaration->bConst;
                continue;
            }
            if (declaration && declaration->declRegister + 1 == first->listTemp && identifiers.size() + 1 == count && declaration->value &&
                !declaration->bExported && declaration->extraIdentifiers.empty() && take(declaration->identifier, declaration->value)) {
                types.resize(identifiers.size() - 1);
                types.push_back(declaration->type.value_or(nullptr));
                constant = constant && declaration->bConst;
                continue;
            }
            // the last value a call, its results filling the targets left
            const auto statement = NodeCast<ExpressionStatementNode>(stmts[at]);
            const int next = first->declRegister + static_cast<int>(identifiers.size());
            if (!statement || (!CloseWithCall<CallExpressionNode>(statement->expression, next, count, identifiers, types, constant, take) &&
                               !CloseWithCall<NameCallExpressionNode>(statement->expression, next, count, identifiers, types, constant, take)))
                return;
        }
        if (identifiers.size() != count || identifiers.size() < 2)
            return;
        first->extraIdentifiers.assign(identifiers.begin() + 1, identifiers.end());
        first->extraValues.assign(values.begin() + 1, values.end());
        types.resize(identifiers.size());
        if (std::ranges::any_of(types | std::views::drop(1), [](const auto &type) { return type != nullptr; }))
            first->extraTypes.assign(types.begin() + 1, types.end());
        first->bConst = constant;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(start + 1), stmts.begin() + static_cast<std::ptrdiff_t>(at));
    }

    template <typename Call, typename Take>
    static bool CloseWithCall(
        const std::shared_ptr<Expression> &expression, int lands, size_t count, const std::vector<std::shared_ptr<Expression>> &identifiers,
        std::vector<std::shared_ptr<Expression>> &types, bool &constant, const Take &take
    ) {
        const auto call = NodeCast<Call>(expression);
        if (!call || call->rets.empty() || !call->bIsLocalDeclaration ||
            (count && (call->retRegister != lands || identifiers.size() + call->rets.size() != count)))
            return false;
        if constexpr (requires { call->bSpreadsVarArgs; })
            if (call->bSpreadsVarArgs)
                return false;
        const auto rets = call->rets;
        types.resize(identifiers.size());
        if (!take(rets.front(), call))
            return false;
        for (size_t index = 1; index < rets.size(); ++index)
            if (!take(rets[index], nullptr))
                return false;
        constant = constant && call->bConst;
        for (size_t index = 0; index < rets.size(); ++index)
            types.push_back(index < call->retTypes.size() ? call->retTypes[index] : nullptr);
        call->rets.clear();
        call->retTypes.clear();
        call->inlineCall = true;
        return true;
    }

    struct Prep {
        std::string name;
        std::shared_ptr<Expression> target, value;
        bool declared = false;
    };

    // a prep `[local] name = value` over a local name
    std::optional<Prep> AsPrep(const std::shared_ptr<Statement> &statement) const {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            const auto *name = declaration->value && !HasDeclaredType(*declaration) && !declaration->bExported && declaration->extraIdentifiers.empty()
                                   ? LocalName(declaration->identifier)
                                   : nullptr;
            if (!name)
                return std::nullopt;
            return Prep{*name, declaration->identifier, declaration->value, true};
        }
        const auto assignment = NodeCast<AssignmentStatementNode>(statement);
        const auto *name = assignment && assignment->extraLeft.empty() ? LocalName(assignment->left) : nullptr;
        if (!name)
            return std::nullopt;
        return Prep{*name, assignment->left, assignment->right, false};
    }

    static std::shared_ptr<AssignmentStatementNode> AsStore(const std::shared_ptr<Statement> &statement) {
        const auto assignment = NodeCast<AssignmentStatementNode>(statement);
        if (!assignment || !assignment->extraLeft.empty() || (!NodeCast<IndexExpressionNode>(assignment->left) && !NodeCast<MemberExpressionNode>(assignment->left)))
            return nullptr;
        return assignment;
    }

    // the table and key slots of an indexed target, which the compiler computes before any value
    static std::vector<std::shared_ptr<Expression> *> TargetSlots(const std::shared_ptr<Expression> &target) {
        if (const auto index = NodeCast<IndexExpressionNode>(target))
            return {&index->left, &index->right};
        if (const auto member = NodeCast<MemberExpressionNode>(target))
            return {&member->table};
        return {};
    }

    // whether `value` reads a field `target` may be
    static bool StoresOver(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &value) {
        if (!value)
            return false;
        const auto key = [](const std::shared_ptr<Expression> &expression) -> std::shared_ptr<Expression> {
            if (const auto member = NodeCast<MemberExpressionNode>(expression))
                return member->key;
            const auto index = NodeCast<IndexExpressionNode>(expression);
            return index ? index->right : nullptr;
        };
        if (const auto stored = key(target), read = key(value); stored && read) {
            const auto storedName = AsLiteral<StringLiteralNode>(stored), readName = AsLiteral<StringLiteralNode>(read);
            if (!storedName || !readName || storedName->value == readName->value)
                return true;
        }
        bool found = false;
        ForEachSubExpression(value, [&](const std::shared_ptr<Expression> &child) { found = found || StoresOver(target, child); });
        return found;
    }

    static bool DeclaresName(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return IsName(declaration->identifier, name) || std::ranges::any_of(declaration->extraIdentifiers, [&](const auto &extra) { return IsName(extra, name); });
        const auto expression = NodeCast<ExpressionStatementNode>(statement);
        const auto call = expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr;
        const auto method = expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr;
        const auto declares = [&](const std::vector<std::shared_ptr<Expression>> &rets) { return std::ranges::any_of(rets, [&](const auto &result) { return IsName(result, name); }); };
        return (call && call->bIsLocalDeclaration && declares(call->rets)) || (method && method->bIsLocalDeclaration && declares(method->rets));
    }

    static bool IsName(const std::shared_ptr<Expression> &expression, const std::string &name) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->name == name;
    }

    // `t[k], x = x, t[k]`: the compiler computes every indexed target's table and key, then each value in order (into a local
    // target's own register, or a temporary when some value reads that local), stores the indexed targets, then moves the
    // temporaries into their locals. Lifted, that is a run of temporaries, the stores and the moves; folds it back.
    // Returns the index to resume after.
    size_t FoldStores(std::vector<std::shared_ptr<Statement>> &stmts, size_t firstStore, LaterMentions &mentions) {
        std::vector<std::shared_ptr<AssignmentStatementNode>> stores;
        size_t at = firstStore;
        for (; at < stmts.size(); ++at) {
            const auto store = AsStore(stmts[at]);
            if (!store)
                break;
            stores.push_back(store);
        }
        const size_t resume = at - 1;
        // a computed table or key runs before every store of the folded form, but after the earlier stores here
        for (const auto &store : stores)
            for (const auto *slot : TargetSlots(store->left))
                if (!LocalName(*slot) && !NodeCast<NilLiteralNode>(*slot) && !NodeCast<BooleanLiteralNode>(*slot) && !NodeCast<NumberLiteralNode>(*slot) &&
                    !NodeCast<IntegerLiteralNode>(*slot) && !NodeCast<StringLiteralNode>(*slot))
                    return resume;
        boost::unordered_flat_map<std::string, int> uses;
        for (const auto &store : stores) {
            for (const auto *slot : TargetSlots(store->left))
                if (const auto *name = LocalName(*slot))
                    ++uses[*name];
            if (const auto *name = LocalName(store->right))
                ++uses[*name];
        }
        std::vector<std::pair<std::shared_ptr<Expression>, std::string>> moves; // target, temporary
        for (; at < stmts.size(); ++at) {
            const auto assignment = NodeCast<AssignmentStatementNode>(stmts[at]);
            const auto *target = assignment && assignment->extraLeft.empty() ? LocalName(assignment->left) : nullptr;
            const auto *source = target ? LocalName(assignment->right) : nullptr;
            if (!source)
                break;
            moves.emplace_back(assignment->left, *source);
            ++uses[*source];
        }

        // the run starts at its earliest temporary; a declaration nothing here reads, or a value read twice, is a local of its own
        std::vector<Prep> preps;
        boost::unordered_flat_set<std::string> seen;
        size_t kept = 0;
        for (size_t index = firstStore; index-- > 0;) {
            auto prep = AsPrep(stmts[index]);
            if (!prep || !seen.insert(prep->name).second)
                break;
            const auto found = uses.find(prep->name);
            const bool temporary = found != uses.end();
            if (temporary ? found->second > 1 : prep->declared)
                break;
            preps.push_back(std::move(*prep));
            if (temporary)
                kept = preps.size();
        }
        preps.resize(kept);
        std::ranges::reverse(preps);
        if (preps.empty())
            return resume;
        const size_t start = firstStore - preps.size();
        // the stores of a list stand where it begins; one on a later line than the first value is a statement of its own
        if (stmts[start]->sourceLine >= 0 && stmts[firstStore]->sourceLine > stmts[start]->sourceLine)
            return resume;
        boost::unordered_flat_set<std::string> prepNames;
        for (const auto &prep : preps)
            prepNames.insert(prep.name);
        size_t moveCount = 0;
        while (moveCount < moves.size() && prepNames.contains(moves[moveCount].second) && !prepNames.contains(*LocalName(moves[moveCount].first)))
            ++moveCount;
        moves.resize(moveCount);
        const size_t end = firstStore + stores.size() + moves.size();

        enum class Role { Direct, Slot, Value, Moved };
        std::vector<Role> roles(preps.size(), Role::Direct);
        std::vector<int> slotStore(preps.size(), -1), valueStore(preps.size(), -1);
        for (size_t index = 0; index < preps.size(); ++index) {
            const auto &name = preps[index].name;
            int uses = 0;
            for (size_t store = 0; store < stores.size(); ++store) {
                for (const auto *slot : TargetSlots(stores[store]->left))
                    if (IsName(*slot, name)) {
                        ++uses;
                        roles[index] = Role::Slot;
                        slotStore[index] = static_cast<int>(store);
                    }
                if (IsName(stores[store]->right, name)) {
                    ++uses;
                    roles[index] = Role::Value;
                    valueStore[index] = static_cast<int>(store);
                }
            }
            for (const auto &[target, temporary] : moves)
                if (temporary == name) {
                    ++uses;
                    roles[index] = Role::Moved;
                }
            if (uses > 1)
                return resume;
            if (uses == 0 && preps[index].declared)
                return resume; // a declaration is a new local, never an existing assignment target
        }

        // temporaries are read by their one use only: no prep value, store or later code reads them
        size_t temporaries = 0;
        for (size_t index = 0; index < preps.size(); ++index) {
            if (roles[index] == Role::Direct)
                continue;
            const auto &name = preps[index].name;
            if (roles[index] != Role::Slot)
                ++temporaries;
            if (std::ranges::any_of(preps, [&](const Prep &prep) { return DeclarationHoister::ExpressionMentions(prep.value, name); }))
                return resume;
            for (const auto &store : stores) {
                const auto slots = TargetSlots(store->left);
                const bool slotUse = std::ranges::any_of(slots, [&](const auto *slot) { return IsName(*slot, name); });
                const bool mentioned = DeclarationHoister::ExpressionMentions(store->left, name) || DeclarationHoister::ExpressionMentions(store->right, name);
                if (mentioned && !slotUse && !IsName(store->right, name))
                    return resume;
            }
            if (m_tailScopeExpr && DeclarationHoister::ExpressionMentions(m_tailScopeExpr, name))
                return resume;
        }
        if (temporaries == 0)
            return resume;
        // a list reads a plain local in place, so a copy taken ahead of the stores is a local of its own
        for (size_t index = 0; index < preps.size(); ++index)
            if (roles[index] == Role::Value && LocalName(preps[index].value))
                return resume;
        // one value held over stores that leave it alone is a local; one of them overwriting what it read makes the swap
        if (temporaries == 1 && moves.empty()) {
            const auto held = std::ranges::find(roles, Role::Value) - roles.begin();
            if (std::ranges::none_of(stores, [&](const auto &store) { return StoresOver(store->left, preps[static_cast<size_t>(held)].value); }))
                return resume;
        }

        // every slot temporary precedes every value, in store order
        size_t lastSlot = 0, firstValue = preps.size();
        int previousSlotStore = -1;
        for (size_t index = 0; index < preps.size(); ++index) {
            if (roles[index] == Role::Slot) {
                lastSlot = index + 1;
                if (slotStore[index] < previousSlotStore)
                    return resume;
                previousSlotStore = slotStore[index];
            } else if (firstValue == preps.size())
                firstValue = index;
        }
        if (lastSlot > firstValue)
            return resume;

        // targets in source order: the values run in that order; a store whose value is a plain local computes nothing
        struct Var {
            std::shared_ptr<Expression> target, value;
            bool local = false, moved = false;
            std::string name;
        };
        std::vector<Var> vars;
        size_t nextStore = 0;
        const auto takeStore = [&](size_t store) {
            std::shared_ptr<Expression> target;
            if (const auto index = NodeCast<IndexExpressionNode>(stores[store]->left))
                target = Fission::MakeShared<IndexExpressionNode>(*index);
            else
                target = Fission::MakeShared<MemberExpressionNode>(*NodeCast<MemberExpressionNode>(stores[store]->left));
            for (auto *slot : TargetSlots(target))
                for (size_t index = 0; index < preps.size(); ++index)
                    if (roles[index] == Role::Slot && IsName(*slot, preps[index].name))
                        *slot = preps[index].value;
            vars.push_back({target, stores[store]->right, false, false, {}});
        };
        const auto directStoresBefore = [&](size_t limit) {
            for (; nextStore < limit; ++nextStore) {
                if (!LocalName(stores[nextStore]->right))
                    return false;
                takeStore(nextStore);
            }
            return true;
        };
        std::vector<std::string> movedOrder;
        for (size_t index = firstValue; index < preps.size(); ++index) {
            // a store of a plain local computes nothing, so it may stand anywhere before the next computed store
            while (nextStore < stores.size() && LocalName(stores[nextStore]->right) &&
                   std::ranges::none_of(preps, [&](const Prep &prep) { return IsName(stores[nextStore]->right, prep.name); }))
                takeStore(nextStore++);
            switch (roles[index]) {
            case Role::Value: {
                const auto store = static_cast<size_t>(valueStore[index]);
                if (store < nextStore || !directStoresBefore(store))
                    return resume;
                takeStore(store);
                vars.back().value = preps[index].value;
                ++nextStore;
                break;
            }
            case Role::Direct:
                vars.push_back({preps[index].target, preps[index].value, true, false, preps[index].name});
                break;
            case Role::Moved: {
                const auto move = std::ranges::find_if(moves, [&](const auto &entry) { return entry.second == preps[index].name; });
                const auto *name = LocalName(move->first);
                vars.push_back({move->first, preps[index].value, true, true, *name});
                movedOrder.push_back(*name);
                break;
            }
            case Role::Slot:
                return resume;
            }
        }
        if (!directStoresBefore(stores.size()) || vars.size() < 2 || movedOrder.size() != moves.size())
            return resume;
        for (size_t index = 0; index < moves.size(); ++index)
            if (const auto *name = LocalName(moves[index].first); !name || *name != movedOrder[index])
                return resume;

        // the compiler's own choice: a local takes a temporary exactly when a value after it, an indexed target's value, or a
        // target's table or key reads it
        std::vector<std::string> assigned;
        std::vector<std::string> conflicts;
        const auto visit = [&](const std::shared_ptr<Expression> &expression) {
            for (const auto &name : assigned)
                if (expression && DeclarationHoister::ExpressionMentions(expression, name) && !std::ranges::contains(conflicts, name))
                    conflicts.push_back(name);
        };
        for (const auto &var : vars)
            if (var.local) {
                if (std::ranges::contains(assigned, var.name))
                    return resume;
                visit(var.value);
                assigned.push_back(var.name);
            }
        for (const auto &var : vars)
            if (!var.local) {
                visit(var.value);
                for (const auto *slot : TargetSlots(var.target))
                    visit(*slot);
            }
        for (const auto &var : vars)
            if (var.local && var.moved != std::ranges::contains(conflicts, var.name))
                return resume;

        // an assigned temporary is dead past this list only when the list declares it and no closure holds it; checked last,
        // since it scans back over the block
        for (size_t index = 0; index < preps.size(); ++index) {
            if (roles[index] == Role::Direct || preps[index].declared)
                continue;
            const auto &name = preps[index].name;
            size_t declaration = start;
            while (declaration-- > 0 && !DeclaresName(stmts[declaration], name)) {
            }
            if (declaration >= start)
                return resume;
            for (size_t at = declaration; at < start; ++at)
                if (DeclarationHoister::StatementCapturesNameInClosure(stmts[at], name))
                    return resume;
        }

        // a temporary's next write declares it again; nothing may read it before that
        std::vector<std::pair<size_t, std::shared_ptr<Statement>>> redeclare;
        for (size_t index = 0; index < preps.size(); ++index) {
            if (roles[index] == Role::Direct)
                continue;
            const auto &name = preps[index].name;
            if (!mentions.From(end, name))
                continue;
            const auto later = std::find_if(stmts.begin() + static_cast<std::ptrdiff_t>(end), stmts.end(),
                                            [&](const auto &statement) { return DeclarationHoister::Mentions(statement, name); });
            if (later == stmts.end())
                continue;
            const auto write = NodeCast<AssignmentStatementNode>(*later);
            const auto *written = write && write->extraLeft.empty() ? LocalName(write->left) : nullptr;
            if (!written || *written != name || DeclarationHoister::ExpressionMentions(write->right, name))
                return resume;
            if (preps[index].declared)
                redeclare.emplace_back(static_cast<size_t>(later - stmts.begin()), Fission::MakeShared<VariableDeclarationNode>(write->left, write->right));
        }
        for (auto &[index, declaration] : redeclare)
            stmts[index] = std::move(declaration);

        auto folded = Fission::MakeShared<AssignmentStatementNode>(vars.front().target, vars.front().value);
        for (size_t index = 1; index < vars.size(); ++index) {
            folded->extraLeft.push_back(vars[index].target);
            folded->extraRight.push_back(vars[index].value);
        }
        m_folded.insert(folded.get());
        stmts[start] = folded;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(start + 1), stmts.begin() + static_cast<std::ptrdiff_t>(end));
        mentions.Erased(start, end);
        return start;
    }

    std::unordered_set<const Statement *> m_folded;

    // returns the next statement a fold can start at: a run no move ends, or one that ends in another local's move, fails from
    // every declaration it passes
    size_t Fold(std::vector<std::shared_ptr<Statement>> &stmts, size_t start) {
        const auto resume = start + 1;
        const auto first = NodeCast<VariableDeclarationNode>(stmts[start]);
        if (!first || !first->value || HasDeclaredType(*first) || first->bExported || !first->extraIdentifiers.empty() || !LocalName(first->identifier))
            return resume;
        std::vector<Entry> entries;
        boost::unordered_flat_map<std::string_view, size_t> temporaries;
        size_t indexed = 0;
        // where the run first declares `name`
        const auto declared = [&](const std::string &name) -> std::optional<size_t> {
            for (; indexed < entries.size(); ++indexed)
                if (!entries[indexed].temporary.empty())
                    temporaries.try_emplace(*LocalName(NodeCast<VariableDeclarationNode>(stmts[start + indexed])->identifier), start + indexed);
            const auto found = temporaries.find(name);
            return found == temporaries.end() ? std::nullopt : std::optional{found->second};
        };
        size_t at = start;
        for (; at < stmts.size(); ++at) {
            if (const auto declaration = NodeCast<VariableDeclarationNode>(stmts[at])) {
                const auto *name = declaration->value && !HasDeclaredType(*declaration) && !declaration->bExported && declaration->extraIdentifiers.empty()
                                       ? LocalName(declaration->identifier)
                                       : nullptr;
                if (!name)
                    return at;
                // from here on the name is this local's
                if (const auto hidden = declared(*name))
                    return *hidden + 1;
                entries.push_back({nullptr, declaration->value, *name});
                continue;
            }
            const auto assignment = NodeCast<AssignmentStatementNode>(stmts[at]);
            if (!assignment || !assignment->extraLeft.empty() || !LocalName(assignment->left))
                return at;
            if (const auto *moved = LocalName(assignment->right))
                if (const auto declaration = declared(*moved)) {
                    if (*declaration != start)
                        return *declaration;
                    break;
                }
            entries.push_back({assignment->left, assignment->right, {}});
        }
        if (at == stmts.size())
            return at;
        size_t end = at;
        for (auto &entry : entries) {
            if (entry.temporary.empty())
                continue;
            const auto assignment = end < stmts.size() ? NodeCast<AssignmentStatementNode>(stmts[end]) : nullptr;
            const auto *moved = assignment && assignment->extraLeft.empty() && LocalName(assignment->left) ? LocalName(assignment->right) : nullptr;
            if (!moved || *moved != entry.temporary)
                return resume;
            entry.target = assignment->left;
            ++end;
        }
        if (entries.size() < 2)
            return resume;

        std::vector<std::string> targets;
        for (const auto &entry : entries) {
            const auto &name = *LocalName(entry.target);
            if (std::ranges::contains(targets, name))
                return resume;
            targets.push_back(name);
        }
        for (const auto &entry : entries) {
            if (entry.temporary.empty())
                continue;
            if (std::ranges::contains(targets, entry.temporary) ||
                std::ranges::any_of(entries, [&](const Entry &other) { return DeclarationHoister::ExpressionMentions(other.value, entry.temporary); }) ||
                std::any_of(stmts.begin() + static_cast<std::ptrdiff_t>(end), stmts.end(), [&](const auto &later) {
                    return DeclarationHoister::Mentions(later, entry.temporary);
                }) ||
                (m_tailScopeExpr && DeclarationHoister::ExpressionMentions(m_tailScopeExpr, entry.temporary)))
                return resume;
        }
        // the compiler's own choice: a local takes a temporary exactly when a later value reads it
        for (size_t index = 0; index < entries.size(); ++index) {
            const bool read = std::any_of(entries.begin() + static_cast<std::ptrdiff_t>(index + 1), entries.end(), [&](const Entry &later) {
                return DeclarationHoister::ExpressionMentions(later.value, targets[index]);
            });
            if (read == entries[index].temporary.empty())
                return resume;
            if (!read && HeldByClosure(targets[index]) &&
                std::any_of(entries.begin() + static_cast<std::ptrdiff_t>(index + 1), entries.end(), [](const Entry &later) { return RunsCode(later.value); }))
                return resume;
        }

        auto folded = Fission::MakeShared<AssignmentStatementNode>(entries.front().target, entries.front().value);
        for (size_t index = 1; index < entries.size(); ++index) {
            folded->extraLeft.push_back(entries[index].target);
            folded->extraRight.push_back(entries[index].value);
        }
        stmts[start] = folded;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(start + 1), stmts.begin() + static_cast<std::ptrdiff_t>(end));
        return resume;
    }
};
