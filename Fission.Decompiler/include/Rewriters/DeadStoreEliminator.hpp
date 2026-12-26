//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Analysis/KnownValues.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "Rewriters/DeadCodeSupport.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <initializer_list>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <vector>

// Drops each store whose value is never read: one to a variable, or into a table only that variable holds. What only a dropped
// store read counts as not read. A source may hold such stores too, so this is for programs an obfuscator filled with them.
class DeadStoreEliminator : Fission::KnownValues {
  public:
    DeadStoreEliminator() { m_followsConstants = true; }

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        for (int round = 0; round < kMaxRounds && Sweep(statements); ++round) {
        }
        JoinDeclarations(statements);
        auto turn = [](Body &body) { std::ranges::for_each(body, TurnEmptyArm); };
        Fission::VisitEveryBlock(statements, turn);
    }

    // Marks the tables nothing names again to stay: a compiler that folds the reads of a table's constant fields keeps the table.
    static void RetainUnreadTables(Body &root) {
        const Map map{root};
        for (uint32_t id = 0; id < map.Bindings().size(); ++id)
            if (const auto *declaration = map.Bindings()[id].occurrences.size() == 1 ? Fission::SoleDeclaration(map, id) : nullptr;
                declaration && AsLiteral<TableLiteralNode>(declaration->value))
                const_cast<VariableDeclarationNode *>(declaration)->bRetain = true;
    }

  private:
    using Block = std::shared_ptr<BlockStatementNode>;
    using Model = Fission::EffectModel;
    using Bits = std::span<uint64_t>;

    static constexpr int kMaxRounds = 4;
    static constexpr size_t kMaxWords = size_t{1} << 23;
    static constexpr uint32_t kNone = UINT32_MAX;

    // a simple statement, or the test or bounds of a branch or loop
    struct Node {
        // null for a test some code turns on
        Stmt statement;
        // what the test or bounds work out
        std::vector<Expr> tests;
        // the variables it reads, those of them it reads whole, those it gives another value, and those it changes the value of
        std::vector<uint32_t> reads, handed, writes, updated;
        // for a lone store: where to, whether that is a field of the table there, whether it is `x += value`, and the value
        uint32_t target = kNone;
        bool field = false, updates = false;
        Expr value;
        // no table or number can object to the key or the operator
        bool usual = true;
        // the binding of the table a field goes into
        uint32_t base = kNone;
        // it does nothing else
        bool plain = false;
        uint32_t next[2] = {kNone, kNone};
    };

    std::optional<Model> m_model;
    // the variables of the running function that are followed, by binding
    std::vector<uint32_t> m_slots;
    std::vector<Node> m_nodes;
    bool m_known = true;
    size_t m_words = 0;
    // at a node, the variables surely holding a number, and those holding a table nothing else does
    std::vector<uint64_t> m_numbers, m_tables;
    // and what variables hold; nothing for a node not come to yet
    std::vector<std::optional<State>> m_states;

    static bool Has(const std::span<const uint64_t> bits, const uint32_t slot) { return (bits[slot / 64] >> (slot % 64) & 1) != 0; }
    static void Set(const Bits bits, const uint32_t slot, const bool value = true) {
        const uint64_t bit = uint64_t{1} << (slot % 64);
        bits[slot / 64] = value ? bits[slot / 64] | bit : bits[slot / 64] & ~bit;
    }
    [[nodiscard]] Bits At(std::vector<uint64_t> &bits, const uint32_t node) const { return Bits{bits}.subspan(node * m_words, m_words); }

    bool Sweep(Body &root) {
        Load(root);
        boost::unordered_flat_set<const Statement *> dead;
        std::vector<std::vector<uint32_t>> followed(m_map->Functions().size());
        for (uint32_t id = 0; id < m_map->Bindings().size(); ++id) {
            const auto &variable = m_map->Bindings()[id];
            const bool local = variable.kind == Map::BindingKind::Local || variable.kind == Map::BindingKind::Parameter;
            if (local && variable.function < followed.size() && m_map->IsPrivate(id) && !variable.exported && !IsRetained(variable.declaration))
                followed[variable.function].push_back(id);
        }
        m_slots.assign(m_map->Bindings().size(), kNone);
        for (uint32_t index = 0; index < m_map->Functions().size(); ++index) {
            const auto *function = m_map->Functions()[index].node;
            if (function && !function->lpFunctionBody)
                continue;
            m_model.emplace(*m_map, index);
            for (uint32_t slot = 0; slot < followed[index].size(); ++slot)
                m_slots[followed[index][slot]] = slot;
            FindDead(function ? function->lpFunctionBody->body : root, index, followed[index].size(), dead);
            for (const uint32_t id : followed[index])
                m_slots[id] = kNone;
        }
        const bool changes = !dead.empty();
        // a declaration goes only with all that names the variable
        for (const auto &variable : m_map->Bindings()) {
            if (!variable.declaration || !dead.contains(variable.declaration) ||
                std::ranges::all_of(variable.occurrences, [&](const uint32_t at) { return dead.contains(m_map->Occurrences()[at].statement); }))
                continue;
            auto *declaration = const_cast<VariableDeclarationNode *>(static_cast<const VariableDeclarationNode *>(variable.declaration));
            declaration->value = nullptr;
            declaration->bConst = false;
            dead.erase(variable.declaration);
        }
        auto erase = [&](Body &body) { std::erase_if(body, [&](const Stmt &statement) { return dead.contains(statement.get()); }); };
        if (!dead.empty())
            Fission::VisitEveryBlock(root, erase);
        m_model.reset();
        m_map.reset();
        return changes;
    }

    // `if c then else S end` is `if not c then S end`
    static void TurnEmptyArm(const Stmt &statement) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || !branch->elseBranch || !branch->thenBranch->body.empty() || branch->elseBranch->body.empty())
            return;
        branch->condition = Fission::Conditions::Inverted(branch->condition);
        branch->thenBranch = std::exchange(branch->elseBranch, nullptr);
    }

    // `if c then ... return end` and the like
    static bool IsGuard(const Stmt &statement) {
        const auto *branch = NodeAs<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || branch->elseBranch || branch->thenBranch->body.empty())
            return false;
        const auto &last = branch->thenBranch->body.back();
        return last && (last->nodeKind == ASTNodeKind::ReturnExpression || last->nodeKind == ASTNodeKind::BreakStatement ||
                        last->nodeKind == ASTNodeKind::ContinueStatement);
    }

    // `local x` goes to the store that first names it, if all else that does is in the block after that; or altogether
    static void JoinDeclarations(Body &root) {
        const Map map{root};
        const auto bare = [&](const uint32_t binding) {
            const auto *declaration = binding == Map::kNone ? nullptr : Fission::SoleDeclaration(map, binding);
            const bool plain = declaration && !declaration->value && !declaration->bExported && !declaration->bRetain && !map.Bindings()[binding].uncertain;
            return plain ? declaration : nullptr;
        };
        boost::unordered_flat_set<const Statement *> gone;
        for (uint32_t id = 0; id < map.Bindings().size(); ++id)
            if (const auto *declaration = map.Bindings()[id].occurrences.size() == 1 ? bare(id) : nullptr)
                gone.insert(declaration);
        auto join = [&](Body &body) {
            boost::unordered_flat_set<const Statement *> declared;
            for (const auto &statement : body)
                if (statement && statement->nodeKind == ASTNodeKind::VariableDeclaration)
                    declared.insert(statement.get());
            const auto last = body.empty() ? std::nullopt : map.SpanOf(body.back().get());
            for (auto &statement : body) {
                const auto *assignment = NodeAs<AssignmentStatementNode>(statement);
                const uint32_t binding = assignment ? map.Of(assignment->left) : Map::kNone;
                const auto *declaration = bare(binding);
                if (!declaration)
                    continue;
                const auto &variable = map.Bindings()[binding];
                const auto &named = variable.occurrences;
                const bool within = !variable.captured && last && map.Occurrences()[named.back()].at < last->end;
                if (Fission::SoleStore(map.Occurrences()[named[1]]) != assignment || (!declared.contains(declaration) && !within))
                    continue;
                auto joined = Fission::MakeShared<VariableDeclarationNode>(*declaration);
                joined->value = assignment->right;
                statement = std::move(joined);
                gone.insert(declaration);
            }
            // `local x = 0` goes behind a guard that leaves and does not name it
            for (size_t index = body.size(); index-- > 0;) {
                const auto *declaration = NodeAs<VariableDeclarationNode>(body[index]);
                if (!declaration || !declaration->extraIdentifiers.empty() || declaration->bExported || !AsLiteral<NumberLiteralNode>(declaration->value))
                    continue;
                const uint32_t binding = map.Of(declaration->identifier);
                // an `until` names it, which a guard's `continue` goes on to
                if (binding == Map::kNone || !last || map.Occurrences()[map.Bindings()[binding].occurrences.back()].at >= last->end)
                    continue;
                for (size_t next = index + 1; next < body.size() && IsGuard(body[next]); ++next) {
                    const auto span = map.SpanOf(body[next].get());
                    if (!span || map.NamedIn(binding, *span))
                        break;
                    std::swap(body[next - 1], body[next]);
                }
            }
        };
        Fission::VisitEveryBlock(root, join);
        auto erase = [&](Body &body) { std::erase_if(body, [&](const Stmt &statement) { return gone.contains(statement.get()); }); };
        if (!gone.empty())
            Fission::VisitEveryBlock(root, erase);
    }

    void FindDead(const Body &body, const uint32_t function, const size_t count, boost::unordered_flat_set<const Statement *> &dead) {
        m_function = function;
        m_nodes.clear();
        m_known = count != 0;
        const uint32_t entry = Build(body, 0, kNone, kNone, kNone);
        m_words = (count + 63) / 64;
        if (!m_known || entry == kNone || m_nodes.size() * m_words > kMaxWords)
            return;
        FindFacts(entry);
        std::vector<uint64_t> live(m_nodes.size() * m_words), now(m_words);
        const auto after = [&](const uint32_t node) {
            std::ranges::fill(now, 0);
            for (const uint32_t next : m_nodes[node].next)
                if (next != kNone)
                    std::ranges::transform(now, At(live, next), now.begin(), std::bit_or{});
        };
        for (bool again = true; again;) {
            Fission::CheckDecompileDeadline();
            again = false;
            for (uint32_t id = 0; id < m_nodes.size(); ++id) {
                const auto &node = m_nodes[id];
                after(id);
                if (!IsDead(node, now)) {
                    for (const uint32_t slot : node.writes)
                        Set(now, slot, false);
                    for (const uint32_t slot : node.reads)
                        Set(now, slot);
                }
                if (const auto before = At(live, id); !std::ranges::equal(before, now)) {
                    std::ranges::copy(now, before.begin());
                    again = true;
                }
            }
        }
        for (uint32_t id = 0; id < m_nodes.size(); ++id) {
            after(id);
            if (IsDead(m_nodes[id], now))
                dead.insert(m_nodes[id].statement.get());
        }
    }

    static bool IsRetained(const Statement *declaration) {
        return declaration && declaration->nodeKind == ASTNodeKind::VariableDeclaration && static_cast<const VariableDeclarationNode *>(declaration)->bRetain;
    }

    static bool IsDead(const Node &node, const std::span<const uint64_t> after) {
        return node.plain && (node.target == kNone || !Has(after, node.target));
    }

    // The nodes run in `body[from, ...)` and then `next`; the first of them. A node comes after those it goes on to, but for the way
    // back in a loop.
    uint32_t Build(const Body &body, const size_t from, uint32_t next, const uint32_t breaks, const uint32_t continues) {
        for (size_t index = body.size(); index-- > from;)
            if (body[index])
                next = Build(body[index], next, breaks, continues);
        return next;
    }

    uint32_t Build(const Block &block, const uint32_t next, const uint32_t breaks, const uint32_t continues) {
        return block ? Build(block->body, 0, next, breaks, continues) : next;
    }

    uint32_t Build(const Stmt &statement, const uint32_t next, const uint32_t breaks, const uint32_t continues) {
        Fission::CheckDecompileDeadline();
        switch (statement->nodeKind) {
        case ASTNodeKind::BreakStatement:
            return breaks;
        case ASTNodeKind::ContinueStatement:
            return continues;
        case ASTNodeKind::BlockStatement:
            return Build(NodeAs<BlockStatementNode>(statement)->body, 0, next, breaks, continues);
        case ASTNodeKind::IfStatement: {
            const auto *branch = NodeAs<IfStatementNode>(statement);
            const uint32_t then = Build(branch->thenBranch, next, breaks, continues), otherwise = Build(branch->elseBranch, next, breaks, continues);
            const auto empty = [](const Block &arm) { return !arm || arm->body.empty(); };
            const uint32_t test = Test({branch->condition}, then, otherwise);
            if (empty(branch->thenBranch) && empty(branch->elseBranch)) {
                m_nodes[test].statement = statement;
                m_nodes[test].value = branch->condition;
            }
            return test;
        }
        case ASTNodeKind::WhileStatement: {
            const auto *loop = NodeAs<WhileStatementNode>(statement);
            const auto endless = AsLiteral<BooleanLiteralNode>(loop->condition);
            const uint32_t test = Test({loop->condition}, kNone, endless && endless->value ? kNone : next);
            const uint32_t body = Build(loop->body, test, next, test);
            m_nodes[test].next[0] = body;
            return test;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto *loop = NodeAs<RepeatStatementNode>(statement);
            const uint32_t test = Test({loop->condition}, kNone, next);
            const uint32_t body = Build(loop->body, test, next, test);
            m_nodes[test].next[0] = body;
            return body;
        }
        case ASTNodeKind::ForNumeric: {
            const auto *loop = NodeAs<ForNumericNode>(statement);
            return Counted(loop->lpLoopBody, {loop->startVariable, loop->maxIncreased, loop->increaseBy}, next);
        }
        case ASTNodeKind::ForGeneral: {
            const auto *loop = NodeAs<ForGeneralNode>(statement);
            return Counted(loop->body, {loop->generator, loop->state, loop->index}, next);
        }
        default:
            return Simple(statement, next);
        }
    }

    uint32_t Counted(const Block &body, const std::initializer_list<Expr> bounds, const uint32_t next) {
        const uint32_t pass = Test({}, kNone, next);
        const uint32_t first = Build(body, pass, next, pass);
        m_nodes[pass].next[0] = first;
        return Test(bounds, pass, kNone);
    }

    uint32_t Test(const std::initializer_list<Expr> expressions, const uint32_t yes, const uint32_t no) {
        Node node;
        for (const auto &expression : expressions)
            if (expression) {
                NoteReads(expression, node);
                node.tests.push_back(expression);
            }
        node.next[0] = yes;
        node.next[1] = no;
        m_nodes.push_back(std::move(node));
        return static_cast<uint32_t>(m_nodes.size() - 1);
    }

    uint32_t Simple(const Stmt &statement, const uint32_t next) {
        Node node;
        const auto span = m_map->SpanOf(statement.get());
        if (!span) {
            m_known = false;
            return next;
        }
        const auto &all = m_map->Occurrences();
        for (auto at = std::ranges::lower_bound(all, span->begin, {}, &Map::Occurrence::at); at != all.end() && at->at < span->end; ++at)
            Note(*at, node);
        if (statement->nodeKind != ASTNodeKind::ReturnExpression)
            node.next[0] = next;
        node.statement = statement;
        const Statement *store = ConstLocalMarker::Unwrapped(statement.get());
        if (store && store->nodeKind == ASTNodeKind::VariableDeclaration) {
            const auto *declaration = static_cast<const VariableDeclarationNode *>(store);
            if (declaration->extraIdentifiers.empty() && declaration->extraValues.empty() && declaration->value)
                SetStore(node, declaration->identifier, declaration->value);
        } else if (store && store->nodeKind == ASTNodeKind::AssignmentStatement) {
            const auto *assignment = static_cast<const AssignmentStatementNode *>(store);
            if (assignment->extraLeft.empty() && assignment->extraRight.empty())
                SetStore(node, assignment->left, assignment->right);
        } else if (store && store->nodeKind == ASTNodeKind::CompoundAssignment) {
            const auto *compound = static_cast<const CompoundBinaryExpressionNode *>(store);
            node.updates = true;
            node.usual = ConstLocalMarker::IsArithmetic(compound->op);
            if (compound->left && compound->left->nodeKind == ASTNodeKind::IdentifierExpression)
                SetStore(node, compound->left, compound->right);
        }
        m_nodes.push_back(std::move(node));
        return static_cast<uint32_t>(m_nodes.size() - 1);
    }

    void SetStore(Node &node, const Expr &target, const Expr &value) const {
        const auto *member = NodeAs<MemberExpressionNode>(target);
        const auto *index = NodeAs<IndexExpressionNode>(target);
        node.field = member || index;
        node.usual = node.usual && (!node.field || IsKey(member ? member->key : index->right));
        node.base = m_map->Of(member ? member->table : index ? index->left : target);
        node.target = node.base == Map::kNone ? kNone : m_slots[node.base];
        node.value = node.target != kNone ? value : nullptr;
    }

    // a key a store may use whatever the table holds
    static bool IsKey(const Expr &key) {
        const auto number = AsLiteral<NumberLiteralNode>(key);
        return AsLiteral<StringLiteralNode>(key) || (number && !Fission::IsNaNDouble(number->value));
    }

    [[nodiscard]] uint32_t SlotOf(const Expr &expression) const {
        const uint32_t binding = m_map->Of(expression);
        return binding == Map::kNone ? kNone : m_slots[binding];
    }

    void Note(const Map::Occurrence &occurrence, Node &node) const {
        const uint32_t slot = occurrence.binding == Map::kNone ? kNone : m_slots[occurrence.binding];
        if (slot == kNone)
            return;
        if (occurrence.access == Map::Access::Read || occurrence.access == Map::Access::ReadWrite)
            node.reads.push_back(slot);
        if (occurrence.access == Map::Access::Read && occurrence.use == Map::Use::Value)
            node.handed.push_back(slot);
        if (occurrence.access == Map::Access::Write || occurrence.access == Map::Access::Declare)
            node.writes.push_back(slot);
        if (occurrence.access == Map::Access::ReadWrite)
            node.updated.push_back(slot);
    }

    void NoteReads(const Expr &expression, Node &node) const {
        if (!expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return;
        if (const auto *occurrence = m_map->Find(expression.get()))
            Note(*occurrence, node);
        ForEachSubExpression(expression, [&](const Expr &child) { NoteReads(child, node); });
    }

    // What surely holds ahead of each node, and from that which stores do nothing else.
    void FindFacts(const uint32_t entry) {
        const size_t size = m_nodes.size() * m_words;
        m_numbers.assign(size, ~uint64_t{0});
        m_tables.assign(size, ~uint64_t{0});
        std::ranges::fill(At(m_numbers, entry), 0);
        std::ranges::fill(At(m_tables, entry), 0);
        m_states.assign(m_nodes.size(), std::nullopt);
        m_states[entry].emplace();
        std::vector<uint64_t> numbers(m_words), tables(m_words);
        std::vector<bool> pending(m_nodes.size());
        pending[entry] = true;
        for (bool again = true; again;) {
            Fission::CheckDecompileDeadline();
            again = false;
            for (auto id = static_cast<uint32_t>(m_nodes.size()); id-- > 0;) {
                if (!pending[id])
                    continue;
                pending[id] = false;
                const auto &node = m_nodes[id];
                std::ranges::copy(At(m_numbers, id), numbers.begin());
                std::ranges::copy(At(m_tables, id), tables.begin());
                PassBits(node, id, numbers, tables);
                State state = *m_states[id];
                if (node.tests.empty() && node.statement)
                    Step(node.statement, state);
                for (const auto &test : node.tests)
                    HandOut(test, state);
                for (const uint32_t next : node.next)
                    if (next != kNone && Narrow(next, numbers, tables, state)) {
                        pending[next] = true;
                        again = true;
                    }
            }
        }
        for (uint32_t id = 0; id < m_nodes.size(); ++id)
            if (auto &node = m_nodes[id]; node.value && m_states[id])
                node.plain = IsPlainStore(node, id) || IsKnownStore(node, *m_states[id]);
    }

    void PassBits(const Node &node, const uint32_t id, const Bits numbers, const Bits tables) {
        const bool stores = node.target != kNone && !node.field;
        const bool number = stores && node.usual && IsNumber(node.value, id) && (!node.updates || Has(numbers, node.target));
        const bool table = stores && !node.updates && AsLiteral<TableLiteralNode>(node.value);
        for (const uint32_t slot : node.handed)
            Set(tables, slot, false);
        for (const auto *slots : {&node.writes, &node.updated})
            for (const uint32_t slot : *slots) {
                Set(numbers, slot, number);
                Set(tables, slot, table);
            }
    }

    // takes what holds on one more way to the node; whether that leaves less than before
    bool Narrow(const uint32_t node, const Bits numbers, const Bits tables, const State &state) {
        const auto meet = [](const Bits to, const Bits by) {
            bool changed = false;
            for (size_t word = 0; word < to.size(); ++word) {
                changed = changed || (to[word] & ~by[word]) != 0;
                to[word] &= by[word];
            }
            return changed;
        };
        bool changed = meet(At(m_numbers, node), numbers);
        changed = meet(At(m_tables, node), tables) || changed;
        auto &held = m_states[node];
        if (!held) {
            held = state;
            return true;
        }
        return Meet(*held, state) || changed;
    }

    [[nodiscard]] bool IsPlainStore(const Node &node, const uint32_t id) {
        const bool known = node.updates ? Has(At(m_numbers, id), node.target) && IsNumber(node.value, id)
                                        : !node.field || Has(At(m_tables, id), node.target);
        return node.usual && known && IsPlain(node.value, id);
    }

    [[nodiscard]] bool IsKnownStore(const Node &node, const State &state) const {
        if (!node.tests.empty())
            return Evaluate(node.value, state).has_value();
        State after = state;
        return !(node.field && IsShared(state, node.base)) && Step(node.statement, after);
    }

    // whether it gives a number, if it gives anything
    [[nodiscard]] bool IsNumber(const Expr &expression, const uint32_t node) {
        if (!expression)
            return false;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression); unary && unary->op == "-")
            return IsNumber(unary->operand, node);
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression); binary && ConstLocalMarker::IsArithmetic(binary->op))
            return IsNumber(binary->left, node) && IsNumber(binary->right, node);
        const uint32_t slot = SlotOf(expression);
        return (slot != kNone && Has(At(m_numbers, node), slot)) || m_model->TypeOf(expression) == Model::Type::Number;
    }

    // a table with no metatable
    [[nodiscard]] bool IsBare(const Expr &expression, const uint32_t node) {
        const uint32_t slot = SlotOf(expression);
        return slot != kNone ? Has(At(m_tables, node), slot) : AsLiteral<TableLiteralNode>(expression) != nullptr;
    }

    // whether working the expression out does nothing but give its value
    [[nodiscard]] bool IsPlain(const Expr &expression, const uint32_t node) {
        if (!expression)
            return false;
        if (m_map->Of(expression) != Map::kNone)
            return true;
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue: {
            const auto table = AsLiteral<TableLiteralNode>(expression);
            return table ? std::ranges::all_of(table->expressions, [&](const Expr &entry) { return IsPlainEntry(entry, node); })
                         : m_model->OfExpression(expression).Unnoticed();
        }
        case ASTNodeKind::UnaryExpression: {
            const auto *unary = NodeAs<UnaryExpressionNode>(expression);
            if (unary->op == "not ")
                return IsPlain(unary->operand, node);
            if (unary->op == "#")
                return IsPlain(unary->operand, node) && (IsBare(unary->operand, node) || AsLiteral<StringLiteralNode>(unary->operand));
            return IsPlain(unary->operand, node) && IsNumber(unary->operand, node);
        }
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = NodeAs<BinaryExpressionNode>(expression);
            if (!IsPlain(binary->left, node) || !IsPlain(binary->right, node))
                return false;
            if (binary->op == "and" || binary->op == "or")
                return true;
            const bool numbers = IsNumber(binary->left, node) && IsNumber(binary->right, node);
            if (binary->op == "==" || binary->op == "~=")
                return numbers || IsScalar(binary->left) || IsScalar(binary->right);
            return binary->op != "=" && (numbers || m_model->OfExpression(expression).Unnoticed());
        }
        case ASTNodeKind::IfExpression: {
            const auto *choice = NodeAs<IfExpressionNode>(expression);
            return IsPlain(choice->condition, node) && IsPlain(choice->thenExpr, node) && IsPlain(choice->elseExpr, node);
        }
        case ASTNodeKind::MemberExpression: {
            const auto *member = NodeAs<MemberExpressionNode>(expression);
            return IsBare(member->table, node) && IsPlain(member->table, node);
        }
        case ASTNodeKind::IndexExpression: {
            const auto *index = NodeAs<IndexExpressionNode>(expression);
            return IsBare(index->left, node) && IsPlain(index->left, node) && IsPlain(index->right, node);
        }
        default:
            return m_model->OfExpression(expression).Unnoticed();
        }
    }

    [[nodiscard]] bool IsPlainEntry(const Expr &entry, const uint32_t node) {
        const auto *pair = NodeAs<BinaryExpressionNode>(entry);
        if (!pair || pair->op != "=")
            return IsPlain(entry, node);
        const auto *member = NodeAs<MemberExpressionNode>(pair->left);
        const bool named = pair->nodeKind == ASTNodeKind::BinaryExpression && NodeAs<IdentifierExpressionNode>(pair->left);
        return (named || IsKey(member && !member->table ? member->key : pair->left)) && IsPlain(pair->right, node);
    }
};
