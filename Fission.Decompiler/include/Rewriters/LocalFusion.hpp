// Fuses a single-use generated temporary into the adjacent statement that reads it.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeepChainSplitter.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <algorithm>
#include <cctype>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

class LocalFusion : public ASTRewriter {
  public:
    explicit LocalFusion(bool allowShuffledTemporaries = false) : m_allowShuffledTemporaries(allowShuffledTemporaries) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        m_settled.clear();
        m_nameIds.clear();
        m_reuseSettled.reset();
        ASTRewriter::Run(statements);
        m_settled.clear();
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // A repeat body shares its scope with the `until` condition; the condition is not part of
        // this statement list, so a body-list usage count can miss reads from it.
        if (m_tailScopeExpr)
            return;
        // a block with no temporary to fuse from leaves its names to the parent, which collects them on demand
        if (stmts.size() < 2 || std::none_of(stmts.begin(), stmts.end() - 1, MayStartFusion))
            return;
        m_indexed = false;
        // a fusion rewrites only its consumer, so the scan resumes at the statement now feeding that consumer
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t i = 0; i + 1 < stmts.size();) {
                if (TryFuseAt(stmts, i)) {
                    changed = true;
                    i = i == 0 ? 0 : i - 1;
                } else {
                    ++i;
                }
            }
        }
        if (m_indexed && *m_reuseSettled)
            for (size_t i = 0; i < stmts.size() && i < m_ids.size(); ++i)
                if (stmts[i])
                    m_settled.insert_or_assign(stmts[i], std::move(m_names[m_ids[i]]));
    }

  private:
    bool m_allowShuffledTemporaries = false;
    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // the block being fused, indexed when a definition passes every check its consumer alone answers; per statement a stable id (ids ascend in block order) and, by id, every name it may mention;
    // per name the ids of the statements that mention it and its declaration count
    // names are interned per run; sets hold the ids
    using NameIds = boost::unordered_flat_set<uint32_t>;
    boost::unordered_flat_map<std::string, uint32_t> m_nameIds;
    std::vector<NameIds> m_names;
    std::vector<uint32_t> m_ids;
    boost::unordered_flat_map<uint32_t, std::vector<uint32_t>> m_mentions;
    // a statement mentioning a name again counts once more for each time it mentioned it before
    boost::unordered_flat_map<uint64_t, size_t> m_droppedMentions;
    boost::unordered_flat_map<std::string, size_t> m_declarations;
    // names of statements in finished child blocks: children are fused before their parent and a fusion rewrites only the
    // consumer's own expressions, so these stay exact while no node is reachable from two places
    boost::unordered_flat_map<std::shared_ptr<Statement>, NameIds> m_settled;

    uint32_t Intern(const std::string &name) { return m_nameIds.try_emplace(name, static_cast<uint32_t>(m_nameIds.size())).first->second; }
    bool m_indexed = false;
    // set by the first block indexed: nothing is fused before that
    std::optional<bool> m_reuseSettled;

    void Index(const std::vector<std::shared_ptr<Statement>> &stmts) {
        if (std::exchange(m_indexed, true))
            return;
        if (!m_reuseSettled)
            m_reuseSettled = !SharesNode(*m_root, NextVisitStamp());
        m_names.clear();
        m_ids.clear();
        m_mentions.clear();
        m_droppedMentions.clear();
        m_declarations.clear();
        m_names.reserve(stmts.size());
        m_ids.reserve(stmts.size());
        for (const auto &statement : stmts) {
            const auto id = static_cast<uint32_t>(m_ids.size());
            m_ids.push_back(id);
            auto &names = m_names.emplace_back();
            CollectNames(statement, names);
            for (const auto &name : names)
                m_mentions[name].push_back(id);
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
                ++m_declarations[IdentifierName(declaration->identifier)];
        }
    }

    static bool SharesNode(const std::shared_ptr<Expression> &expression, uint32_t seen) {
        if (!expression || expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return false;
        if (!MarkVisited(expression.get(), seen))
            return true;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            auto *const function = static_cast<FunctionDeclarationNode *>(expression.get());
            return function->lpFunctionBody && SharesNode(function->lpFunctionBody->body, seen);
        }
        bool shared = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { shared = shared || SharesNode(child, seen); });
        return shared;
    }

    static bool SharesNode(const std::vector<std::shared_ptr<Statement>> &statements, uint32_t seen) {
        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (!MarkVisited(statement.get(), seen))
                return true;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                auto *const function = static_cast<FunctionDeclarationNode *>(statement.get());
                if (function->lpFunctionBody && SharesNode(function->lpFunctionBody->body, seen))
                    return true;
                continue;
            }
            bool shared = false;
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { shared = shared || SharesNode(expression, seen); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { shared = shared || SharesNode(body, seen); });
            if (shared)
                return true;
        }
        return false;
    }

    void CollectNames(const std::shared_ptr<Expression> &expression, NameIds &names) {
        if (!expression)
            return;
        if (auto *const identifier = NodeAs<IdentifierExpressionNode>(expression)) {
            if (identifier->identifier)
                names.insert(Intern(identifier->identifier->name));
            return;
        }
        if (auto *const function = NodeAs<FunctionDeclarationNode>(expression)) {
            for (const auto &captured : function->capturedNames)
                names.insert(Intern(captured));
            return;
        }
        if (auto *const call = NodeAs<CallExpressionNode>(expression)) {
            CollectNames(call->callee, names);
            for (const auto &argument : call->arguments)
                CollectNames(argument, names);
            for (const auto &result : call->rets)
                CollectNames(result, names);
            return;
        }
        if (auto *const call = NodeAs<NameCallExpressionNode>(expression)) {
            CollectNames(call->calledOn, names);
            for (const auto &argument : call->arguments)
                CollectNames(argument, names);
            for (const auto &result : call->rets)
                CollectNames(result, names);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectNames(child, names); });
    }

    void CollectNames(const std::shared_ptr<Statement> &statement, NameIds &names) {
        if (!statement)
            return;
        if (auto *const function = NodeAs<FunctionDeclarationNode>(statement)) {
            for (const auto &captured : function->capturedNames)
                names.insert(Intern(captured));
            return;
        }
        if (auto *const declaration = NodeAs<VariableDeclarationNode>(statement)) {
            CollectNames(declaration->identifier, names);
            CollectNames(declaration->value, names);
            return;
        }
        if (auto *const assignment = NodeAs<AssignmentStatementNode>(statement)) {
            CollectNames(assignment->left, names);
            CollectNames(assignment->right, names);
            return;
        }
        if (auto *const compound = NodeAs<CompoundBinaryExpressionNode>(statement)) {
            CollectNames(compound->left, names);
            CollectNames(compound->right, names);
            return;
        }
        if (auto *const loop = NodeAs<ForNumericNode>(statement))
            CollectNames(loop->loopVariable, names);
        else if (auto *const loop = NodeAs<ForGeneralNode>(statement))
            for (const auto &binding : loop->loopVariables)
                CollectNames(binding, names);
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectNames(expression, names); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                if (const auto settled = *m_reuseSettled && child ? m_settled.find(child) : m_settled.end(); settled != m_settled.end())
                    names.insert(settled->second.begin(), settled->second.end());
                else
                    CollectNames(child, names);
        });
    }

    // visits the statements in [from, to) that may mention the name, in block order or reversed; stops when `visit` returns false
    template <typename Visit> bool ForEachMention(const std::string &name, size_t from, size_t to, bool backward, Visit &&visit) const {
        const auto interned = m_nameIds.find(name);
        if (interned == m_nameIds.end())
            return true;
        const auto list = m_mentions.find(interned->second);
        if (list == m_mentions.end() || from >= to || from >= m_ids.size())
            return true;
        const auto &ids = list->second;
        const auto first = std::ranges::lower_bound(ids, m_ids[from]);
        const auto last = to >= m_ids.size() ? ids.end() : std::ranges::lower_bound(ids, m_ids[to]);
        const auto at = [&](uint32_t id) { return MentionAt(interned->second, id); };
        if (backward) {
            for (auto it = last; it != first;)
                if (const auto index = at(*--it); index && !visit(*index))
                    return false;
        } else {
            for (auto it = first; it != last; ++it)
                if (const auto index = at(*it); index && !visit(*index))
                    return false;
        }
        return true;
    }

    std::optional<size_t> MentionAt(uint32_t name, uint32_t id) const {
        const auto slot = std::lower_bound(m_ids.begin(), m_ids.end(), id);
        if (slot == m_ids.end() || *slot != id)
            return std::nullopt;
        return m_names[id].contains(name) ? std::optional(static_cast<size_t>(slot - m_ids.begin())) : std::nullopt;
    }
    static uint64_t MentionKey(uint32_t name, uint32_t id) { return static_cast<uint64_t>(name) << 32 | id; }
    static size_t DropMention(std::vector<uint32_t> &ids, uint32_t id) {
        const auto held = std::ranges::equal_range(ids, id);
        const auto copies = held.size();
        ids.erase(held.begin(), held.end());
        return copies;
    }
    void Fused(const std::vector<std::shared_ptr<Statement>> &stmts, size_t index) {
        if (index + 1 >= m_ids.size())
            return;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index]))
            --m_declarations[IdentifierName(declaration->identifier)];
        const auto consumer = m_ids[index + 1];
        auto &names = m_names[consumer];
        auto previous = std::move(names);
        names.clear();
        CollectNames(stmts[index + 1], names);
        for (const auto &name : names)
            if (!previous.contains(name)) {
                auto &ids = m_mentions[name];
                size_t copies = 1;
                if (const auto dropped = m_droppedMentions.find(MentionKey(name, consumer)); dropped != m_droppedMentions.end()) {
                    copies += dropped->second;
                    m_droppedMentions.erase(dropped);
                }
                ids.insert(std::ranges::lower_bound(ids, consumer), copies, consumer);
            }
        for (const auto &name : previous)
            if (!names.contains(name))
                if (const auto list = m_mentions.find(name); list != m_mentions.end())
                    if (const auto copies = DropMention(list->second, consumer))
                        m_droppedMentions[MentionKey(name, consumer)] += copies;
        for (const auto &name : m_names[m_ids[index]])
            if (const auto list = m_mentions.find(name); list != m_mentions.end())
                DropMention(list->second, m_ids[index]);
        m_ids.erase(m_ids.begin() + static_cast<std::ptrdiff_t>(index));
    }
    // fusion moves closures within a body but never drops one, so a body's capture answer stays valid
    std::map<std::pair<const void *, std::string>, bool> m_capturedMemo;
    // by name first, so a fusion drops one name's entries without walking the rest
    boost::unordered_flat_map<std::string, boost::unordered_flat_map<const void *, size_t>> m_readsMemo;

    // a closure sees every store to a binding it captures, wherever that closure sits in the function
    bool CapturedInFunction(const std::shared_ptr<Expression> &target, const std::string &name) {
        if (IsObservableIdentifier(target))
            return true;
        const auto *body = m_functionStack.empty() ? m_root : &m_functionStack.back()->lpFunctionBody->body;
        if (!body)
            return true;
        const auto [entry, inserted] = m_capturedMemo.try_emplace({body, name}, false);
        if (inserted)
            entry->second = BodyUsage(*body, name).captured;
        return entry->second;
    }

    // an assignment to a binding declared in an enclosing block may be read after this block ends
    bool ReadOutside(const std::vector<std::shared_ptr<Statement>> &stmts, const std::string &name) {
        const auto *body = m_functionStack.empty() ? m_root : &m_functionStack.back()->lpFunctionBody->body;
        if (!body)
            return true;
        const auto [entry, inserted] = m_readsMemo[name].try_emplace(body, 0);
        if (inserted)
            entry->second = BodyUsage(*body, name).reads;
        Usage local;
        ForEachMention(name, 0, stmts.size(), false, [&](size_t index) {
            CountStatement(stmts[index], name, local);
            return true;
        });
        return entry->second > local.reads;
    }

    struct Usage {
        size_t reads = 0;
        size_t writes = 0;
        bool captured = false;
    };

    static bool IsGeneratedTemp(std::string_view name) {
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        for (const char character : name)
            if (!std::isalnum(static_cast<unsigned char>(character)) && character != '_')
                return false;
        return true;
    }

    // the definitions TryFuseAt can start from, before any check past the name
    static bool MayStartFusion(const std::shared_ptr<Statement> &statement) {
        std::shared_ptr<Expression> target;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier); identifier && identifier->identifier && identifier->identifier->bSynthetic)
                return true;
            target = declaration->identifier;
        } else if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            target = assignment->left;
        } else if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->rets.size() == 1)
                target = call->rets.front();
            else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression); method && method->rets.size() == 1)
                target = method->rets.front();
        }
        const auto identifier = NodeCast<IdentifierExpressionNode>(target);
        return identifier && identifier->identifier && IsGeneratedTemp(identifier->identifier->name);
    }

    static std::string IdentifierName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier)
            return {};
        return identifier->identifier->name;
    }

    // Reorder-neutral table contents: literals and identifier reads, with plain `name = value`
    // fields only. Computed keys (`[expr] =`) can call user code or raise (e.g. a nil key) and are
    // never reorderable.
    static bool IsSimpleTableValue(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->op == "=") {
            const bool plainKey = AsLiteral<StringLiteralNode>(binary->left) != nullptr || binary->left->nodeKind == ASTNodeKind::IdentifierExpression;
            if (!plainKey)
                return false;
            return IsSimpleTableValue(binary->right);
        }
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return true;
        if (expression->nodeKind != ASTNodeKind::LiteralValue)
            return false;
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            for (const auto &entry : table->expressions)
                if (!IsSimpleTableValue(entry))
                    return false;
        }
        return true;
    }

    // Only effect-free values: moving one one statement later cannot reorder a call, allocation or error.
    static bool IsMovableValue(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            return true;
        case ASTNodeKind::LiteralValue:
            return IsSimpleTableValue(expression);
        case ASTNodeKind::MemberExpression: {
            auto *const member = static_cast<MemberExpressionNode *>(expression.get());
            return IsMovableValue(member->table) && IsMovableValue(member->key);
        }
        case ASTNodeKind::IndexExpression: {
            auto *const index = static_cast<IndexExpressionNode *>(expression.get());
            return IsMovableValue(index->left) && IsMovableValue(index->right);
        }
        case ASTNodeKind::UnaryExpression:
            return IsMovableValue(static_cast<UnaryExpressionNode *>(expression.get())->operand);
        case ASTNodeKind::BinaryExpression: {
            auto *const binary = static_cast<BinaryExpressionNode *>(expression.get());
            // and/or keep short-circuit evaluation; substituting the whole expression preserves it,
            // and the ordering gate in TryFuseAt refuses placement after an observable evaluation.
            return IsMovableValue(binary->left) && IsMovableValue(binary->right);
        }
        default:
            return false;
        }
    }

    // one name's usage, or every name's at once
    struct OneName {
        const std::string &name;
        Usage &usage;
        void Access(const std::string &seen, const bool read) const {
            if (seen == name)
                ++(read ? usage.reads : usage.writes);
        }
        void Update(const std::string &seen) const {
            if (seen == name) {
                ++usage.reads;
                ++usage.writes;
            }
        }
        void Capture(const std::unordered_set<std::string> &captured) const {
            if (captured.contains(name)) {
                ++usage.reads;
                usage.captured = true;
            }
        }
    };
    struct EveryName {
        boost::unordered_flat_map<std::string, Usage> &usages;
        void Access(const std::string &seen, const bool read) const {
            if (!seen.empty())
                ++(read ? usages[seen].reads : usages[seen].writes);
        }
        void Update(const std::string &seen) const {
            if (!seen.empty()) {
                ++usages[seen].reads;
                ++usages[seen].writes;
            }
        }
        void Capture(const std::unordered_set<std::string> &captured) const {
            for (const auto &seen : captured) {
                ++usages[seen].reads;
                usages[seen].captured = true;
            }
        }
    };

    static void CountExpression(const std::shared_ptr<Expression> &expression, const std::string &name, Usage &usage, bool read) {
        CountExpressionInto(expression, OneName{name, usage}, read);
    }

    template <class Sink> static void CountExpressionInto(const std::shared_ptr<Expression> &expression, const Sink &sink, bool read) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (const auto &identifier = static_cast<IdentifierExpressionNode *>(expression.get())->identifier)
                sink.Access(identifier->name, read);
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            sink.Capture(static_cast<FunctionDeclarationNode *>(expression.get())->capturedNames);
            return;
        }
        if (expression->nodeKind == ASTNodeKind::CallExpression) {
            auto *const call = static_cast<CallExpressionNode *>(expression.get());
            CountExpressionInto(call->callee, sink, true);
            for (const auto &argument : call->arguments)
                CountExpressionInto(argument, sink, true);
            for (const auto &result : call->rets)
                CountExpressionInto(result, sink, false);
            return;
        }
        if (expression->nodeKind == ASTNodeKind::MethodCallExpression) {
            auto *const call = static_cast<NameCallExpressionNode *>(expression.get());
            CountExpressionInto(call->calledOn, sink, true);
            for (const auto &argument : call->arguments)
                CountExpressionInto(argument, sink, true);
            for (const auto &result : call->rets)
                CountExpressionInto(result, sink, false);
            return;
        }
        if (const auto field = FieldValue(expression)) {
            CountExpressionInto(*field, sink, read);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CountExpressionInto(child, sink, read); });
    }

    // `{name = value}`: the key is a field name, not a read of a binding called `name`
    static std::shared_ptr<Expression> *FieldValue(const std::shared_ptr<Expression> &expression) {
        if (expression->nodeKind != ASTNodeKind::BinaryExpression)
            return nullptr;
        auto *const binary = static_cast<BinaryExpressionNode *>(expression.get());
        return binary->op == "=" ? &binary->right : nullptr;
    }

    static void CountStatement(const std::shared_ptr<Statement> &statement, const std::string &name, Usage &usage) {
        CountStatementInto(statement, OneName{name, usage});
    }

    template <class Sink> static void CountStatementInto(const std::shared_ptr<Statement> &statement, const Sink &sink) {
        if (!statement)
            return;
        // a bare target is the binding itself; anything else is an expression whose parts are read
        const auto target = [&](const std::shared_ptr<Expression> &expression, const bool update) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier) {
                if (update)
                    sink.Update(identifier->identifier->name);
                else
                    sink.Access(identifier->identifier->name, false);
            } else {
                CountExpressionInto(expression, sink, true);
            }
        };
        if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            sink.Capture(static_cast<FunctionDeclarationNode *>(statement.get())->capturedNames);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            auto *const declaration = static_cast<VariableDeclarationNode *>(statement.get());
            sink.Access(IdentifierName(declaration->identifier), false);
            CountExpressionInto(declaration->value, sink, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            auto *const assignment = static_cast<AssignmentStatementNode *>(statement.get());
            target(assignment->left, false);
            CountExpressionInto(assignment->right, sink, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::CompoundAssignment) {
            auto *const compound = static_cast<CompoundBinaryExpressionNode *>(statement.get());
            target(compound->left, true);
            CountExpressionInto(compound->right, sink, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::ForNumeric) {
            auto *const loop = static_cast<ForNumericNode *>(statement.get());
            sink.Access(IdentifierName(loop->loopVariable), false);
            CountExpressionInto(loop->startVariable, sink, true);
            CountExpressionInto(loop->increaseBy, sink, true);
            CountExpressionInto(loop->maxIncreased, sink, true);
        } else if (statement->nodeKind == ASTNodeKind::ForGeneral) {
            auto *const loop = static_cast<ForGeneralNode *>(statement.get());
            for (const auto &binding : loop->loopVariables)
                sink.Access(IdentifierName(binding), false);
            CountExpressionInto(loop->generator, sink, true);
            CountExpressionInto(loop->state, sink, true);
            CountExpressionInto(loop->index, sink, true);
        }
        // the loop header expressions were counted above; counting them again would hide single-use reads
        if (statement->nodeKind != ASTNodeKind::ForNumeric && statement->nodeKind != ASTNodeKind::ForGeneral)
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CountExpressionInto(expression, sink, true); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                CountStatementInto(child, sink);
        });
    }

    // every name's usage in a body, counted once: fusion moves a value into the next statement unchanged, so only the fused
    // name's counts move afterwards, and that name is counted again on its own
    std::map<const void *, boost::unordered_flat_map<std::string, Usage>> m_bodyUsages;
    boost::unordered_flat_set<std::string> m_fusedNames;

    Usage BodyUsage(const std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
        Usage usage;
        if (m_fusedNames.contains(name)) {
            for (const auto &statement : body)
                CountStatement(statement, name, usage);
            return usage;
        }
        auto [usages, fresh] = m_bodyUsages.try_emplace(&body);
        if (fresh)
            for (const auto &statement : body)
                CountStatementInto(statement, EveryName{usages->second});
        if (const auto found = usages->second.find(name); found != usages->second.end())
            usage = found->second;
        return usage;
    }

    // a value bound by `local x = f()` kept one result; in a slot that would spread every result it needs `(f())`
    static std::shared_ptr<Expression> AdjustedToOne(const std::shared_ptr<Expression> &value) {
        if (const auto call = NodeCast<CallExpressionNode>(value)) {
            if (call->bReturnsOne)
                return value;
            auto copy = Fission::MakeShared<CallExpressionNode>(*call);
            copy->bAdjustToOne = true;
            return copy;
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(value)) {
            auto copy = Fission::MakeShared<NameCallExpressionNode>(*call);
            copy->bAdjustToOne = true;
            return copy;
        }
        return value;
    }

    static bool ReplaceReadInList(std::vector<std::shared_ptr<Expression>> &list, const std::string &name, const std::shared_ptr<Expression> &value) {
        for (size_t i = 0; i < list.size(); ++i) {
            if (i + 1 == list.size() && list[i] && list[i]->nodeKind == ASTNodeKind::IdentifierExpression && IdentifierName(list[i]) == name) {
                list[i] = AdjustedToOne(value);
                return true;
            }
            if (ReplaceReadInExpression(list[i], name, value))
                return true;
        }
        return false;
    }

    static bool ReplaceReadInExpression(std::shared_ptr<Expression> &slot, const std::string &name, const std::shared_ptr<Expression> &value) {
        if (!slot)
            return false;
        if (slot->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (IdentifierName(slot) != name)
                return false;
            slot = value;
            return true;
        }
        if (const auto field = FieldValue(slot))
            return ReplaceReadInExpression(*field, name, value);
        switch (slot->nodeKind) {
        case ASTNodeKind::BinaryExpression:
        case ASTNodeKind::TableBinaryExpression: {
            auto binary = std::static_pointer_cast<BinaryExpressionNode>(slot);
            if (ReplaceReadInExpression(binary->left, name, value))
                return true;
            return ReplaceReadInExpression(binary->right, name, value);
        }
        case ASTNodeKind::UnaryExpression:
            return ReplaceReadInExpression(static_cast<UnaryExpressionNode *>(slot.get())->operand, name, value);
        case ASTNodeKind::IndexExpression: {
            auto index = std::static_pointer_cast<IndexExpressionNode>(slot);
            if (ReplaceReadInExpression(index->left, name, value))
                return true;
            return ReplaceReadInExpression(index->right, name, value);
        }
        case ASTNodeKind::MemberExpression: {
            auto member = std::static_pointer_cast<MemberExpressionNode>(slot);
            if (ReplaceReadInExpression(member->table, name, value))
                return true;
            return ReplaceReadInExpression(member->key, name, value);
        }
        case ASTNodeKind::IfExpression: {
            auto conditional = std::static_pointer_cast<IfExpressionNode>(slot);
            if (ReplaceReadInExpression(conditional->condition, name, value))
                return true;
            if (ReplaceReadInExpression(conditional->thenExpr, name, value))
                return true;
            return ReplaceReadInExpression(conditional->elseExpr, name, value);
        }
        case ASTNodeKind::CallExpression: {
            auto call = std::static_pointer_cast<CallExpressionNode>(slot);
            if (ReplaceReadInExpression(call->callee, name, value))
                return true;
            return ReplaceReadInList(call->arguments, name, value);
        }
        case ASTNodeKind::MethodCallExpression: {
            auto call = std::static_pointer_cast<NameCallExpressionNode>(slot);
            if (ReplaceReadInExpression(call->calledOn, name, value))
                return true;
            return ReplaceReadInList(call->arguments, name, value);
        }
        case ASTNodeKind::LiteralValue: {
            if (auto table = AsLiteral<TableLiteralNode>(slot))
                return ReplaceReadInList(table->expressions, name, value);
            return false;
        }
        default:
            return false;
        }
    }

    bool ReplaceReadInStatement(const std::shared_ptr<Statement> &statement, const std::string &name, const std::shared_ptr<Expression> &value) {
        if (!statement)
            return false;
        if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            return ReplaceReadInExpression(declaration->value, name, value);
        }
        if (statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            if (ReplaceReadInExpression(assignment->right, name, value))
                return true;
            return m_allowShuffledTemporaries && ReplaceReadInExpression(assignment->left, name, value);
        }
        if (statement->nodeKind == ASTNodeKind::ReturnExpression) {
            auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            return ReplaceReadInList(ret->returnValues, name, value);
        }
        if (statement->nodeKind == ASTNodeKind::ExpressionStatement) {
            auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
            return ReplaceReadInExpression(expression->expression, name, value);
        }
        bool found = false;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            found = found || ReplaceReadInExpression(const_cast<std::shared_ptr<Expression> &>(expression), name, value);
        });
        return found;
    }

    // `name = expr` or `name = f(...)` with no self-reference: the binding is definitely replaced
    // here, so any later use observes the new value, not the declaration being fused.
    static bool RedeclaresName(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return IdentifierName(declaration->identifier) == name;
        const auto expression = NodeCast<ExpressionStatementNode>(statement);
        const auto call = expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr;
        const auto method = expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr;
        const auto declares = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool local) {
            return local && std::ranges::any_of(rets, [&](const auto &result) { return IdentifierName(result) == name; });
        };
        return (call && declares(call->rets, call->bIsLocalDeclaration)) || (method && declares(method->rets, method->bIsLocalDeclaration));
    }

    // a later `local name` that does not read the old binding ends it: every mention past it is the new local
    static bool ShadowsName(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!RedeclaresName(statement, name))
            return false;
        Usage usage;
        CountStatement(statement, name, usage);
        return usage.reads == 0 && !usage.captured;
    }

    static bool IsDirectOverwrite(const std::shared_ptr<Statement> &statement, const std::string &name) {
        const auto readsName = [&](const std::shared_ptr<Expression> &expression) {
            Usage usage;
            CountExpression(expression, name, usage, true);
            return usage.reads != 0;
        };
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement))
            return IdentifierName(assignment->left) == name && !readsName(assignment->right);
        const auto expression = NodeCast<ExpressionStatementNode>(statement);
        if (!expression)
            return false;
        const auto isCallWrite = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool isDeclaration, const std::shared_ptr<Expression> &receiver,
                                     const std::vector<std::shared_ptr<Expression>> &arguments) {
            if (isDeclaration || rets.size() != 1 || IdentifierName(rets.front()) != name)
                return false;
            if (receiver && readsName(receiver))
                return false;
            return std::ranges::none_of(arguments, readsName);
        };
        if (const auto call = NodeCast<CallExpressionNode>(expression->expression))
            return isCallWrite(call->rets, call->bIsLocalDeclaration, call->callee, call->arguments);
        if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression))
            return isCallWrite(call->rets, call->bIsLocalDeclaration, call->calledOn, call->arguments);
        return false;
    }

    // A direct argument to `typeof`/`type`/`rawget`/`getmetatable` is a stateless inspection: the
    // source idiom is `typeof(object.field)`, so fusing a same-named reused temporary into it is
    // safe even when a later assignment rebinds the name.
    static bool IsInspectionCallee(const std::shared_ptr<Expression> &callee) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(callee);
        if (!identifier || !identifier->identifier)
            return false;
        const auto &name = identifier->identifier->name;
        return name == "typeof" || name == "type" || name == "rawget" || name == "getmetatable";
    }

    static bool InspectsName(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto call = NodeCast<CallExpressionNode>(expression); call && IsInspectionCallee(call->callee)) {
            if (std::ranges::any_of(call->arguments, [&](const auto &argument) { return IdentifierName(argument) == name; }))
                return true;
        }
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            if (!found)
                found = InspectsName(child, name);
        });
        return found;
    }

    static bool StatementInspectsName(const std::shared_ptr<Statement> &statement, const std::string &name) {
        bool found = false;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            if (!found)
                found = InspectsName(expression, name);
        });
        return found;
    }

    static bool IsLiteralExpression(const std::shared_ptr<Expression> &expression) {
        return expression && expression->nodeKind == ASTNodeKind::LiteralValue && !AsLiteral<TableLiteralNode>(expression);
    }

    static bool IsIdentifierExpression(const std::shared_ptr<Expression> &expression) {
        return expression && expression->nodeKind == ASTNodeKind::IdentifierExpression;
    }

    // Literals and reads of this frame's locals cannot invoke a metamethod or be observed by one, so
    // moving them later in a statement is invisible. Upvalues/globals and everything else can.
    bool IsEffectFreeValue(const std::shared_ptr<Expression> &expression) {
        return IsLiteralExpression(expression) || (IsIdentifierExpression(expression) && !ObservableName(expression));
    }

    // a sibling closure that captures the local can write it from any call, wherever that closure sits
    bool ObservableName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && CapturedInFunction(expression, identifier->identifier->name);
    }

    bool IsPureForOrdering(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return true;
        if (IsLiteralExpression(expression))
            return true;
        if (IsIdentifierExpression(expression))
            return !ObservableName(expression);
        // a global-rooted member read (`math.sqrt`) is stdlib access, not user code
        if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
            const auto root = NodeCast<IdentifierExpressionNode>(member->table);
            return root && root->identifier && root->identifier->bIsGlobal;
        }
        // table constructors run no user code themselves; only their elements can
        if (const auto table = AsLiteral<TableLiteralNode>(expression))
            return std::ranges::all_of(table->expressions, [&](const auto &element) { return IsPureForOrdering(element); });
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->op == "=")
            return IsPureForOrdering(binary->left) && IsPureForOrdering(binary->right);
        // creating a closure captures values but runs no user code
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return true;
        return false;
    }

    using NameMentions = boost::unordered_flat_map<const Expression *, bool>;

    static bool ContainsName(const std::shared_ptr<Expression> &expression, const std::string &name, NameMentions &mentions) {
        if (!expression)
            return false;
        if (const auto known = mentions.find(expression.get()); known != mentions.end())
            return known->second;
        bool found = false;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            found = IdentifierName(expression) == name;
        else if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            found = false;
        else if (const auto field = FieldValue(expression))
            found = ContainsName(*field, name, mentions);
        else
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                if (!found)
                    found = ContainsName(child, name, mentions);
            });
        mentions.emplace(expression.get(), found);
        return found;
    }

    static bool ContainsName(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return IdentifierName(expression) == name;
        // A closure body is not evaluated here; captures do not make this expression touch the name.
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return false;
        if (const auto field = FieldValue(expression))
            return ContainsName(*field, name);
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            if (!found)
                found = ContainsName(child, name);
        });
        return found;
    }

    // True when evaluating this expression performs an observable step before reaching `name`.
    bool PrecededInExpression(const std::shared_ptr<Expression> &expression, const std::string &name) {
        NameMentions mentions;
        return PrecededInExpression(expression, name, mentions);
    }

    // `mentions` caches ContainsName for `name` over this query; each level otherwise rescans its subtree
    bool PrecededInExpression(const std::shared_ptr<Expression> &expression, const std::string &name, NameMentions &mentions) {
        if (!expression || !ContainsName(expression, name, mentions))
            return false;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return false;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression)) {
            if (ContainsName(binary->left, name, mentions))
                return PrecededInExpression(binary->left, name, mentions);
            // a short-circuit right operand may never run: the value would lose its unconditional evaluation
            if (binary->op == "and" || binary->op == "or")
                return true;
            return !IsPureForOrdering(binary->left) || PrecededInExpression(binary->right, name, mentions);
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return PrecededInExpression(unary->operand, name, mentions);
        if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
            if (ContainsName(member->table, name, mentions))
                return PrecededInExpression(member->table, name, mentions);
            return !IsPureForOrdering(member->table) || PrecededInExpression(member->key, name, mentions);
        }
        if (const auto index = NodeCast<IndexExpressionNode>(expression)) {
            if (ContainsName(index->left, name, mentions))
                return PrecededInExpression(index->left, name, mentions);
            return !IsPureForOrdering(index->left) || PrecededInExpression(index->right, name, mentions);
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            if (ContainsName(call->callee, name, mentions))
                return PrecededInExpression(call->callee, name, mentions);
            // The callee binding is read before the arguments, but standard/library callees are not
            // affected by a fused arithmetic chain; only argument evaluation counts as an observation.
            bool prior = !IsIdentifierExpression(call->callee) && call->callee->nodeKind != ASTNodeKind::MemberExpression &&
                         !IsPureForOrdering(call->callee);
            for (const auto &argument : call->arguments) {
                if (ContainsName(argument, name, mentions))
                    return prior || PrecededInExpression(argument, name, mentions);
                if (!IsPureForOrdering(argument))
                    prior = true;
            }
            return false;
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(expression)) {
            if (ContainsName(call->calledOn, name, mentions))
                return PrecededInExpression(call->calledOn, name, mentions);
            bool prior = !IsPureForOrdering(call->calledOn);
            for (const auto &argument : call->arguments) {
                if (ContainsName(argument, name, mentions))
                    return prior || PrecededInExpression(argument, name, mentions);
                if (!IsPureForOrdering(argument))
                    prior = true;
            }
            return false;
        }
        if (const auto conditional = NodeCast<IfExpressionNode>(expression)) {
            if (ContainsName(conditional->condition, name, mentions))
                return PrecededInExpression(conditional->condition, name, mentions);
            return true;
        }
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            bool prior = false;
            for (const auto &element : table->expressions) {
                if (ContainsName(element, name, mentions))
                    return prior || PrecededInExpression(element, name, mentions);
                if (!IsPureForOrdering(element))
                    prior = true;
            }
            return false;
        }
        return false;
    }

    bool PrecededByObservable(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        if (const auto ret = NodeCast<ReturnStatementNode>(statement)) {
            bool prior = false;
            for (const auto &value : ret->returnValues) {
                if (ContainsName(value, name))
                    return prior || PrecededInExpression(value, name);
                if (!IsPureForOrdering(value))
                    prior = true;
            }
            return false;
        }
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return PrecededInExpression(declaration->value, name);
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            // `t[k] = v` evaluates t and k before v; reading a named table observes nothing
            const auto observes = [&](const std::shared_ptr<Expression> &part) { return !IsIdentifierExpression(part) && !IsPureForOrdering(part); };
            if (const auto index = NodeCast<IndexExpressionNode>(assignment->left)) {
                if (ContainsName(index->left, name) || ContainsName(index->right, name))
                    return PrecededInExpression(index, name);
                if (observes(index->left) || observes(index->right))
                    return true;
            } else if (const auto member = NodeCast<MemberExpressionNode>(assignment->left)) {
                if (ContainsName(member->table, name))
                    return PrecededInExpression(member->table, name);
                if (observes(member->table))
                    return true;
            }
            return PrecededInExpression(assignment->right, name);
        }
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement))
            return PrecededInExpression(expression->expression, name);
        if (const auto iff = NodeCast<IfStatementNode>(statement))
            return PrecededInExpression(iff->condition, name);
        if (const auto loop = NodeCast<WhileStatementNode>(statement))
            return PrecededInExpression(loop->condition, name);
        if (const auto loop = NodeCast<RepeatStatementNode>(statement))
            return PrecededInExpression(loop->condition, name);
        if (const auto loop = NodeCast<ForGeneralNode>(statement))
            return PrecededInExpression(loop->generator, name);
        if (const auto loop = NodeCast<ForNumericNode>(statement)) {
            bool prior = false;
            for (const auto &bound : {loop->startVariable, loop->maxIncreased, loop->increaseBy}) {
                if (ContainsName(bound, name))
                    return prior || PrecededInExpression(bound, name);
                if (bound && !IsPureForOrdering(bound))
                    prior = true;
            }
            return false;
        }
        return true;
    }

    static bool IsTableFreezeCall(const std::shared_ptr<Expression> &expression) {
        const auto call = NodeCast<CallExpressionNode>(expression);
        if (!call)
            return false;
        const auto member = NodeCast<MemberExpressionNode>(call->callee);
        if (!member)
            return false;
        const auto root = NodeCast<IdentifierExpressionNode>(member->table);
        const auto key = AsLiteral<StringLiteralNode>(member->key);
        return root && root->identifier && root->identifier->name == "table" && key && key->value == "freeze";
    }

    static bool ReturnValuesTableFreeze(const std::shared_ptr<Statement> &statement) {
        const auto ret = NodeCast<ReturnStatementNode>(statement);
        return ret && ret->returnValues.size() == 1 && IsTableFreezeCall(ret->returnValues.front());
    }

    // True when the expression reaches `name` before evaluating anything with an observable effect.
    // Identifier reads and literals are order-neutral; callees of a plain name are lookups.
    bool ExprFirstEvaluatesName(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return IdentifierName(expression) == name;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return ExprFirstEvaluatesName(unary->operand, name);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression)) {
            if (ContainsName(binary->left, name))
                return ExprFirstEvaluatesName(binary->left, name);
            // the right operand of and/or may not run at all
            return binary->op != "and" && binary->op != "or" && IsEffectFreeValue(binary->left) && ExprFirstEvaluatesName(binary->right, name);
        }
        if (const auto member = NodeCast<MemberExpressionNode>(expression))
            return ExprFirstEvaluatesName(member->table, name);
        if (const auto index = NodeCast<IndexExpressionNode>(expression))
            return ExprFirstEvaluatesName(index->left, name);
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            if (ContainsName(call->callee, name))
                return ExprFirstEvaluatesName(call->callee, name);
            if (IdentifierName(call->callee).empty() && !IsPureForOrdering(call->callee))
                return false;
            // literals, this frame's locals and closure creation before it observe nothing
            for (const auto &argument : call->arguments) {
                if (ContainsName(argument, name))
                    return ExprFirstEvaluatesName(argument, name);
                if (!IsEffectFreeValue(argument) && argument->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                    return false;
            }
            return false;
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(expression))
            return ContainsName(call->calledOn, name) && ExprFirstEvaluatesName(call->calledOn, name);
        return false;
    }

    // True when the statement evaluates the named binding before anything that can have an effect.
    bool IsFirstEvaluatedRead(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement))
            return ExprFirstEvaluatesName(expression->expression, name);
        if (const auto branch = NodeCast<IfStatementNode>(statement))
            return ExprFirstEvaluatesName(branch->condition, name);
        if (const auto ret = NodeCast<ReturnStatementNode>(statement))
            return !ret->returnValues.empty() && ExprFirstEvaluatesName(ret->returnValues.front(), name);
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            if (!m_allowShuffledTemporaries) {
                // a store into a local's field evaluates nothing before its value
                bool plainTarget = !IdentifierName(assignment->left).empty();
                if (const auto member = NodeCast<MemberExpressionNode>(assignment->left))
                    plainTarget = IsEffectFreeValue(member->table) && !ContainsName(member->table, name);
                else if (const auto index = NodeCast<IndexExpressionNode>(assignment->left))
                    plainTarget = IsEffectFreeValue(index->left) && IsEffectFreeValue(index->right) && !ContainsName(index->left, name) &&
                                  !ContainsName(index->right, name);
                return plainTarget && ExprFirstEvaluatesName(assignment->right, name);
            }
            // a store into a local's field evaluates nothing before its value
            if (const auto member = NodeCast<MemberExpressionNode>(assignment->left)) {
                if (ContainsName(member->table, name))
                    return ExprFirstEvaluatesName(member->table, name);
                if (!IsEffectFreeValue(member->table))
                    return false;
            } else if (const auto index = NodeCast<IndexExpressionNode>(assignment->left)) {
                if (ContainsName(index->left, name))
                    return ExprFirstEvaluatesName(index->left, name);
                if (ContainsName(index->right, name))
                    return IsEffectFreeValue(index->left) && ExprFirstEvaluatesName(index->right, name);
                if (!IsEffectFreeValue(index->left) || !IsEffectFreeValue(index->right))
                    return false;
            } else if (!IdentifierName(assignment->left).empty()) {
                // identifier target evaluates nothing
            } else {
                return false;
            }
            return ExprFirstEvaluatesName(assignment->right, name);
        }
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return ExprFirstEvaluatesName(declaration->value, name);
        if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement))
            return ExprFirstEvaluatesName(compound->left, name);
        // Luau evaluates a numeric for's start, limit and step once, in that order
        if (const auto loop = NodeCast<ForNumericNode>(statement))
            for (const auto &bound : {loop->startVariable, loop->maxIncreased, loop->increaseBy}) {
                if (ContainsName(bound, name))
                    return ExprFirstEvaluatesName(bound, name);
                if (bound && bound->nodeKind != ASTNodeKind::IdentifierExpression && bound->nodeKind != ASTNodeKind::LiteralValue)
                    return false;
            }
        return false;
    }

    // true once the operands evaluated first nest `limit` deep, counted the way DeepChainSplitter counts them
    static bool SpineReaches(const Expression *expression, size_t limit) {
        for (size_t depth = 0; expression; ++depth) {
            if (depth >= limit)
                return true;
            switch (expression->nodeKind) {
            case ASTNodeKind::BinaryExpression: {
                const auto *binary = static_cast<const BinaryExpressionNode *>(expression);
                expression = binary->op == ".." || binary->op == "^" ? nullptr : binary->left.get();
                break;
            }
            case ASTNodeKind::UnaryExpression:
                expression = static_cast<const UnaryExpressionNode *>(expression)->operand.get();
                break;
            case ASTNodeKind::MemberExpression:
                expression = static_cast<const MemberExpressionNode *>(expression)->table.get();
                break;
            case ASTNodeKind::IndexExpression:
                expression = static_cast<const IndexExpressionNode *>(expression)->left.get();
                break;
            default:
                expression = nullptr;
            }
        }
        return false;
    }

    // which register a value sits in says nothing once the allocator shuffles them
    bool HeldByRegister(const std::shared_ptr<Identifier> &identifier) const { return identifier && identifier->bHeldRegister && !m_allowShuffledTemporaries; }

    bool TryFuseAt(std::vector<std::shared_ptr<Statement>> &stmts, size_t index) {
        std::string name;
        std::shared_ptr<Expression> sourceValue;
        bool fromAssignment = false;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index])) {
            if (!declaration->value || declaration->type.has_value() || declaration->bExported)
                return false;
            name = IdentifierName(declaration->identifier);
            sourceValue = declaration->value;
        } else if (const auto assignment = NodeCast<AssignmentStatementNode>(stmts[index])) {
            // A generated temp whose declaration was already fused can still receive its value in a
            // later statement (`local x = ...` removed, then `x = ...`). Treat that first write as a
            // definition, but never move a source binding.
            name = IdentifierName(assignment->left);
            // a store filling a bare `local` the bytecode declared is that local's value, not a temporary
            if (const auto target = NodeCast<IdentifierExpressionNode>(assignment->left); target && HeldByRegister(target->identifier))
                return false;
            sourceValue = assignment->right;
            fromAssignment = true;
            if (!sourceValue)
                return false;
        } else if (const auto expression = NodeCast<ExpressionStatementNode>(stmts[index]);
                   expression && (m_allowShuffledTemporaries || stmts[index + 1]->nodeKind == ASTNodeKind::ForNumeric)) {
            // `local x = f()` is an ExpressionStatement carrying the call's result binding
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression);
                (m_allowShuffledTemporaries || stmts[index + 1]->nodeKind == ASTNodeKind::ForNumeric) && call && call->bIsLocalDeclaration &&
                call->rets.size() == 1 && !call->bSpreadsVarArgs) {
                if (const auto result = NodeCast<IdentifierExpressionNode>(call->rets.front());
                    result && HeldByRegister(result->identifier))
                    return false;
                name = IdentifierName(call->rets.front());
                if (!IsGeneratedTemp(name))
                    return false;
                auto value = Fission::MakeShared<CallExpressionNode>(*call);
                value->rets.clear();
                value->bIsLocalDeclaration = false;
                value->bConst = false;
                value->inlineCall = true;
                sourceValue = value;
            } else if (m_allowShuffledTemporaries && [&] {
                           const auto method = NodeCast<NameCallExpressionNode>(expression->expression);
                           if (!method || !method->bIsLocalDeclaration || method->rets.size() != 1)
                               return false;
                           if (const auto result = NodeCast<IdentifierExpressionNode>(method->rets.front());
                               result && HeldByRegister(result->identifier))
                               return false;
                           name = IdentifierName(method->rets.front());
                           if (!IsGeneratedTemp(name))
                               return false;
                           auto value = Fission::MakeShared<NameCallExpressionNode>(*method);
                           value->rets.clear();
                           value->bIsLocalDeclaration = false;
                           value->bConst = false;
                           value->inlineCall = true;
                           sourceValue = value;
                           return true;
                       }()) {
            } else {
                return false;
            }
        } else {
            return false;
        }
        if (name.empty() || !sourceValue)
            return false;
        const auto declared = NodeCast<VariableDeclarationNode>(stmts[index]);
        const auto declaredIdentifier = declared ? NodeCast<IdentifierExpressionNode>(declared->identifier) : nullptr;
        if (!IsGeneratedTemp(name) && !(declaredIdentifier && declaredIdentifier->identifier && declaredIdentifier->identifier->bSynthetic))
            return false;
        if (declaredIdentifier && (HeldByRegister(declaredIdentifier->identifier) || (declaredIdentifier->identifier && declaredIdentifier->identifier->bCopiedMerge && !m_allowShuffledTemporaries)))
            return false;
        // a for header takes a call bound, or the copy of a local it stages anyway; other computed bounds read better as their own local
        if (stmts[index + 1]->nodeKind == ASTNodeKind::ForNumeric && sourceValue->nodeKind != ASTNodeKind::CallExpression &&
            sourceValue->nodeKind != ASTNodeKind::MethodCallExpression && sourceValue->nodeKind != ASTNodeKind::IdentifierExpression)
            return false;
        // a chain the compiler cannot recurse through stays split at its temporaries; fusing it on would also rescan it each time
        if (SpineReaches(sourceValue.get(), DeepChainSplitter::kChunk * 2))
            return false;
        // `local x = ...` truncates the varargs; inlining it into an expression changes the bytecode
        // shape of the spread even where the value is the same.
        if (sourceValue->nodeKind == ASTNodeKind::VarArgExpression)
            return false;
        const bool movable = IsMovableValue(sourceValue);
        // Moving an effectful value one statement later is safe only when the consumer evaluates
        // nothing observable before it.
        if (!movable && !IsFirstEvaluatedRead(stmts[index + 1], name))
            return false;
        // An exported chunk is `local T = {...}; return table.freeze(T)`; inlining the table erases
        // the shape the export rewriter reconstructs `export` declarations from.
        if (AsLiteral<TableLiteralNode>(sourceValue) && ReturnValuesTableFreeze(stmts[index + 1]))
            return false;
        // `local t = {...}; for k, v in pairs(t)` is the source idiom; the constructor belongs in the
        // declaration, not the loop header.
        if (AsLiteral<TableLiteralNode>(sourceValue) && stmts[index + 1]->nodeKind == ASTNodeKind::ForGeneral)
            return false;
        if (stmts[index + 1]->nodeKind == ASTNodeKind::CompoundAssignment || stmts[index + 1]->nodeKind == ASTNodeKind::FunctionDeclarationNode ||
            stmts[index + 1]->nodeKind == ASTNodeKind::WhileStatement || stmts[index + 1]->nodeKind == ASTNodeKind::RepeatStatement)
            return false;

        Usage nextUsage;
        CountStatement(stmts[index + 1], name, nextUsage);
        // `local a, name, b = f(name)` reads the temp before declaring its successor; every later mention is the new local
        const bool consumerRedeclares = nextUsage.writes == 1 && RedeclaresName(stmts[index + 1], name);
        if (nextUsage.reads != 1 || (nextUsage.writes != 0 && !consumerRedeclares) || nextUsage.captured)
            return false;

        Index(stmts);
        // statements that may mention the name besides the definition and its consumer
        if (fromAssignment) {
            // An assignment to a temp that still has a declaration in this block is a rebind of that
            // local, not a fresh temporary: the source declared it and the store is its use.
            if (const auto declarations = m_declarations.find(name); declarations != m_declarations.end() && declarations->second != 0)
                return false;
            // a value read before this write in the block (or by the write itself) is carried, e.g. across loop iterations
            Usage before;
            CountExpression(sourceValue, name, before, true);
            ForEachMention(name, 0, index, true, [&](size_t other) {
                CountStatement(stmts[other], name, before);
                return before.reads == 0;
            });
            if (before.reads != 0)
                return false;
        }
        // Moving a value that can invoke a metamethod (index, arithmetic, concat, compare, call) into
        // the consumer would place it after anything the consumer evaluates first. `return calls,
        // result.value` must read `calls` only after the arithmetic ran, so refuse that placement.
        if (!IsEffectFreeValue(sourceValue) && PrecededByObservable(stmts[index + 1], name))
            return false;

        // The value is consumed by the very next statement. A later read would see whatever the
        // register holds then, which is safe only after an unconditional overwrite of this binding.
        size_t rebind = 0;
        if (consumerRedeclares) {
            if (!ForEachMention(name, 0, index, false, [&](size_t other) {
                    Usage usage;
                    CountStatement(stmts[other], name, usage);
                    return usage.reads == 0 && usage.writes == 0 && !usage.captured;
                }))
                return false;
        } else if (StatementInspectsName(stmts[index + 1], name)) {
            bool clean = true;
            ForEachMention(name, index + 2, stmts.size(), false, [&](size_t other) {
                if (IsDirectOverwrite(stmts[other], name)) {
                    rebind = other;
                    return false;
                }
                if (ShadowsName(stmts[other], name))
                    return false;
                Usage usage;
                CountStatement(stmts[other], name, usage);
                clean = usage.reads == 0 && usage.writes == 0 && !usage.captured;
                return clean;
            });
            if (!clean)
                return false;
        } else {
            // `local t = expr; target = t` is the source shape `target = expr`; a later temp rebind is
            // not a read of this binding. Other consumers keep the no-other-mention rule: a declaration
            // that a source local used once should stay a declaration.
            bool consumerStoresTemp = false;
            if (const auto nextAssignment = NodeCast<AssignmentStatementNode>(stmts[index + 1]); nextAssignment && nextAssignment->right)
                consumerStoresTemp = IdentifierName(nextAssignment->right) == name;
            const bool allowRebind = fromAssignment || consumerStoresTemp;
            bool clean = true;
            ForEachMention(name, 0, stmts.size(), false, [&](size_t other) {
                if (other == index || other == index + 1)
                    return true;
                // A rebind ends this binding's lifetime; later reads belong to the new value.
                if (allowRebind && other > index + 1 && IsDirectOverwrite(stmts[other], name)) {
                    rebind = other;
                    return false;
                }
                if (other > index + 1 && ShadowsName(stmts[other], name))
                    return false;
                Usage usage;
                CountStatement(stmts[other], name, usage);
                clean = usage.reads == 0 && usage.writes == 0 && !usage.captured;
                return clean;
            });
            if (!clean)
                return false;
        }

        if (fromAssignment && (CapturedInFunction(std::static_pointer_cast<AssignmentStatementNode>(stmts[index])->left, name) || ReadOutside(stmts, name)))
            return false;

        auto value = sourceValue;
        if (!ReplaceReadInStatement(stmts[index + 1], name, value))
            return false;
        // the declaration moved into its reader, so the later rebind now introduces the local
        if (!fromAssignment && rebind != 0) {
            if (const auto assignment = NodeCast<AssignmentStatementNode>(stmts[rebind])) {
                stmts[rebind] = Fission::MakeShared<VariableDeclarationNode>(assignment->left, assignment->right);
                ++m_declarations[name];
            } else if (const auto expression = NodeCast<ExpressionStatementNode>(stmts[rebind])) {
                if (const auto call = NodeCast<CallExpressionNode>(expression->expression))
                    call->bIsLocalDeclaration = true;
                else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression))
                    method->bIsLocalDeclaration = true;
            }
        }
        Fused(stmts, index);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
        m_fusedNames.insert(name);
        m_readsMemo.erase(name);
        return true;
    }
};
