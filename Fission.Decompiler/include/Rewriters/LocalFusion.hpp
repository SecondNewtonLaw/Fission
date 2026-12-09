// Fuses a single-use generated temporary into the adjacent statement that reads it.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <algorithm>
#include <cctype>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

class LocalFusion : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        m_settled.clear();
        m_nameIds.clear();
        boost::unordered_flat_set<const ASTNode *> seen;
        m_reuseSettled = !SharesNode(statements, seen);
        ASTRewriter::Run(statements);
        m_settled.clear();
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // A repeat body shares its scope with the `until` condition; the condition is not part of
        // this statement list, so a body-list usage count can miss reads from it.
        if (m_tailScopeExpr)
            return;
        m_names.clear();
        m_ids.clear();
        m_mentions.clear();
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
        if (m_reuseSettled)
            for (size_t i = 0; i < stmts.size() && i < m_names.size(); ++i)
                if (stmts[i])
                    m_settled.insert_or_assign(stmts[i], std::move(m_names[i]));
    }

  private:
    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    // the block being fused: per statement every name it may mention and a stable id (ids ascend in block order);
    // per name the ids of statements that mentioned it (erased and stale ids are filtered on visit) and its declaration count
    // names are interned per run; sets hold the ids
    using NameIds = boost::unordered_flat_set<uint32_t>;
    boost::unordered_flat_map<std::string, uint32_t> m_nameIds;
    std::vector<NameIds> m_names;
    std::vector<uint32_t> m_ids;
    boost::unordered_flat_map<uint32_t, std::vector<uint32_t>> m_mentions;
    boost::unordered_flat_map<std::string, size_t> m_declarations;
    // names of statements in finished child blocks: children are fused before their parent and a fusion rewrites only the
    // consumer's own expressions, so these stay exact while no node is reachable from two places
    boost::unordered_flat_map<std::shared_ptr<Statement>, NameIds> m_settled;

    uint32_t Intern(const std::string &name) { return m_nameIds.try_emplace(name, static_cast<uint32_t>(m_nameIds.size())).first->second; }
    bool m_reuseSettled = false;

    static bool SharesNode(const std::shared_ptr<Expression> &expression, boost::unordered_flat_set<const ASTNode *> &seen) {
        if (!expression || expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return false;
        if (!seen.insert(expression.get()).second)
            return true;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            return function->lpFunctionBody && SharesNode(function->lpFunctionBody->body, seen);
        }
        bool shared = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { shared = shared || SharesNode(child, seen); });
        return shared;
    }

    static bool SharesNode(const std::vector<std::shared_ptr<Statement>> &statements, boost::unordered_flat_set<const ASTNode *> &seen) {
        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (!seen.insert(statement.get()).second)
                return true;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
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
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression)) {
            if (identifier->identifier)
                names.insert(Intern(identifier->identifier->name));
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            for (const auto &captured : function->capturedNames)
                names.insert(Intern(captured));
            return;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            CollectNames(call->callee, names);
            for (const auto &argument : call->arguments)
                CollectNames(argument, names);
            for (const auto &result : call->rets)
                CollectNames(result, names);
            return;
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(expression)) {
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
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            for (const auto &captured : function->capturedNames)
                names.insert(Intern(captured));
            return;
        }
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            CollectNames(declaration->identifier, names);
            CollectNames(declaration->value, names);
            return;
        }
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            CollectNames(assignment->left, names);
            CollectNames(assignment->right, names);
            return;
        }
        if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement)) {
            CollectNames(compound->left, names);
            CollectNames(compound->right, names);
            return;
        }
        if (const auto loop = NodeCast<ForNumericNode>(statement))
            CollectNames(loop->loopVariable, names);
        else if (const auto loop = NodeCast<ForGeneralNode>(statement))
            for (const auto &binding : loop->loopVariables)
                CollectNames(binding, names);
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectNames(expression, names); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                if (const auto settled = m_reuseSettled && child ? m_settled.find(child) : m_settled.end(); settled != m_settled.end())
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
        const auto first = std::lower_bound(ids.begin(), ids.end(), m_ids[from]);
        const auto last = to >= m_ids.size() ? ids.end() : std::lower_bound(ids.begin(), ids.end(), m_ids[to]);
        const auto at = [&](uint32_t id) -> std::optional<size_t> {
            const auto slot = std::lower_bound(m_ids.begin(), m_ids.end(), id);
            if (slot == m_ids.end() || *slot != id)
                return std::nullopt;
            const auto index = static_cast<size_t>(slot - m_ids.begin());
            return m_names[index].contains(interned->second) ? std::optional(index) : std::nullopt;
        };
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

    void Fused(const std::vector<std::shared_ptr<Statement>> &stmts, size_t index) {
        if (index + 1 >= m_names.size())
            return;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index]))
            --m_declarations[IdentifierName(declaration->identifier)];
        auto previous = std::move(m_names[index + 1]);
        m_names[index + 1].clear();
        CollectNames(stmts[index + 1], m_names[index + 1]);
        for (const auto &name : m_names[index + 1])
            if (!previous.contains(name)) {
                auto &ids = m_mentions[name];
                ids.insert(std::lower_bound(ids.begin(), ids.end(), m_ids[index + 1]), m_ids[index + 1]);
            }
        m_names.erase(m_names.begin() + static_cast<std::ptrdiff_t>(index));
        m_ids.erase(m_ids.begin() + static_cast<std::ptrdiff_t>(index));
    }
    // fusion moves closures within a body but never drops one, so a body's capture answer stays valid
    std::map<std::pair<const void *, std::string>, bool> m_capturedMemo;
    std::map<std::pair<const void *, std::string>, size_t> m_readsMemo;

    // a closure sees every store to a binding it captures, wherever that closure sits in the function
    bool CapturedInFunction(const std::shared_ptr<Expression> &target, const std::string &name) {
        if (IsObservableIdentifier(target))
            return true;
        const auto *body = m_functionStack.empty() ? m_root : &m_functionStack.back()->lpFunctionBody->body;
        if (!body)
            return true;
        const auto [entry, inserted] = m_capturedMemo.try_emplace({body, name}, false);
        if (inserted) {
            Usage usage;
            for (const auto &statement : *body)
                CountStatement(statement, name, usage);
            entry->second = usage.captured;
        }
        return entry->second;
    }

    // an assignment to a binding declared in an enclosing block may be read after this block ends
    bool ReadOutside(const std::vector<std::shared_ptr<Statement>> &stmts, const std::string &name) {
        const auto *body = m_functionStack.empty() ? m_root : &m_functionStack.back()->lpFunctionBody->body;
        if (!body)
            return true;
        const auto [entry, inserted] = m_readsMemo.try_emplace({body, name}, 0);
        if (inserted) {
            Usage usage;
            for (const auto &statement : *body)
                CountStatement(statement, name, usage);
            entry->second = usage.reads;
        }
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
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expression);
            return IsMovableValue(member->table) && IsMovableValue(member->key);
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(expression);
            return IsMovableValue(index->left) && IsMovableValue(index->right);
        }
        case ASTNodeKind::UnaryExpression:
            return IsMovableValue(std::static_pointer_cast<UnaryExpressionNode>(expression)->operand);
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
            // and/or keep short-circuit evaluation; substituting the whole expression preserves it,
            // and the ordering gate in TryFuseAt refuses placement after an observable evaluation.
            return IsMovableValue(binary->left) && IsMovableValue(binary->right);
        }
        default:
            return false;
        }
    }

    static void CountExpression(const std::shared_ptr<Expression> &expression, const std::string &name, Usage &usage, bool read) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            const auto &identifier = std::static_pointer_cast<IdentifierExpressionNode>(expression)->identifier;
            if (identifier && identifier->name == name) {
                if (read)
                    ++usage.reads;
                else
                    ++usage.writes;
            }
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            if (function->capturedNames.contains(name)) {
                ++usage.reads;
                usage.captured = true;
            }
            return;
        }
        if (expression->nodeKind == ASTNodeKind::CallExpression) {
            const auto call = std::static_pointer_cast<CallExpressionNode>(expression);
            CountExpression(call->callee, name, usage, true);
            for (const auto &argument : call->arguments)
                CountExpression(argument, name, usage, true);
            for (const auto &result : call->rets)
                CountExpression(result, name, usage, false);
            return;
        }
        if (expression->nodeKind == ASTNodeKind::MethodCallExpression) {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(expression);
            CountExpression(call->calledOn, name, usage, true);
            for (const auto &argument : call->arguments)
                CountExpression(argument, name, usage, true);
            for (const auto &result : call->rets)
                CountExpression(result, name, usage, false);
            return;
        }
        if (const auto field = FieldValue(expression)) {
            CountExpression(*field, name, usage, read);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CountExpression(child, name, usage, read); });
    }

    // `{name = value}`: the key is a field name, not a read of a binding called `name`
    static std::shared_ptr<Expression> *FieldValue(const std::shared_ptr<Expression> &expression) {
        if (expression->nodeKind != ASTNodeKind::BinaryExpression)
            return nullptr;
        const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
        return binary->op == "=" ? &binary->right : nullptr;
    }

    static void CountStatement(const std::shared_ptr<Statement> &statement, const std::string &name, Usage &usage) {
        if (!statement)
            return;
        if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->capturedNames.contains(name)) {
                ++usage.reads;
                usage.captured = true;
            }
            return;
        }
        if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            if (IdentifierName(declaration->identifier) == name)
                ++usage.writes;
            CountExpression(declaration->value, name, usage, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            if (IdentifierName(assignment->left) == name)
                ++usage.writes;
            else
                CountExpression(assignment->left, name, usage, true);
            CountExpression(assignment->right, name, usage, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::CompoundAssignment) {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            if (IdentifierName(compound->left) == name) {
                ++usage.reads;
                ++usage.writes;
            } else {
                CountExpression(compound->left, name, usage, true);
            }
            CountExpression(compound->right, name, usage, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::ForNumeric) {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            if (IdentifierName(loop->loopVariable) == name)
                ++usage.writes;
            CountExpression(loop->startVariable, name, usage, true);
            CountExpression(loop->increaseBy, name, usage, true);
            CountExpression(loop->maxIncreased, name, usage, true);
        } else if (statement->nodeKind == ASTNodeKind::ForGeneral) {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            for (const auto &binding : loop->loopVariables)
                if (IdentifierName(binding) == name)
                    ++usage.writes;
            CountExpression(loop->generator, name, usage, true);
            CountExpression(loop->state, name, usage, true);
            CountExpression(loop->index, name, usage, true);
        }
        // the loop header expressions were counted above; counting them again would hide single-use reads
        if (statement->nodeKind != ASTNodeKind::ForNumeric && statement->nodeKind != ASTNodeKind::ForGeneral)
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CountExpression(expression, name, usage, true); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                CountStatement(child, name, usage);
        });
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
            return ReplaceReadInExpression(std::static_pointer_cast<UnaryExpressionNode>(slot)->operand, name, value);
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

    static bool ReplaceReadInStatement(const std::shared_ptr<Statement> &statement, const std::string &name, const std::shared_ptr<Expression> &value) {
        if (!statement)
            return false;
        if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            return ReplaceReadInExpression(declaration->value, name, value);
        }
        if (statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            return ReplaceReadInExpression(assignment->right, name, value);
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
    bool IsEffectFreeValue(const std::shared_ptr<Expression> &expression) const {
        return IsLiteralExpression(expression) || (IsIdentifierExpression(expression) && !IsObservableIdentifier(expression));
    }

    bool IsPureForOrdering(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
            return true;
        if (IsLiteralExpression(expression))
            return true;
        if (IsIdentifierExpression(expression))
            return !IsObservableIdentifier(expression);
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
    bool PrecededInExpression(const std::shared_ptr<Expression> &expression, const std::string &name) const {
        NameMentions mentions;
        return PrecededInExpression(expression, name, mentions);
    }

    // `mentions` caches ContainsName for `name` over this query; each level otherwise rescans its subtree
    bool PrecededInExpression(const std::shared_ptr<Expression> &expression, const std::string &name, NameMentions &mentions) const {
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

    bool PrecededByObservable(const std::shared_ptr<Statement> &statement, const std::string &name) const {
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
    bool ExprFirstEvaluatesName(const std::shared_ptr<Expression> &expression, const std::string &name) const {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return IdentifierName(expression) == name;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return ExprFirstEvaluatesName(unary->operand, name);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression))
            return ContainsName(binary->left, name) && ExprFirstEvaluatesName(binary->left, name);
        if (const auto member = NodeCast<MemberExpressionNode>(expression))
            return ExprFirstEvaluatesName(member->table, name);
        if (const auto index = NodeCast<IndexExpressionNode>(expression))
            return ExprFirstEvaluatesName(index->left, name);
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            if (ContainsName(call->callee, name))
                return ExprFirstEvaluatesName(call->callee, name);
            if (IdentifierName(call->callee).empty())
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
    bool IsFirstEvaluatedRead(const std::shared_ptr<Statement> &statement, const std::string &name) const {
        if (!statement)
            return false;
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement))
            return ExprFirstEvaluatesName(expression->expression, name);
        if (const auto branch = NodeCast<IfStatementNode>(statement))
            return ExprFirstEvaluatesName(branch->condition, name);
        if (const auto ret = NodeCast<ReturnStatementNode>(statement))
            return !ret->returnValues.empty() && ExprFirstEvaluatesName(ret->returnValues.front(), name);
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            // a store into a local's field evaluates nothing before its value
            bool plainTarget = !IdentifierName(assignment->left).empty();
            if (const auto member = NodeCast<MemberExpressionNode>(assignment->left))
                plainTarget = IsEffectFreeValue(member->table) && !ContainsName(member->table, name);
            else if (const auto index = NodeCast<IndexExpressionNode>(assignment->left))
                plainTarget = IsEffectFreeValue(index->left) && IsEffectFreeValue(index->right) && !ContainsName(index->left, name) &&
                              !ContainsName(index->right, name);
            return plainTarget && ExprFirstEvaluatesName(assignment->right, name);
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
            if (const auto target = NodeCast<IdentifierExpressionNode>(assignment->left); target && target->identifier && target->identifier->bHeldRegister)
                return false;
            sourceValue = assignment->right;
            fromAssignment = true;
            if (!sourceValue)
                return false;
        } else if (const auto expression = NodeCast<ExpressionStatementNode>(stmts[index]);
                   expression && stmts[index + 1]->nodeKind == ASTNodeKind::ForNumeric) {
            // `local n = f()` read once by the bounds of the loop that follows
            const auto call = NodeCast<CallExpressionNode>(expression->expression);
            if (!call || !call->bIsLocalDeclaration || call->rets.size() != 1)
                return false;
            if (const auto result = NodeCast<IdentifierExpressionNode>(call->rets.front());
                result && result->identifier && result->identifier->bHeldRegister)
                return false;
            name = IdentifierName(call->rets.front());
            auto value = Fission::MakeShared<CallExpressionNode>(*call);
            value->rets.clear();
            value->bIsLocalDeclaration = false;
            value->bConst = false;
            value->inlineCall = true;
            sourceValue = value;
        } else {
            return false;
        }
        const auto declared = NodeCast<VariableDeclarationNode>(stmts[index]);
        const auto declaredIdentifier = declared ? NodeCast<IdentifierExpressionNode>(declared->identifier) : nullptr;
        if (!IsGeneratedTemp(name) && !(declaredIdentifier && declaredIdentifier->identifier && declaredIdentifier->identifier->bSynthetic))
            return false;
        if (declaredIdentifier && declaredIdentifier->identifier && (declaredIdentifier->identifier->bHeldRegister || declaredIdentifier->identifier->bCopiedMerge))
            return false;
        // a for header takes a call bound, or the copy of a local it stages anyway; other computed bounds read better as their own local
        if (stmts[index + 1]->nodeKind == ASTNodeKind::ForNumeric && sourceValue->nodeKind != ASTNodeKind::CallExpression &&
            sourceValue->nodeKind != ASTNodeKind::MethodCallExpression && sourceValue->nodeKind != ASTNodeKind::IdentifierExpression)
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
        std::erase_if(m_readsMemo, [&](const auto &entry) { return entry.first.second == name; });
        return true;
    }
};
