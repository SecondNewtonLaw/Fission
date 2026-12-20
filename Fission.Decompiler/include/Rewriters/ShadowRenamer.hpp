// Renames bindings that would shadow an enclosing local. The parser marks a local as shadowing when
// a nested scope binds the same name as a visible outer binding; the benchmark multiplies readability
// down for every such local, and the reference sources overwhelmingly avoid them.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <format>
#include <memory>
#include <span>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ShadowRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &root) {
        std::unordered_set<std::string> visible;
        WalkBlock(root, visible);
    }

  private:
    using Names = boost::unordered_flat_set<std::string>;
    struct Renamable {
        std::shared_ptr<Statement> pinned;
        Names names;
        size_t synced = 0;
    };
    // every rename applied so far, in order; a cached set replays the ones after it so it never misses a name
    std::vector<std::pair<std::string, std::string>> m_renames;
    std::unordered_map<const Identifier *, std::string> m_parameterNames;
    boost::unordered_node_map<const Statement *, Renamable> m_renamable;

    // what RenameInStatement could rewrite in `statement`: a superset, so a statement without the name is left alone
    const Names &RenamableOf(const std::shared_ptr<Statement> &statement) {
        static const Names none;
        if (!statement)
            return none;
        auto found = m_renamable.find(statement.get());
        if (found == m_renamable.end()) {
            Names names;
            ScopeAwareRenamer::CollectRenamableNames(statement, names, [&](const std::shared_ptr<Statement> &child) {
                const auto &inner = RenamableOf(child);
                names.insert(inner.begin(), inner.end());
            });
            found = m_renamable.emplace(statement.get(), Renamable{statement, std::move(names), m_renames.size()}).first;
        }
        auto &entry = found->second;
        for (; entry.synced < m_renames.size(); ++entry.synced)
            if (entry.names.contains(m_renames[entry.synced].first))
                entry.names.insert(m_renames[entry.synced].second);
        return entry.names;
    }

    static void CollectDeclNames(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &out) {
        if (!statement)
            return;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier); identifier && identifier->identifier)
                out.insert(identifier->identifier->name);
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement);
            function && function->bIsLocalDeclaration && function->functionName.find_first_of(".:") == std::string::npos)
            out.insert(function->functionName);
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            const auto collectRets = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool declares) {
                if (!declares)
                    return;
                for (const auto &result : rets)
                    if (const auto identifier = NodeCast<IdentifierExpressionNode>(result); identifier && identifier->identifier)
                        out.insert(identifier->identifier->name);
            };
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression))
                collectRets(call->rets, call->bIsLocalDeclaration);
            else if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression))
                collectRets(call->rets, call->bIsLocalDeclaration);
        }
    }

    static void CollectLoopBindings(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &out) {
        if (const auto loop = NodeCast<ForNumericNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(loop->loopVariable); identifier && identifier->identifier)
                out.insert(identifier->identifier->name);
        }
        if (const auto loop = NodeCast<ForGeneralNode>(statement))
            for (const auto &binding : loop->loopVariables)
                if (const auto identifier = NodeCast<IdentifierExpressionNode>(binding); identifier && identifier->identifier)
                    out.insert(identifier->identifier->name);
    }

    // below the suffix each name last got, every one was taken then and still is while no scope has closed since
    boost::unordered_flat_map<std::string, std::pair<uint64_t, int>> m_lastSuffix;
    uint64_t m_closedScopes = 0;

    // per name, the statements of one block whose RenamableOf holds it, kept in step with the renames since it was built
    struct BlockNames {
        boost::unordered_flat_map<std::string, std::vector<size_t>> at;
        size_t synced = 0;
        const std::vector<size_t> &Of(const std::string &name) const {
            static const std::vector<size_t> none;
            const auto found = at.find(name);
            return found == at.end() ? none : found->second;
        }
    };
    BlockNames &Indexed(std::optional<BlockNames> &index, const std::vector<std::shared_ptr<Statement>> &body) {
        if (!index) {
            auto &built = index.emplace();
            for (size_t at = 0; at < body.size(); ++at)
                for (const auto &name : RenamableOf(body[at]))
                    built.at[name].push_back(at);
            built.synced = m_renames.size();
        }
        for (; index->synced < m_renames.size(); ++index->synced) {
            const auto &[from, to] = m_renames[index->synced];
            const auto found = index->at.find(from);
            if (found == index->at.end() || from == to)
                continue;
            auto source = found->second;
            auto &target = index->at[to];
            std::vector<size_t> merged;
            merged.reserve(source.size() + target.size());
            std::ranges::set_union(source, target, std::back_inserter(merged));
            target = std::move(merged);
        }
        return *index;
    }

    // `region` and `trailing` are what the renamed binding will cover: a name read there resolves elsewhere and must not be captured;
    // `index`, when given, answers for the region, the statements of its block from `from` on
    std::string FreeName(
        const std::string &name, const std::unordered_set<std::string> &taken, std::span<const std::shared_ptr<Statement>> region,
        const std::shared_ptr<Expression> &trailing = nullptr, const BlockNames *index = nullptr, const size_t from = 0
    ) {
        if (!taken.contains(name))
            return name;
        Names trailingNames;
        auto nested = [&](const std::shared_ptr<Statement> &child) {
            const auto &inner = RenamableOf(child);
            trailingNames.insert(inner.begin(), inner.end());
        };
        ScopeAwareRenamer::CollectRenamableNamesExpr(trailing, trailingNames, nested);
        const auto read = [&](const std::string &candidate) {
            if (trailingNames.contains(candidate))
                return true;
            if (index) {
                const auto &at = index->Of(candidate);
                return std::ranges::lower_bound(at, from) != at.end();
            }
            for (const auto &statement : region)
                if (RenamableOf(statement).contains(candidate))
                    return true;
            return false;
        };
        auto &[closed, last] = m_lastSuffix[name];
        int suffix = closed == m_closedScopes ? std::max(last + 1, 2) : 2;
        std::string candidate;
        for (;; ++suffix) {
            candidate = std::format("{}_{}", name, suffix);
            if (!taken.contains(candidate) && !read(candidate))
                break;
        }
        closed = m_closedScopes;
        last = suffix - 1;
        return candidate;
    }

    // a later `local name` or `local function name` in the same block binds a new local: from there on `name` is that one
    static bool Rebinds(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration && function->functionName == name;
        const auto bindsResult = [&](const std::vector<std::shared_ptr<Expression>> &rets) {
            return std::ranges::any_of(rets, [&](const std::shared_ptr<Expression> &result) {
                const auto identifier = NodeCast<IdentifierExpressionNode>(result);
                return identifier && identifier->identifier && identifier->identifier->name == name;
            });
        };
        if (const auto call = NodeCast<CallExpressionNode>(AsExpression(statement)); call && call->bIsLocalDeclaration)
            return bindsResult(call->rets);
        if (const auto call = NodeCast<NameCallExpressionNode>(AsExpression(statement)); call && call->bIsLocalDeclaration)
            return bindsResult(call->rets);
        const auto declaration = NodeCast<VariableDeclarationNode>(statement);
        const auto identifier = declaration ? NodeCast<IdentifierExpressionNode>(declaration->identifier) : nullptr;
        return identifier && identifier->identifier && identifier->identifier->name == name;
    }

    static bool RenameBinding(const std::shared_ptr<Expression> &binding, const std::string &from, const std::string &to) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(binding);
        if (!identifier || !identifier->identifier || identifier->identifier->name != from)
            return false;
        // a tail-duplicated arm shares this Identifier; renaming it in place would rename the other arm's binding too
        auto renamed = Fission::MakeShared<Identifier>(*identifier->identifier);
        renamed->name = to;
        identifier->identifier = std::move(renamed);
        return true;
    }

    static bool RenameRets(const std::vector<std::shared_ptr<Expression>> &rets, bool declares, const std::string &from, const std::string &to) {
        if (!declares)
            return false;
        bool changed = false;
        for (const auto &result : rets)
            changed = RenameBinding(result, from, to) || changed;
        return changed;
    }

    // Renames only the declaration of `from`; the initializer and loop header still resolve to the
    // enclosing binding. Function bodies are rewritten because the function's own name is in scope.
    static bool RenameDeclaration(const std::shared_ptr<Statement> &statement, const std::string &from, const std::string &to) {
        if (!statement)
            return false;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return RenameBinding(declaration->identifier, from, to);
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            if (!function->bIsLocalDeclaration || function->functionName.find_first_of(".:") != std::string::npos || function->functionName != from)
                return false;
            function->functionName = to;
            if (function->lpFunctionBody)
                for (const auto &inner : function->lpFunctionBody->body)
                    ScopeAwareRenamer::RenameInStatement(inner, from, to);
            return true;
        }
        if (const auto loop = NodeCast<ForNumericNode>(statement)) {
            if (!RenameBinding(loop->loopVariable, from, to))
                return false;
            if (loop->lpLoopBody)
                for (const auto &inner : loop->lpLoopBody->body)
                    ScopeAwareRenamer::RenameInStatement(inner, from, to);
            return true;
        }
        if (const auto loop = NodeCast<ForGeneralNode>(statement)) {
            bool changed = false;
            for (const auto &binding : loop->loopVariables)
                changed = RenameBinding(binding, from, to) || changed;
            if (changed && loop->body)
                for (const auto &inner : loop->body->body)
                    ScopeAwareRenamer::RenameInStatement(inner, from, to);
            return changed;
        }
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                return RenameRets(call->rets, true, from, to);
            if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                return RenameRets(call->rets, true, from, to);
        }
        return false;
    }

    // names a scope added to the shared visible set, removed again when the scope closes
    struct Scope {
        std::unordered_set<std::string> &visible;
        std::vector<std::string> added;
        uint64_t *closed = nullptr;
        Scope(std::unordered_set<std::string> &names, uint64_t &closedScopes) : visible(names), closed(&closedScopes) {}
        Scope(const Scope &) = delete;
        Scope &operator=(const Scope &) = delete;
        void Add(const std::string &name) {
            if (visible.insert(name).second)
                added.push_back(name);
        }
        ~Scope() {
            for (const auto &name : added)
                visible.erase(name);
            if (!added.empty())
                ++*closed;
        }
    };

    void VisitFunction(const std::shared_ptr<FunctionDeclarationNode> &function, std::unordered_set<std::string> &visible) {
        if (!function || !function->lpFunctionBody)
            return;
        Scope scope{visible, m_closedScopes};
        for (const auto &[index, argument] : function->argumentsNames) {
            (void)index;
            if (!argument)
                continue;
            auto identifier = NodeCast<IdentifierExpressionNode>(argument->argumentName);
            if (!identifier || !identifier->identifier)
                continue;
            // copies of one closure share parameter identifiers: a later copy's body still reads the name the first copy renamed away
            const auto [seen, first] = m_parameterNames.try_emplace(identifier->identifier.get(), identifier->identifier->name);
            const std::string previous = seen->second;
            const std::string current = identifier->identifier->name;
            const std::string chosen = !first && !visible.contains(current) ? current : FreeName(previous, visible, function->lpFunctionBody->body);
            if (chosen != current) {
                if (!first) {
                    identifier = Fission::MakeShared<IdentifierExpressionNode>(*identifier);
                    identifier->identifier = Fission::MakeShared<Identifier>(*identifier->identifier);
                    argument->argumentName = identifier;
                    m_parameterNames.emplace(identifier->identifier.get(), previous);
                }
                identifier->identifier->name = chosen;
            }
            if (chosen != previous) {
                for (const auto &statement : function->lpFunctionBody->body)
                    if (RenamableOf(statement).contains(previous))
                        ScopeAwareRenamer::RenameInStatement(statement, previous, chosen);
                function->capturedNames.erase(previous);
                function->capturedNames.insert(chosen);
                m_renames.emplace_back(previous, chosen);
            }
            scope.Add(chosen);
        }
        WalkBlock(function->lpFunctionBody->body, visible);
    }

    void VisitExpression(const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &visible) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            VisitFunction(function, visible);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { VisitExpression(child, visible); });
    }

    void VisitStatement(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &visible) {
        if (!statement)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            VisitFunction(function, visible);
            return;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { VisitExpression(expression, visible); });
        Scope scope{visible, m_closedScopes};
        std::unordered_set<std::string> loopBindings;
        CollectLoopBindings(statement, loopBindings);
        for (const auto &name : loopBindings)
            scope.Add(name);
        // A repeat body's `until` test runs inside the body's scope, so it is part of the same block.
        if (const auto repeat = NodeCast<RepeatStatementNode>(statement); repeat && repeat->body) {
            WalkBlock(repeat->body->body, visible, repeat->condition);
            return;
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { WalkBlock(body, visible); });
    }

    void WalkBlock(
        const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<std::string> &visible, const std::shared_ptr<Expression> &trailing = nullptr
    ) {
        Scope scope{visible, m_closedScopes};
        std::optional<BlockNames> names;
        for (size_t index = 0; index < body.size(); ++index) {
            const auto &statement = body[index];
            std::unordered_set<std::string> declared;
            CollectDeclNames(statement, declared);
            for (const auto &name : declared) {
                if (!visible.contains(name)) {
                    scope.Add(name);
                    continue;
                }
                const auto &indexed = Indexed(names, body);
                const std::string chosen = FreeName(name, visible, std::span(body).subspan(index), trailing, &indexed, index);
                RenameDeclaration(statement, name, chosen);
                bool rebound = false;
                const auto &mentioning = indexed.Of(name);
                for (auto at = std::ranges::upper_bound(mentioning, index); at != mentioning.end() && !rebound; ++at) {
                    const size_t later = *at;
                    // only the value of a rebinding `local` still reads this one
                    if ((rebound = Rebinds(body[later], name))) {
                        if (const auto declaration = NodeCast<VariableDeclarationNode>(body[later]))
                            ScopeAwareRenamer::RenameInExpression(declaration->value, name, chosen);
                        if (const auto call = NodeCast<CallExpressionNode>(AsExpression(body[later]))) {
                            ScopeAwareRenamer::RenameInExpression(call->callee, name, chosen);
                            for (const auto &argument : call->arguments)
                                ScopeAwareRenamer::RenameInExpression(argument, name, chosen);
                        }
                        if (const auto call = NodeCast<NameCallExpressionNode>(AsExpression(body[later]))) {
                            ScopeAwareRenamer::RenameInExpression(call->calledOn, name, chosen);
                            for (const auto &argument : call->arguments)
                                ScopeAwareRenamer::RenameInExpression(argument, name, chosen);
                        }
                    } else
                        ScopeAwareRenamer::RenameInStatement(body[later], name, chosen);
                }
                if (trailing && !rebound)
                    ScopeAwareRenamer::RenameInStatement(trailing, name, chosen);
                m_renames.emplace_back(name, chosen);
                scope.Add(chosen);
            }
            // A loop variable is scoped to its body, so a sibling loop may reuse it; only rename it
            // when it hides an enclosing binding.
            std::unordered_set<std::string> loopBindings;
            CollectLoopBindings(statement, loopBindings);
            for (const auto &name : loopBindings) {
                if (!visible.contains(name))
                    continue;
                const std::string chosen = FreeName(name, visible, std::span(&statement, 1));
                RenameDeclaration(statement, name, chosen);
                m_renames.emplace_back(name, chosen);
            }
            VisitStatement(statement, visible);
        }
    }};
