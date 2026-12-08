// Renames bindings that would shadow an enclosing local. The parser marks a local as shadowing when
// a nested scope binds the same name as a visible outer binding; the benchmark multiplies readability
// down for every such local, and the reference sources overwhelmingly avoid them.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <format>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

class ShadowRenamer {
  public:
    static void Run(std::vector<std::shared_ptr<Statement>> &root) {
        std::unordered_set<std::string> visible;
        WalkBlock(root, visible);
    }

  private:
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

    static std::string FreeName(const std::string &name, const std::unordered_set<std::string> &taken) {
        if (!taken.contains(name))
            return name;
        std::string candidate;
        for (int suffix = 2;; ++suffix) {
            candidate = std::format("{}_{}", name, suffix);
            if (!taken.contains(candidate))
                return candidate;
        }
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
        explicit Scope(std::unordered_set<std::string> &names) : visible(names) {}
        Scope(const Scope &) = delete;
        Scope &operator=(const Scope &) = delete;
        void Add(const std::string &name) {
            if (visible.insert(name).second)
                added.push_back(name);
        }
        ~Scope() {
            for (const auto &name : added)
                visible.erase(name);
        }
    };

    static void VisitFunction(const std::shared_ptr<FunctionDeclarationNode> &function, std::unordered_set<std::string> &visible) {
        if (!function || !function->lpFunctionBody)
            return;
        Scope scope{visible};
        for (const auto &[index, argument] : function->argumentsNames) {
            (void)index;
            if (!argument)
                continue;
            const auto identifier = NodeCast<IdentifierExpressionNode>(argument->argumentName);
            if (!identifier || !identifier->identifier)
                continue;
            const std::string previous = identifier->identifier->name;
            const std::string chosen = FreeName(previous, visible);
            if (chosen != previous) {
                identifier->identifier->name = chosen;
                for (const auto &statement : function->lpFunctionBody->body)
                    ScopeAwareRenamer::RenameInStatement(statement, previous, chosen);
                function->capturedNames.erase(previous);
                function->capturedNames.insert(chosen);
            }
            scope.Add(chosen);
        }
        WalkBlock(function->lpFunctionBody->body, visible);
    }

    static void VisitExpression(const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &visible) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            VisitFunction(function, visible);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { VisitExpression(child, visible); });
    }

    static void VisitStatement(const std::shared_ptr<Statement> &statement, std::unordered_set<std::string> &visible) {
        if (!statement)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            VisitFunction(function, visible);
            return;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { VisitExpression(expression, visible); });
        Scope scope{visible};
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

    static void WalkBlock(
        const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<std::string> &visible, const std::shared_ptr<Expression> &trailing = nullptr
    ) {
        Scope scope{visible};
        for (size_t index = 0; index < body.size(); ++index) {
            const auto &statement = body[index];
            std::unordered_set<std::string> declared;
            CollectDeclNames(statement, declared);
            for (const auto &name : declared) {
                if (!visible.contains(name)) {
                    scope.Add(name);
                    continue;
                }
                const std::string chosen = FreeName(name, visible);
                RenameDeclaration(statement, name, chosen);
                for (size_t later = index + 1; later < body.size(); ++later)
                    ScopeAwareRenamer::RenameInStatement(body[later], name, chosen);
                if (trailing)
                    ScopeAwareRenamer::RenameInStatement(trailing, name, chosen);
                scope.Add(chosen);
            }
            // A loop variable is scoped to its body, so a sibling loop may reuse it; only rename it
            // when it hides an enclosing binding.
            std::unordered_set<std::string> loopBindings;
            CollectLoopBindings(statement, loopBindings);
            for (const auto &name : loopBindings) {
                if (!visible.contains(name))
                    continue;
                RenameDeclaration(statement, name, FreeName(name, visible));
            }
            VisitStatement(statement, visible);
        }
    }};
