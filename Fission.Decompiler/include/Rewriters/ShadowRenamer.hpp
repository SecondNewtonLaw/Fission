// Renames closure parameters that would shadow an enclosing local. The parser marks a local as
// shadowing when a nested function binds the same name as a visible outer binding; the benchmark
// multiplies readability down for every such local, and the reference sources overwhelmingly avoid
// them.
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
        if (const auto declaration = std::dynamic_pointer_cast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(declaration->identifier); identifier && identifier->identifier)
                out.insert(identifier->identifier->name);
            return;
        }
        if (const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(statement);
            function && function->bIsLocalDeclaration && function->functionName.find_first_of(".:") == std::string::npos)
            out.insert(function->functionName);
        if (const auto expression = std::dynamic_pointer_cast<ExpressionStatementNode>(statement)) {
            const auto collectRets = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool declares) {
                if (!declares)
                    return;
                for (const auto &result : rets)
                    if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(result); identifier && identifier->identifier)
                        out.insert(identifier->identifier->name);
            };
            if (const auto call = std::dynamic_pointer_cast<CallExpressionNode>(expression->expression))
                collectRets(call->rets, call->bIsLocalDeclaration);
            else if (const auto call = std::dynamic_pointer_cast<NameCallExpressionNode>(expression->expression))
                collectRets(call->rets, call->bIsLocalDeclaration);
        }
        if (const auto loop = std::dynamic_pointer_cast<ForNumericNode>(statement)) {
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(loop->loopVariable); identifier && identifier->identifier)
                out.insert(identifier->identifier->name);
        }
        if (const auto loop = std::dynamic_pointer_cast<ForGeneralNode>(statement))
            for (const auto &binding : loop->loopVariables)
                if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(binding); identifier && identifier->identifier)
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

    static void VisitFunction(const std::shared_ptr<FunctionDeclarationNode> &function, const std::unordered_set<std::string> &visible) {
        if (!function || !function->lpFunctionBody)
            return;
        std::unordered_set<std::string> scoped = visible;
        for (const auto &[index, argument] : function->argumentsNames) {
            (void)index;
            if (!argument)
                continue;
            const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(argument->argumentName);
            if (!identifier || !identifier->identifier)
                continue;
            const std::string previous = identifier->identifier->name;
            const std::string chosen = FreeName(previous, scoped);
            if (chosen != previous) {
                identifier->identifier->name = chosen;
                for (const auto &statement : function->lpFunctionBody->body)
                    ScopeAwareRenamer::RenameInStatement(statement, previous, chosen);
                function->capturedNames.erase(previous);
                function->capturedNames.insert(chosen);
            }
            scoped.insert(chosen);
        }
        WalkBlock(function->lpFunctionBody->body, scoped);
    }

    static void VisitExpression(const std::shared_ptr<Expression> &expression, const std::unordered_set<std::string> &visible) {
        if (!expression)
            return;
        if (const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(expression)) {
            VisitFunction(function, visible);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { VisitExpression(child, visible); });
    }

    static void VisitStatement(const std::shared_ptr<Statement> &statement, const std::unordered_set<std::string> &visible) {
        if (!statement)
            return;
        if (const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(statement)) {
            VisitFunction(function, visible);
            return;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { VisitExpression(expression, visible); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { WalkBlock(body, visible); });
    }

    static void WalkBlock(const std::vector<std::shared_ptr<Statement>> &body, std::unordered_set<std::string> visible) {
        std::unordered_set<std::string> declared;
        for (const auto &statement : body)
            CollectDeclNames(statement, declared);
        visible.insert(declared.begin(), declared.end());
        for (const auto &statement : body)
            VisitStatement(statement, visible);
    }
};
