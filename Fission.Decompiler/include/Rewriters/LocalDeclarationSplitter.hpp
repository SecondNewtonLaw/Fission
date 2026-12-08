// Splits a bare `local x` prologue declaration into per-branch `local x = <first write>` declarations
// when every use of x is dominated by a write inside a disjoint branch. Validation runs over the
// whole tree first; nothing is mutated unless the entire split is legal, so an aborted split cannot
// leave half-rewritten branches behind.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <memory>
#include <string>
#include <vector>

class LocalDeclarationSplitter : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { SplitBlock(stmts, m_tailScopeExpr); }

  private:
    struct Replacement {
        std::vector<std::shared_ptr<Statement>> *body;
        size_t index;
        std::shared_ptr<Statement> value;
    };
    using Plan = std::vector<Replacement>;

    static std::string IdentifierName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier ? identifier->identifier->name : std::string{};
    }

    static std::shared_ptr<Statement> MakeDeclaration(const std::string &name, const std::shared_ptr<Expression> &value) {
        return Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)), value);
    }

    // A closure that captures the name pins it to one binding; splitting would give each branch its
    // own upvalue. Conservative: any nested function mentioning the name rejects the split.
    static bool ClosureMentions(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(expression)) {
            // `capturedNames` is a broad metadata set; only a real textual read pins the binding.
            if (function->lpFunctionBody)
                for (const auto &statement : function->lpFunctionBody->body)
                    if (DeclarationHoister::Mentions(statement, name))
                        return true;
            return false;
        }
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            if (!found)
                found = ClosureMentions(child, name);
        });
        return found;
    }

    static bool StatementHasClosure(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        if (const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(statement))
            return ClosureMentions(function, name);
        bool found = false;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            if (!found)
                found = ClosureMentions(expression, name);
        });
        if (found)
            return true;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                if (!found)
                    found = StatementHasClosure(inner, name);
        });
        return found;
    }

    // Validates a statement list (from `start`) and records replacements. Returns false when any path
    // can read the name before a write, or a use is reachable outside the branch that declares it.
    static bool PlanBlock(
        std::vector<std::shared_ptr<Statement>> &body, const size_t start, const std::string &name, Plan &plan,
        const std::shared_ptr<Expression> &tailExpr = nullptr
    ) {
        std::vector<size_t> mentions;
        for (size_t index = start; index < body.size(); ++index)
            if (DeclarationHoister::Mentions(body[index], name))
                mentions.push_back(index);
        // No use at this level: recursion reached a block that does not need the binding.
        if (mentions.empty())
            return false;
        for (const size_t index : mentions)
            if (StatementHasClosure(body[index], name)) {
                return false;
            }

        // A write that is the first thing at this level declares the binding here; every later use in
        // this block resolves to it.
        if (const auto assignment = std::dynamic_pointer_cast<AssignmentStatementNode>(body[mentions.front()]);
            assignment && IdentifierName(assignment->left) == name) {
            if (DeclarationHoister::Mentions(assignment->right, name)) {
                return false;
            }
            plan.push_back({&body, mentions.front(), MakeDeclaration(name, assignment->right)});
            return true;
        }

        // The until condition shares this body's scope; a declaration inside a branch cannot cover it.
        if (tailExpr && DeclarationHoister::Mentions(tailExpr, name))
            return false;

        // Otherwise every use at this level must sit inside a scope whose header does not read the
        // name, and each using body must itself be dominated by a write. Loops are safe when the
        // value does not carry out of the body: the prologue binding then becomes a per-iteration one.
        for (const size_t index : mentions) {
            if (const auto branch = std::dynamic_pointer_cast<IfStatementNode>(body[index]); branch && branch->thenBranch) {
                if (DeclarationHoister::Mentions(branch->condition, name))
                    return false;
                bool anyArm = false;
                for (auto *arm : {&branch->thenBranch, &branch->elseBranch}) {
                    if (!*arm)
                        continue;
                    const bool uses = std::ranges::any_of((*arm)->body, [&](const auto &statement) { return DeclarationHoister::Mentions(statement, name); });
                    if (!uses)
                        continue;
                    if (!PlanBlock((*arm)->body, 0, name, plan))
                        return false;
                    anyArm = true;
                }
                if (!anyArm)
                    return false;
                continue;
            }
            if (const auto loop = std::dynamic_pointer_cast<WhileStatementNode>(body[index]); loop && loop->body) {
                if (DeclarationHoister::Mentions(loop->condition, name) || !PlanBlock(loop->body->body, 0, name, plan))
                    return false;
                continue;
            }
            if (const auto loop = std::dynamic_pointer_cast<ForNumericNode>(body[index]); loop && loop->lpLoopBody) {
                if (DeclarationHoister::Mentions(loop->startVariable, name) || DeclarationHoister::Mentions(loop->increaseBy, name) ||
                    DeclarationHoister::Mentions(loop->maxIncreased, name) || !PlanBlock(loop->lpLoopBody->body, 0, name, plan))
                    return false;
                continue;
            }
            if (const auto loop = std::dynamic_pointer_cast<ForGeneralNode>(body[index]); loop && loop->body) {
                if (DeclarationHoister::Mentions(loop->generator, name) || DeclarationHoister::Mentions(loop->state, name) ||
                    DeclarationHoister::Mentions(loop->index, name) || !PlanBlock(loop->body->body, 0, name, plan))
                    return false;
                continue;
            }
            if (const auto block = std::dynamic_pointer_cast<BlockStatementNode>(body[index]))
                if (PlanBlock(block->body, 0, name, plan))
                    continue;
            return false;
        }
        return true;
    }

    static void SplitBlock(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &tailExpr) {
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto declaration = std::dynamic_pointer_cast<VariableDeclarationNode>(stmts[index]);
            if (!declaration || declaration->value || declaration->bExported)
                continue;
            const std::string name = IdentifierName(declaration->identifier);
            // the bytecode loads nil into a held declaration: folding it into its first write drops that load
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(declaration->identifier);
                name.empty() || (identifier->identifier && identifier->identifier->bHeldRegister))
                continue;

            Plan plan;
            if (!PlanBlock(stmts, index + 1, name, plan, tailExpr) || plan.empty())
                continue;
            for (const auto &replacement : plan)
                (*replacement.body)[replacement.index] = replacement.value;
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
            --index;
        }
    }
};
