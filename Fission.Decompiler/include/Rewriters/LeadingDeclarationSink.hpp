// Sinks a bare `local name` declaration to the first same-block write that consumes it:
// `local v; ...; v = expr` -> `...; local v = expr`. Nothing reads the nil initializer, so the
// binding, scope and evaluation order are unchanged and the declaration stops shifting register
// allocation at the top of the block.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <memory>
#include <ranges>
#include <string>
#include <vector>

class LeadingDeclarationSink : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // a sink only erases its own declaration and rewrites one later write, so earlier declarations keep their outcome
        for (size_t index = 0; index < stmts.size();) {
            Fission::CheckDecompileDeadline();
            if (!TrySink(stmts, index))
                ++index;
        }
    }

  private:
    DeclarationHoister::MentionCache m_mentions;

    DeclarationHoister::EffectCache m_effects;
    const DeclarationHoister::EffectCache::Effects &EffectsOf(const std::shared_ptr<Statement> &statement) { return m_effects.Of(statement); }

    bool KeepsReferenceCapture(const std::vector<std::shared_ptr<Statement>> &body, const size_t from, const std::string &name) {
        bool captured = false;
        for (size_t i = from; i < body.size(); ++i) {
            const auto &effects = EffectsOf(body[i]);
            if (effects.written.contains(name))
                return false;
            captured = captured || effects.referenced.contains(name);
        }
        return captured;
    }

    static bool IsBareName(const std::shared_ptr<Expression> &expression, const std::string &name) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->name == name;
    }

    static bool IsCallWrite(const std::shared_ptr<Statement> &statement, const std::string &name, std::shared_ptr<Expression> &value) {
        const auto expression = NodeCast<ExpressionStatementNode>(statement);
        if (!expression)
            return false;
        const auto matches = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool isDeclaration, const std::shared_ptr<Expression> &receiver,
                                 const std::vector<std::shared_ptr<Expression>> &arguments) {
            if (isDeclaration || rets.size() != 1 || !IsBareName(rets.front(), name))
                return false;
            if (receiver && DeclarationHoister::ExpressionMentions(receiver, name))
                return false;
            return std::ranges::none_of(arguments, [&](const auto &argument) { return DeclarationHoister::ExpressionMentions(argument, name); });
        };
        if (const auto call = NodeCast<CallExpressionNode>(expression->expression)) {
            if (!matches(call->rets, call->bIsLocalDeclaration, call->callee, call->arguments))
                return false;
            call->bIsLocalDeclaration = true;
            value = call;
            return true;
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression)) {
            if (!matches(call->rets, call->bIsLocalDeclaration, call->calledOn, call->arguments))
                return false;
            call->bIsLocalDeclaration = true;
            value = call;
            return true;
        }
        return false;
    }

    bool TrySink(std::vector<std::shared_ptr<Statement>> &stmts, size_t index) {
        const auto declaration = NodeCast<VariableDeclarationNode>(stmts[index]);
        if (!declaration || declaration->value || declaration->type.has_value() || declaration->bExported || !declaration->extraIdentifiers.empty())
            return false;
        const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier);
        // a bare `local` the bytecode loads nil into is its own statement
        if (!identifier || !identifier->identifier || identifier->identifier->bHeldRegister)
            return false;
        const std::string name = identifier->identifier->name;
        for (size_t next = index + 1; next < stmts.size(); ++next) {
            if (!m_mentions.Mentions(stmts[next], name))
                continue;
            if (!DeclarationHoister::CanDeclareAt(stmts, next, name, m_tailScopeExpr))
                return false;
            if (EffectsOf(stmts[next]).written.contains(name) && KeepsReferenceCapture(stmts, next + 1, name))
                return false;
            if (const auto assignment = NodeCast<AssignmentStatementNode>(stmts[next]);
                assignment && assignment->extraLeft.empty() && IsBareName(assignment->left, name) && assignment->right &&
                !DeclarationHoister::ExpressionMentions(assignment->right, name)) {
                m_mentions.Forget(stmts[next].get());
                m_mentions.Forget(stmts[index].get());
                m_effects.Forget(stmts[next].get());
                m_effects.Forget(stmts[index].get());
                stmts[next] = Fission::MakeShared<VariableDeclarationNode>(assignment->left, assignment->right);
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
                return true;
            }
            std::shared_ptr<Expression> call;
            if (IsCallWrite(stmts[next], name, call)) {
                m_mentions.Forget(stmts[index].get());
                m_effects.Forget(stmts[next].get());
                m_effects.Forget(stmts[index].get());
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
                return true;
            }
            return false;
        }
        return false;
    }
};
