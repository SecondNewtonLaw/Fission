//
// Created by Dottik on 2/6/2026.
//

// Collapses short-circuit diamonds only when all duplicated tails render identically.

#pragma once
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SourceGenerator/Generator.hpp"

#include <memory>
#include <optional>
#include <string>
#include <unordered_set>
#include <vector>

class ShortCircuitFolder : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 0; i < stmts.size();) {
            if (TryFoldSharedTailIf(stmts, i))
                continue; // folded in place; re-check the same index
            if (i + 1 < stmts.size() && TryFoldAt(stmts, i))
                continue; // folded in place; re-check the same index
            if (i + 1 < stmts.size() && TryFoldGuardedValue(stmts, i))
                continue;
            if (i + 1 < stmts.size() && TryFoldPresetBoolean(stmts, i))
                continue;
            ++i;
        }
    }

  private:
    // whether every path through `body` writes `name` before reading it. Folding a guard turns the
    // store before it into a conditional store, so the store must be unobservable on the path that
    // skips it; requiring it first on every path (and into a constant) proves that.
    static bool EveryPathAssignsFirst(const std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
        for (const auto &stmt : body) {
            if (auto asn = std::dynamic_pointer_cast<AssignmentStatementNode>(stmt))
                return SimpleIdentName(asn->left).value_or("") == name && AsConstant(asn->right);
            if (auto decl = std::dynamic_pointer_cast<VariableDeclarationNode>(stmt))
                return decl->value && SimpleIdentName(decl->identifier).value_or("") == name && AsConstant(decl->value);
            if (auto nested = std::dynamic_pointer_cast<IfStatementNode>(stmt))
                return nested->thenBranch && nested->elseBranch && EveryPathAssignsFirst(nested->thenBranch->body, name) &&
                       EveryPathAssignsFirst(nested->elseBranch->body, name);
            return false;
        }
        return false;
    }

    // `if C1 then A; if not C2 then T end else T end` (or the complement with `not C1` and the
    // arms swapped) puts the same tail T on both the guard's false path and the outer else path,
    // once per nesting level, so an and/or chain duplicates its tail exponentially. When A only
    // stores a constant that T always overwrites first, collapsing the two tests preserves the
    // store on every path that can observe it: `if C1 and C2 then A else T end`.
    static bool TryFoldSharedTailIf(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        auto outer = std::dynamic_pointer_cast<IfStatementNode>(stmts[i]);
        if (!outer || !outer->thenBranch || !outer->elseBranch)
            return false;
        if (TryFoldArm(*outer, false))
            return true;
        return TryFoldArm(*outer, true);
    }

    static bool TryFoldArm(IfStatementNode &outer, bool negated) {
        auto actionArm = negated ? outer.elseBranch : outer.thenBranch;
        auto tailArm = negated ? outer.thenBranch : outer.elseBranch;
        if (!actionArm || !tailArm)
            return false;
        auto &body = actionArm->body;
        if (body.size() != 2)
            return false;
        auto stored = std::dynamic_pointer_cast<AssignmentStatementNode>(body[0]);
        auto guard = std::dynamic_pointer_cast<IfStatementNode>(body[1]);
        if (!stored || !guard || guard->elseBranch || !guard->thenBranch)
            return false;
        const auto storedName = SimpleIdentName(stored->left);
        if (!storedName || !AsConstant(stored->right))
            return false;
        auto innerNot = std::dynamic_pointer_cast<UnaryExpressionNode>(guard->condition);
        if (!innerNot || innerNot->op != "not ")
            return false;
        // folding evaluates the guard before the store, so the guard cannot read what the store writes
        std::unordered_set<std::string> guardNames;
        ScopeAwareRenamer::CollectIdentifierNames(Fission::MakeShared<ExpressionStatementNode>(innerNot->operand), guardNames);
        if (guardNames.contains(*storedName))
            return false;
        if (!StatementsEqual(tailArm->body, guard->thenBranch->body))
            return false;
        if (!EveryPathAssignsFirst(tailArm->body, *storedName))
            return false;

        std::shared_ptr<Expression> outerCondition = outer.condition;
        if (negated) {
            auto outerNot = std::dynamic_pointer_cast<UnaryExpressionNode>(outerCondition);
            if (!outerNot || outerNot->op != "not ")
                return false;
            outerCondition = outerNot->operand;
        }

        outer.condition = Fission::MakeShared<BinaryExpressionNode>("and", outerCondition, innerNot->operand);
        auto foldedArm = Fission::MakeShared<BlockStatementNode>();
        foldedArm->body = {body[0]};
        outer.thenBranch = foldedArm;
        outer.elseBranch = guard->thenBranch;
        return true;
    }

    static bool AsConstant(const std::shared_ptr<Expression> &expr) {
        return AsLiteral<BooleanLiteralNode>(expr) || AsLiteral<NilLiteralNode>(expr) || AsLiteral<NumberLiteralNode>(expr) ||
               AsLiteral<IntegerLiteralNode>(expr) || AsLiteral<StringLiteralNode>(expr);
    }

    static std::optional<std::string> SimpleIdentName(const std::shared_ptr<Expression> &expr) {
        if (auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(expr); id && id->identifier)
            return id->identifier->name;
        return std::nullopt;
    }

    // value written to `v` by `stmt` (`v = rhs`, or a Call/NameCall whose single ret is v), else null.
    static std::shared_ptr<Expression> AsAssignToVar(const std::shared_ptr<Statement> &stmt, const std::string &v) {
        if (auto asn = std::dynamic_pointer_cast<AssignmentStatementNode>(stmt))
            if (auto name = SimpleIdentName(asn->left); name && *name == v)
                return asn->right;
        if (auto es = std::dynamic_pointer_cast<ExpressionStatementNode>(stmt)) {
            if (auto nc = std::dynamic_pointer_cast<NameCallExpressionNode>(es->expression))
                if (nc->rets.size() == 1 && SimpleIdentName(nc->rets[0]).value_or("") == v)
                    return nc;
            if (auto c = std::dynamic_pointer_cast<CallExpressionNode>(es->expression))
                if (c->rets.size() == 1 && SimpleIdentName(c->rets[0]).value_or("") == v)
                    return c;
        }
        return nullptr;
    }

    // a Call/NameCall pulled into a sub-expression must render inline (no `local x =` prefix).
    static void InlineifyValue(const std::shared_ptr<Expression> &e) {
        if (auto nc = std::dynamic_pointer_cast<NameCallExpressionNode>(e)) {
            nc->rets.clear();
            nc->inlineCall = true;
        } else if (auto c = std::dynamic_pointer_cast<CallExpressionNode>(e)) {
            c->rets.clear();
            c->inlineCall = true;
        }
    }

    static std::string RenderStatements(const std::vector<std::shared_ptr<Statement>> &body) {
        SourceGenerator g;
        for (const auto &s : body)
            if (s)
                s->Accept(&g);
        return g.buffer.str();
    }
    static bool StatementsEqual(const std::vector<std::shared_ptr<Statement>> &a, const std::vector<std::shared_ptr<Statement>> &b) {
        return RenderStatements(a) == RenderStatements(b);
    }

  protected:
    // `v = X; if v then v = Y end` is `v = X and Y`; with `if not v` it is `v = X or Y`
    static bool TryFoldGuardedValue(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        auto guard = std::dynamic_pointer_cast<IfStatementNode>(stmts[i + 1]);
        if (!guard || !guard->thenBranch || guard->thenBranch->body.size() != 1 || (guard->elseBranch && !guard->elseBranch->body.empty()))
            return false;
        std::string op = "and";
        auto tested = guard->condition;
        if (auto negated = std::dynamic_pointer_cast<UnaryExpressionNode>(tested); negated && negated->op == "not ") {
            op = "or";
            tested = negated->operand;
        }
        const auto name = SimpleIdentName(tested);
        if (!name)
            return false;
        auto decl = std::dynamic_pointer_cast<VariableDeclarationNode>(stmts[i]);
        std::shared_ptr<Expression> first;
        if (decl && decl->value && SimpleIdentName(decl->identifier).value_or("") == *name)
            first = decl->value;
        else
            first = AsAssignToVar(stmts[i], *name);
        const auto second = AsAssignToVar(guard->thenBranch->body.front(), *name);
        // a call's own result target is the assignment, not a read
        const auto reads = [&](const std::shared_ptr<Expression> &value) {
            const auto any = [&](const std::shared_ptr<Expression> &callee, const std::vector<std::shared_ptr<Expression>> &arguments) {
                return DeclarationHoister::ExpressionMentions(callee, *name) ||
                       std::ranges::any_of(arguments, [&](const auto &argument) { return DeclarationHoister::ExpressionMentions(argument, *name); });
            };
            if (const auto call = std::dynamic_pointer_cast<CallExpressionNode>(value))
                return any(call->callee, call->arguments);
            if (const auto method = std::dynamic_pointer_cast<NameCallExpressionNode>(value))
                return any(method->calledOn, method->arguments);
            return DeclarationHoister::ExpressionMentions(value, *name);
        };
        if (!first || !second || reads(second))
            return false;
        const bool declares = decl || [&] {
            const auto statement = std::dynamic_pointer_cast<ExpressionStatementNode>(stmts[i]);
            const auto call = statement ? std::dynamic_pointer_cast<CallExpressionNode>(statement->expression) : nullptr;
            const auto method = statement ? std::dynamic_pointer_cast<NameCallExpressionNode>(statement->expression) : nullptr;
            return (call && call->bIsLocalDeclaration) || (method && method->bIsLocalDeclaration);
        }();
        if (const auto assigned = std::dynamic_pointer_cast<AssignmentStatementNode>(guard->thenBranch->body.front()); declares && assigned && assigned->bFromCallTemp)
            return false;
        InlineifyValue(first);
        InlineifyValue(second);
        auto folded = Fission::MakeShared<BinaryExpressionNode>(op, first, second);
        auto target = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(*name));
        if (decl)
            decl->value = folded;
        else if (declares)
            stmts[i] = Fission::MakeShared<VariableDeclarationNode>(target, folded);
        else
            stmts[i] = Fission::MakeShared<AssignmentStatementNode>(target, folded);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1);
        return true;
    }

    // a comparison, `not`, or a boolean literal, or `and`/`or` over those: always exactly true or false
    static bool IsBoolean(const std::shared_ptr<Expression> &expr) {
        if (AsLiteral<BooleanLiteralNode>(expr))
            return true;
        if (const auto unary = std::dynamic_pointer_cast<UnaryExpressionNode>(expr))
            return unary->op == "not ";
        const auto binary = std::dynamic_pointer_cast<BinaryExpressionNode>(expr);
        if (!binary)
            return false;
        if (binary->op == "and" || binary->op == "or")
            return IsBoolean(binary->left) && IsBoolean(binary->right);
        return binary->op == "==" || binary->op == "~=" || binary->op == "<" || binary->op == "<=" || binary->op == ">" || binary->op == ">=";
    }

    static std::shared_ptr<Expression> NegateBoolean(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = std::dynamic_pointer_cast<UnaryExpressionNode>(condition); unary && unary->op == "not ")
            return unary->operand;
        if (const auto compare = std::dynamic_pointer_cast<BinaryExpressionNode>(condition); compare && (compare->op == "==" || compare->op == "~="))
            return Fission::MakeShared<BinaryExpressionNode>(compare->op == "==" ? "~=" : "==", compare->left, compare->right);
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    // `v = false; if K then v = E end` is `v = K and E`, and `v = true; if K then v = E end` is `v = not K or E`, when K
    // can only be true or false: the preset is exactly what the skipped test leaves behind
    static bool TryFoldPresetBoolean(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        auto guard = std::dynamic_pointer_cast<IfStatementNode>(stmts[i + 1]);
        if (!guard || !guard->thenBranch || guard->thenBranch->body.size() != 1 || (guard->elseBranch && !guard->elseBranch->body.empty()) ||
            !IsBoolean(guard->condition))
            return false;
        auto decl = std::dynamic_pointer_cast<VariableDeclarationNode>(stmts[i]);
        auto assign = std::dynamic_pointer_cast<AssignmentStatementNode>(stmts[i]);
        const auto name = decl ? SimpleIdentName(decl->identifier) : assign ? SimpleIdentName(assign->left) : std::nullopt;
        const auto preset = AsLiteral<BooleanLiteralNode>(decl ? decl->value : assign ? assign->right : nullptr);
        if (!name || !preset)
            return false;
        const auto stored = std::dynamic_pointer_cast<AssignmentStatementNode>(guard->thenBranch->body.front());
        if (!stored || SimpleIdentName(stored->left).value_or("") != *name || stored->bFromCallTemp)
            return false;
        auto value = stored->right;
        if (DeclarationHoister::ExpressionMentions(value, *name) || DeclarationHoister::ExpressionMentions(guard->condition, *name))
            return false;
        // `X and true or false` over a boolean X is X itself
        if (const auto either = std::dynamic_pointer_cast<BinaryExpressionNode>(value); either && either->op == "or" && AsLiteral<BooleanLiteralNode>(either->right) &&
                                                                                          !AsLiteral<BooleanLiteralNode>(either->right)->value)
            if (const auto both = std::dynamic_pointer_cast<BinaryExpressionNode>(either->left);
                both && both->op == "and" && AsLiteral<BooleanLiteralNode>(both->right) && AsLiteral<BooleanLiteralNode>(both->right)->value && IsBoolean(both->left))
                value = both->left;
        InlineifyValue(value);
        auto folded = preset->value ? Fission::MakeShared<BinaryExpressionNode>("or", NegateBoolean(guard->condition), value)
                                    : Fission::MakeShared<BinaryExpressionNode>("and", guard->condition, value);
        if (decl)
            decl->value = folded;
        else
            assign->right = folded;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1);
        return true;
    }
  private:
    static bool TryFoldAt(std::vector<std::shared_ptr<Statement>> &stmts, size_t i) {
        auto decl = std::dynamic_pointer_cast<VariableDeclarationNode>(stmts[i]);
        std::string vname;
        if (decl && decl->value == nullptr)
            if (auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(decl->identifier); id && id->identifier)
                vname = id->identifier->name;
        if (vname.empty())
            return false;

        auto ifS = std::dynamic_pointer_cast<IfStatementNode>(stmts[i + 1]);
        if (!ifS || !ifS->thenBranch || !ifS->elseBranch)
            return false;

        auto un = std::dynamic_pointer_cast<UnaryExpressionNode>(ifS->condition);
        auto &thenB = ifS->thenBranch->body;
        auto &elseB = ifS->elseBranch->body;
        if (!un || un->op != "not " || thenB.empty() || elseB.empty())
            return false;

        auto fallback = AsAssignToVar(thenB[0], vname);
        auto primary = AsAssignToVar(elseB[0], vname);
        if (fallback && primary && thenB.size() == 1 && elseB.size() <= 2) {
            auto selected = std::dynamic_pointer_cast<BinaryExpressionNode>(AsAssignToVar(elseB.back(), vname));
            const auto fallbackName = SimpleIdentName(fallback);
            const bool plainFallback = (fallbackName && *fallbackName != vname) || AsLiteral<NilLiteralNode>(fallback) ||
                                       AsLiteral<BooleanLiteralNode>(fallback) || AsLiteral<NumberLiteralNode>(fallback) ||
                                       AsLiteral<IntegerLiteralNode>(fallback) || AsLiteral<StringLiteralNode>(fallback);
            if (selected && selected->op == "or" && StatementsEqual({selected->right}, {fallback}) &&
                (elseB.size() == 1 || (plainFallback && SimpleIdentName(selected->left).value_or("") == vname))) {
                if (elseB.size() == 1)
                    primary = selected->left;
                InlineifyValue(primary);
                InlineifyValue(fallback);
                auto andExpr = Fission::MakeShared<BinaryExpressionNode>("and", un->operand, primary);
                auto orExpr = Fission::MakeShared<BinaryExpressionNode>("or", andExpr, fallback);
                stmts[i + 1] = Fission::MakeShared<AssignmentStatementNode>(decl->identifier, orExpr);
                return true;
            }
        }
        if (elseB.size() != 2)
            return false;
        auto innerIf = std::dynamic_pointer_cast<IfStatementNode>(elseB[1]);
        const bool innerOk = innerIf && innerIf->thenBranch && !innerIf->elseBranch && SimpleIdentName(innerIf->condition).value_or("") == vname;
        if (!fallback || !primary || !innerOk)
            return false;

        std::vector<std::shared_ptr<Statement>> tailThen(thenB.begin() + 1, thenB.end());
        std::vector<std::shared_ptr<Statement>> tailInner = innerIf->thenBranch->body;
        std::vector<std::shared_ptr<Statement>> tailAfter(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 2, stmts.end());
        if (!StatementsEqual(tailThen, tailAfter) || !StatementsEqual(tailInner, tailAfter))
            return false;

        InlineifyValue(primary);
        InlineifyValue(fallback);
        auto andExpr = Fission::MakeShared<BinaryExpressionNode>("and", un->operand, primary);
        auto orExpr = Fission::MakeShared<BinaryExpressionNode>("or", andExpr, fallback);
        decl->value = orExpr;                                            // local V = C and P or F
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1); // drop the diamond
        return true;
    }
};

// Runs the guarded-value fold again once fusion has merged the split `local v` / `v = X` it needs.
class GuardedValueFolder : public ShortCircuitFolder {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 0; i + 1 < stmts.size();)
            if (!TryFoldGuardedValue(stmts, i) && !TryFoldPresetBoolean(stmts, i))
                ++i;
    }
};
