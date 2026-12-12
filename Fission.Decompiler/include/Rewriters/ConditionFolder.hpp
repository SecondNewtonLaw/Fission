//
// Normalizes negated conditions and folds loop guards back into the loop condition.
//

// Luau lowers `while a and b do` to `while a do if not b then break end ... end` and folds
// `not (not a or not b)` into a temporary plus `not` at the use site. Both shapes are faithful
// but obscure the source. This pass rewrites the shapes back without changing evaluation order.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/Generator.hpp"

#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

class ConditionFolder : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &stmt : stmts) {
            Fission::CheckDecompileDeadline();
            if (!stmt)
                continue;
            NormalizeStatement(stmt);
            FoldOneShotRepeat(stmt);
            FoldLoopGuard(stmt);
        }
        // the fold may expose a `not` that the loop above already passed.
        FoldNegatedTemps(stmts);
        for (auto &stmt : stmts)
            NormalizeStatement(stmt);
    }

  private:
    static std::optional<std::string> IdentifierName(const std::shared_ptr<Expression> &expr) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expr);
        if (!identifier || !identifier->identifier)
            return std::nullopt;
        return identifier->identifier->name;
    }

    // `local X = E; return not X` -> `return not E`. The temp only exists because the lifter needs the
    // negated operand in a register; adjacency keeps evaluation order.
    static void FoldNegatedTemps(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto declaration = NodeCast<VariableDeclarationNode>(stmts[i]);
            if (!declaration || !declaration->value || declaration->bExported)
                continue;
            const auto name = IdentifierName(declaration->identifier);
            if (!name)
                continue;
            const auto ret = NodeCast<ReturnStatementNode>(stmts[i + 1]);
            if (!ret || ret->returnValues.size() != 1)
                continue;
            const auto unary = NodeCast<UnaryExpressionNode>(ret->returnValues.front());
            if (!unary || unary->op != "not ")
                continue;
            const auto operand = IdentifierName(unary->operand);
            if (!operand || *operand != *name)
                continue;
            std::unordered_set<std::string> names;
            ScopeAwareRenamer::CollectIdentifierNames(Fission::MakeShared<ExpressionStatementNode>(declaration->value), names);
            if (names.contains(*name))
                continue;
            stmts[i] = Fission::MakeShared<ReturnStatementNode>(
                std::vector<std::shared_ptr<Expression>>{Fission::MakeShared<UnaryExpressionNode>("not ", declaration->value)}
            );
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i) + 1);
        }
    }

    static std::shared_ptr<UnaryExpressionNode> AsNot(const std::shared_ptr<Expression> &expr) {
        auto unary = NodeCast<UnaryExpressionNode>(expr);
        return unary && unary->op == "not " ? unary : nullptr;
    }

    static int CountNegations(const std::shared_ptr<Expression> &expr) {
        if (!expr)
            return 0;
        if (AsNot(expr))
            return 1 + CountNegations(AsNot(expr)->operand);
        if (expr->nodeKind == ASTNodeKind::BinaryExpression || expr->nodeKind == ASTNodeKind::TableBinaryExpression) {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expr);
            return CountNegations(binary->left) + CountNegations(binary->right);
        }
        if (expr->nodeKind == ASTNodeKind::IfExpression) {
            const auto conditional = std::static_pointer_cast<IfExpressionNode>(expr);
            return CountNegations(conditional->condition) + CountNegations(conditional->thenExpr) + CountNegations(conditional->elseExpr);
        }
        return 0;
    }

    // Builds an expression equivalent to `not expr`, pushing the negation into `and`/`or` and flipping
    // `==`/`~=`. Operands stay in evaluation order, so short-circuiting is preserved.
    // `truthiness` says the result is only tested for truthiness, which makes double-negation removal safe.
    // In a value position `not (not a or not b)` must keep yielding a boolean, so it is left alone.
    static std::shared_ptr<Expression> PushNegation(const std::shared_ptr<Expression> &expr, bool truthiness) {
        if (!expr)
            return nullptr;
        if (const auto unary = AsNot(expr))
            return truthiness ? unary->operand : Fission::MakeShared<UnaryExpressionNode>("not ", expr);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expr)) {
            if (binary->op == "and" || binary->op == "or")
                return Fission::MakeShared<BinaryExpressionNode>(
                    binary->op == "and" ? "or" : "and", PushNegation(binary->left, truthiness), PushNegation(binary->right, truthiness)
                );
            if (binary->op == "==")
                return Fission::MakeShared<BinaryExpressionNode>("~=", binary->left, binary->right);
            if (binary->op == "~=")
                return Fission::MakeShared<BinaryExpressionNode>("==", binary->left, binary->right);
        }
        return Fission::MakeShared<UnaryExpressionNode>("not ", expr);
    }

    // `not X` -> X; comparisons flip; anything else is wrapped in `not (...)`.
    static std::shared_ptr<Expression> InvertCondition(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = AsNot(condition))
            return unary->operand;
        if (const auto binary = NodeCast<BinaryExpressionNode>(condition)) {
            if (binary->op == "==")
                return Fission::MakeShared<BinaryExpressionNode>("~=", binary->left, binary->right);
            if (binary->op == "~=")
                return Fission::MakeShared<BinaryExpressionNode>("==", binary->left, binary->right);
        }
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    void NormalizeChildren(std::shared_ptr<Expression> &expr, bool truthiness) {
        switch (expr->nodeKind) {
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(expr);
            NormalizeExpression(call->callee, false);
            for (auto &argument : call->arguments)
                NormalizeExpression(argument, false);
            for (auto &ret : call->rets)
                NormalizeExpression(ret, false);
            break;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(expr);
            NormalizeExpression(call->calledOn, false);
            for (auto &argument : call->arguments)
                NormalizeExpression(argument, false);
            for (auto &ret : call->rets)
                NormalizeExpression(ret, false);
            break;
        }
        case ASTNodeKind::BinaryExpression:
        case ASTNodeKind::TableBinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expr);
            // in a truthiness context the operands are only tested, so they inherit it.
            const bool operandsAreTruthiness = truthiness && (binary->op == "and" || binary->op == "or");
            NormalizeExpression(binary->left, operandsAreTruthiness);
            NormalizeExpression(binary->right, operandsAreTruthiness);
            break;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(expr);
            NormalizeExpression(compound->left, false);
            NormalizeExpression(compound->right, false);
            break;
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(expr);
            NormalizeExpression(index->left, false);
            NormalizeExpression(index->right, false);
            break;
        }
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expr);
            NormalizeExpression(member->table, false);
            NormalizeExpression(member->key, false);
            break;
        }
        case ASTNodeKind::UnaryExpression: {
            // `not` coerces its operand to a boolean, so the operand is only tested for truthiness.
            const auto unary = std::static_pointer_cast<UnaryExpressionNode>(expr);
            NormalizeExpression(unary->operand, unary->op == "not ");
            break;
        }
        case ASTNodeKind::LiteralValue:
            if (std::static_pointer_cast<LiteralNode>(expr)->bIsTableLiteral) {
                const auto table = std::static_pointer_cast<TableLiteralNode>(expr);
                for (auto &element : table->expressions)
                    NormalizeExpression(element, false);
            }
            break;
        case ASTNodeKind::IfExpression: {
            const auto conditional = std::static_pointer_cast<IfExpressionNode>(expr);
            NormalizeExpression(conditional->condition, true);
            NormalizeExpression(conditional->thenExpr, truthiness);
            NormalizeExpression(conditional->elseExpr, truthiness);
            break;
        }
        default:
            break;
        }
    }

    static std::optional<bool> BooleanValue(const std::shared_ptr<Expression> &expr) {
        if (!expr || expr->nodeKind != ASTNodeKind::LiteralValue)
            return std::nullopt;
        const auto literal = std::static_pointer_cast<LiteralNode>(expr);
        if (literal->literalKind != LiteralNodeKind::Boolean)
            return std::nullopt;
        return std::static_pointer_cast<BooleanLiteralNode>(expr)->value;
    }

    // pinned, and cleared per FactorCommonRight call so no rewritten node keeps an older render
    std::unordered_map<const Expression *, std::pair<std::shared_ptr<Expression>, std::string>> m_rendered;

    static const std::string &EmptyText() {
        static const std::string empty;
        return empty;
    }

    const std::string &RenderedExpression(const std::shared_ptr<Expression> &expr) {
        if (!expr)
            return EmptyText();
        if (const auto cached = m_rendered.find(expr.get()); cached != m_rendered.end())
            return cached->second.second;
        SourceGenerator generator;
        generator.bOmitInformationalComments = true;
        expr->Accept(&generator);
        return m_rendered.emplace(expr.get(), std::pair<std::shared_ptr<Expression>, std::string>{expr, generator.buffer.str()}).first->second.second;
    }

    // Structural equality for the factoring rewrites below. Rendering keeps this independent of node
    // identity (the lifter can build two equivalent copies of the same continuation).
    bool SameExpression(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) {
        if (a == b)
            return true;
        if (!a || !b)
            return false;
        return RenderedExpression(a) == RenderedExpression(b);
    }

    static std::shared_ptr<BinaryExpressionNode> AsLogical(const std::shared_ptr<Expression> &expr, const char *op) {
        const auto binary = NodeCast<BinaryExpressionNode>(expr);
        return binary && binary->op == op ? binary : nullptr;
    }

    static std::shared_ptr<Expression> Boolean(bool value) { return Fission::MakeShared<BooleanLiteralNode>(value); }

    static std::shared_ptr<Expression>
    MakeIf(const std::shared_ptr<Expression> &condition, const std::shared_ptr<Expression> &thenExpr, const std::shared_ptr<Expression> &elseExpr) {
        return Fission::MakeShared<IfExpressionNode>(condition, thenExpr, elseExpr);
    }

    // A multi-term boolean guard lowers to a ternary tree whose arms repeat the shared continuation:
    //   if C then R else (Y and R)            == (C or Y) and R
    //   if C then (X and R) else R            == (not C or X) and R
    //   if C then (X and R) else (Y and R)    == (if C then X else Y) and R
    // and the same shape with `or`. Each factor pulls the repeated suffix out, so a 9-term `and` chain
    // with nested `or` groups renders as `and`/`or` instead of nested ternaries.
    std::shared_ptr<Expression> FactorCommonRight(const std::shared_ptr<IfExpressionNode> &iff) {
        m_rendered.clear();
        const auto thenAnd = AsLogical(iff->thenExpr, "and");
        const auto elseAnd = AsLogical(iff->elseExpr, "and");
        if (elseAnd && SameExpression(iff->thenExpr, elseAnd->right))
            return Fission::MakeShared<BinaryExpressionNode>("and", MakeIf(iff->condition, Boolean(true), elseAnd->left), elseAnd->right);
        if (thenAnd && SameExpression(thenAnd->right, iff->elseExpr))
            return Fission::MakeShared<BinaryExpressionNode>("and", MakeIf(iff->condition, thenAnd->left, Boolean(true)), thenAnd->right);
        if (thenAnd && elseAnd && SameExpression(thenAnd->right, elseAnd->right))
            return Fission::MakeShared<BinaryExpressionNode>("and", MakeIf(iff->condition, thenAnd->left, elseAnd->left), thenAnd->right);

        const auto thenOr = AsLogical(iff->thenExpr, "or");
        const auto elseOr = AsLogical(iff->elseExpr, "or");
        if (thenOr && SameExpression(thenOr->right, iff->elseExpr))
            return Fission::MakeShared<BinaryExpressionNode>("or", MakeIf(iff->condition, thenOr->left, Boolean(false)), thenOr->right);
        if (elseOr && SameExpression(iff->thenExpr, elseOr->right))
            return Fission::MakeShared<BinaryExpressionNode>("or", MakeIf(iff->condition, Boolean(false), elseOr->left), elseOr->right);
        if (thenOr && elseOr && SameExpression(thenOr->right, elseOr->right))
            return Fission::MakeShared<BinaryExpressionNode>("or", MakeIf(iff->condition, thenOr->left, elseOr->left), thenOr->right);
        return nullptr;
    }

    // A condition is only ever tested for truthiness, so an if-expression whose arms are boolean
    // literals is exactly the short-circuit operator the compiler lowered:
    //   if C then E else false  == C and E
    //   if C then true else E   == C or E
    //   if C then false else E  == not C and E
    //   if C then E else true   == not C or E
    // This is the inverse of the if-expression fold and turns the nested ternary that a multi-term
    // boolean guard lowers into back into `and`/`or`.
    static std::shared_ptr<Expression> FoldBooleanIf(const std::shared_ptr<IfExpressionNode> &iff) {
        const auto thenValue = BooleanValue(iff->thenExpr);
        const auto elseValue = BooleanValue(iff->elseExpr);
        if (!thenValue && !elseValue)
            return nullptr;
        if (thenValue && elseValue) {
            // `if C then false else false` is only `false` if evaluating C is free of side effects and
            // throws. A comparison such as `tostring > ""` can raise, so keep the test.
            if (*thenValue == *elseValue)
                return nullptr;
            return *thenValue ? iff->condition : PushNegation(iff->condition, true);
        }
        // The non-boolean arm is a value, not a condition. Rewriting `if b then nil else true` to
        // `not b or nil` keeps truthiness but loses the value the source produced; only fold arms that
        // read something condition-shaped.
        const auto &valueArm = thenValue ? iff->elseExpr : iff->thenExpr;
        if (valueArm && valueArm->nodeKind == ASTNodeKind::LiteralValue)
            return nullptr;
        if (thenValue)
            return *thenValue ? Fission::MakeShared<BinaryExpressionNode>("or", iff->condition, iff->elseExpr)
                              : Fission::MakeShared<BinaryExpressionNode>("and", PushNegation(iff->condition, true), iff->elseExpr);
        return *elseValue ? Fission::MakeShared<BinaryExpressionNode>("or", PushNegation(iff->condition, true), iff->thenExpr)
                          : Fission::MakeShared<BinaryExpressionNode>("and", iff->condition, iff->thenExpr);
    }

    // `true and X` / `false or X` evaluate to X and compile to it. `false and X` / `true or X` never evaluate X, but the
    // compiler still emits X after the jump the literal became, so they stay.
    static std::shared_ptr<Expression> FoldBooleanLiteralOperand(const std::shared_ptr<Expression> &expr) {
        const auto binary = NodeCast<BinaryExpressionNode>(expr);
        if (!binary || (binary->op != "and" && binary->op != "or") || !binary->left)
            return nullptr;
        bool truthy = false;
        if (binary->left->nodeKind == ASTNodeKind::LiteralValue) {
            const auto literal = std::static_pointer_cast<LiteralNode>(binary->left);
            if (literal->literalKind == LiteralNodeKind::Boolean)
                truthy = std::static_pointer_cast<BooleanLiteralNode>(binary->left)->value;
            else if (literal->literalKind != LiteralNodeKind::Nil)
                return nullptr;
        } else {
            return nullptr;
        }
        const bool shortCircuits = binary->op == "and" ? !truthy : truthy;
        return shortCircuits ? nullptr : binary->right;
    }

    void NormalizeExpression(std::shared_ptr<Expression> &expr, bool truthiness) {
        if (!expr)
            return;
        NormalizeChildren(expr, truthiness);
        // Only in conditions: value positions keep the source's short-circuit form (`true and t[""]`).
        if (truthiness) {
            if (const auto iff = NodeCast<IfExpressionNode>(expr)) {
                if (auto folded = FactorCommonRight(iff)) {
                    expr = std::move(folded);
                    NormalizeExpression(expr, truthiness);
                    return;
                }
                if (auto folded = FoldBooleanIf(iff)) {
                    expr = std::move(folded);
                    NormalizeExpression(expr, truthiness);
                    return;
                }
            }
            if (auto folded = FoldBooleanLiteralOperand(expr)) {
                expr = std::move(folded);
                NormalizeExpression(expr, truthiness);
                return;
            }
        }
        const auto unary = AsNot(expr);
        if (const auto literal = unary ? BooleanValue(unary->operand) : std::nullopt) {
            expr = Boolean(!*literal);
            return;
        }
        // a value's `not` is an instruction of its own: `not (a ~= b)` keeps it, a test folds it into the jump
        if (!unary || !truthiness)
            return;
        // Only push the negation in when it removes negations overall: `not (not a or not b)` -> `a and b`
        // in a condition, but `not (a and b)` stays, since `not a or not b` reads worse.
        auto pushed = PushNegation(unary->operand, truthiness);
        if (!pushed || CountNegations(pushed) >= CountNegations(expr))
            return;
        expr = std::move(pushed);
        NormalizeExpression(expr, truthiness);
    }

    void NormalizeStatement(std::shared_ptr<Statement> &stmt) {
        switch (stmt->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(stmt);
            NormalizeExpression(declaration->value, false);
            break;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(stmt);
            NormalizeExpression(assignment->left, false);
            NormalizeExpression(assignment->right, false);
            break;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto statement = std::static_pointer_cast<ExpressionStatementNode>(stmt);
            NormalizeExpression(statement->expression, false);
            break;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(stmt);
            for (auto &value : ret->returnValues)
                NormalizeExpression(value, false);
            break;
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(stmt);
            NormalizeExpression(branch->condition, true);
            break;
        }
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(stmt);
            NormalizeExpression(loop->condition, true);
            break;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(stmt);
            NormalizeExpression(loop->condition, true);
            break;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(stmt);
            NormalizeExpression(loop->startVariable, false);
            NormalizeExpression(loop->maxIncreased, false);
            NormalizeExpression(loop->increaseBy, false);
            break;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(stmt);
            NormalizeExpression(loop->generator, false);
            NormalizeExpression(loop->state, false);
            NormalizeExpression(loop->index, false);
            break;
        }
        default:
            break;
        }
    }

    // `if cond then break end` as the first statement of a loop body. Leading comments are kept.
    static std::pair<std::shared_ptr<Expression>, size_t> AsLeadingBreakGuard(const std::shared_ptr<BlockStatementNode> &body) {
        if (!body)
            return {nullptr, 0};
        // a bare `local x` hoisted ahead of the guard only declares a fresh nil, so the guard still leads
        size_t index = 0;
        std::vector<std::string> declared;
        for (; index < body->body.size() && body->body[index]; ++index) {
            if (body->body[index]->nodeKind == ASTNodeKind::Comment)
                continue;
            const auto declaration = NodeCast<VariableDeclarationNode>(body->body[index]);
            const auto name = declaration && !declaration->value ? NodeCast<IdentifierExpressionNode>(declaration->identifier) : nullptr;
            if (!name || !name->identifier)
                break;
            declared.push_back(name->identifier->name);
        }
        if (index >= body->body.size())
            return {nullptr, index};
        const auto branch = NodeCast<IfStatementNode>(body->body[index]);
        if (!branch || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.size() != 1)
            return {nullptr, index};
        if (!NodeCast<BreakStatementNode>(branch->thenBranch->body.front()))
            return {nullptr, index};
        if (std::ranges::any_of(declared, [&](const std::string &name) { return DeclarationHoister::ExpressionMentions(branch->condition, name); }))
            return {nullptr, index};
        return {branch->condition, index};
    }

    // `break`/`continue` owned by this loop; nested loops keep theirs.
    static bool HasOwnLoopExit(const std::vector<std::shared_ptr<Statement>> &stmts) {
        for (const auto &stmt : stmts) {
            if (NodeCast<BreakStatementNode>(stmt) || NodeCast<ContinueStatementNode>(stmt))
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(stmt)) {
                if ((branch->thenBranch && HasOwnLoopExit(branch->thenBranch->body)) || (branch->elseBranch && HasOwnLoopExit(branch->elseBranch->body)))
                    return true;
            } else if (const auto block = NodeCast<BlockStatementNode>(stmt)) {
                if (HasOwnLoopExit(block->body))
                    return true;
            }
        }
        return false;
    }

    // `repeat BODY until true` runs its body once. The lifter uses that shape for a plain conditional, so
    // fold it back: `repeat if g then break end rest until true` -> `if not g then rest end`, and a guard
    // free body -> `do rest end`. A break/continue that targets the repeat would change meaning, so it
    // keeps the loop.
    void FoldOneShotRepeat(std::shared_ptr<Statement> &stmt) {
        const auto loop = NodeCast<RepeatStatementNode>(stmt);
        if (!loop || !loop->body)
            return;
        const auto literal = AsLiteral<BooleanLiteralNode>(loop->condition);
        if (!literal || !literal->value)
            return;

        const auto [guard, index] = AsLeadingBreakGuard(loop->body);
        std::vector<std::shared_ptr<Statement>> body(loop->body->body.begin(), loop->body->body.end());
        if (guard)
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(index));
        if (HasOwnLoopExit(body))
            return;

        if (guard) {
            auto branch = Fission::MakeShared<IfStatementNode>();
            branch->condition = InvertCondition(guard);
            branch->thenBranch = Fission::MakeShared<BlockStatementNode>();
            branch->thenBranch->body = std::move(body);
            stmt = branch;
            NormalizeExpression(branch->condition, true);
            return;
        }
        auto block = Fission::MakeShared<BlockStatementNode>();
        block->body = std::move(body);
        block->bEmitAsDoBlock = true;
        stmt = block;
    }

    // `while a do if b then break end rest end` -> `while a and not b do rest end`
    // Only `while` is folded here: `repeat ... until true` is a one-shot block, handled above.
    void FoldLoopGuard(const std::shared_ptr<Statement> &stmt) {
        const auto loop = NodeCast<WhileStatementNode>(stmt);
        if (!loop)
            return;
        const auto [guard, index] = AsLeadingBreakGuard(loop->body);
        if (!guard)
            return;
        loop->body->body.erase(loop->body->body.begin() + static_cast<std::ptrdiff_t>(index));
        loop->condition = Fission::MakeShared<BinaryExpressionNode>("and", loop->condition, InvertCondition(guard));
        NormalizeExpression(loop->condition, true);
    }
};
