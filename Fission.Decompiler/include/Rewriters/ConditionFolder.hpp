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
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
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
    // `local X = E; return not X` -> `return not E`. The temp only exists because the lifter needs the
    // negated operand in a register; adjacency keeps evaluation order.
    static void FoldNegatedTemps(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto temp = NodeAs<VariableDeclarationNode>(stmts[i]) ? Fission::AsVariableStore(stmts[i]) : std::nullopt;
            const auto *ret = NodeAs<ReturnStatementNode>(stmts[i + 1]);
            if (!temp || !ret || ret->returnValues.size() != 1)
                continue;
            const auto operand = Fission::Conditions::NotOperand(ret->returnValues.front());
            if (!NodeAs<IdentifierExpressionNode>(operand) || !Fission::Conditions::SameOperand(operand, temp->target))
                continue;
            stmts[i] = Fission::MakeShared<ReturnStatementNode>(
                std::vector<std::shared_ptr<Expression>>{Fission::MakeShared<UnaryExpressionNode>("not ", temp->value)}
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

    // `not expr` for a place that only tests it: the negation goes into `and`/`or` and flips `==`/`~=`. Operands stay in evaluation
    // order, so short-circuiting is preserved.
    static std::shared_ptr<Expression> PushNegation(const std::shared_ptr<Expression> &expr) {
        if (const auto binary = NodeCast<BinaryExpressionNode>(expr); binary && (binary->op == "and" || binary->op == "or"))
            return Fission::MakeShared<BinaryExpressionNode>(binary->op == "and" ? "or" : "and", PushNegation(binary->left), PushNegation(binary->right));
        return Fission::Conditions::Inverted(expr);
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
        const auto thenAnd = Fission::Conditions::AsLogical(iff->thenExpr, "and");
        const auto elseAnd = Fission::Conditions::AsLogical(iff->elseExpr, "and");
        if (elseAnd && SameExpression(iff->thenExpr, elseAnd->right))
            return Fission::MakeShared<BinaryExpressionNode>("and", MakeIf(iff->condition, Boolean(true), elseAnd->left), elseAnd->right);
        if (thenAnd && SameExpression(thenAnd->right, iff->elseExpr))
            return Fission::MakeShared<BinaryExpressionNode>("and", MakeIf(iff->condition, thenAnd->left, Boolean(true)), thenAnd->right);
        if (thenAnd && elseAnd && SameExpression(thenAnd->right, elseAnd->right))
            return Fission::MakeShared<BinaryExpressionNode>("and", MakeIf(iff->condition, thenAnd->left, elseAnd->left), thenAnd->right);

        const auto thenOr = Fission::Conditions::AsLogical(iff->thenExpr, "or");
        const auto elseOr = Fission::Conditions::AsLogical(iff->elseExpr, "or");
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
            return *thenValue ? iff->condition : PushNegation(iff->condition);
        }
        // The non-boolean arm is a value, not a condition. Rewriting `if b then nil else true` to
        // `not b or nil` keeps truthiness but loses the value the source produced; only fold arms that
        // read something condition-shaped.
        const auto &valueArm = thenValue ? iff->elseExpr : iff->thenExpr;
        if (valueArm && valueArm->nodeKind == ASTNodeKind::LiteralValue)
            return nullptr;
        if (thenValue)
            return *thenValue ? Fission::MakeShared<BinaryExpressionNode>("or", iff->condition, iff->elseExpr)
                              : Fission::MakeShared<BinaryExpressionNode>("and", PushNegation(iff->condition), iff->elseExpr);
        return *elseValue ? Fission::MakeShared<BinaryExpressionNode>("or", PushNegation(iff->condition), iff->thenExpr)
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
        auto pushed = PushNegation(unary->operand);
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
            const auto *declaration = NodeAs<VariableDeclarationNode>(body->body[index]);
            if (!declaration || declaration->value)
                break;
            Fission::ForEachDeclaredName(body->body[index], [&](const std::string &name) { declared.push_back(name); });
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
        if (!loop || !loop->body || loop->bCompiled)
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
            branch->condition = Fission::Conditions::Inverted(guard);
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
        loop->condition = Fission::MakeShared<BinaryExpressionNode>("and", loop->condition, Fission::Conditions::Inverted(guard));
        NormalizeExpression(loop->condition, true);
    }
};

class ConjunctionSpeller : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ASTRewriter::Run(statements);
        // an author who negates one group as a whole does so with most
        if (m_negatesGroups) {
            m_fewest = 2;
            ASTRewriter::Run(statements);
        }
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (auto &stmt : stmts) {
            if (!stmt)
                continue;
            switch (stmt->nodeKind) {
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(stmt);
                branch->condition = AllOf(Fission::Conditions::SpelledTest(branch->condition));
                break;
            }
            case ASTNodeKind::WhileStatement: {
                const auto loop = std::static_pointer_cast<WhileStatementNode>(stmt);
                loop->condition = Fission::Conditions::SpelledTest(loop->condition);
                break;
            }
            case ASTNodeKind::RepeatStatement: {
                const auto loop = std::static_pointer_cast<RepeatStatementNode>(stmt);
                loop->condition = Fission::Conditions::SpelledTest(loop->condition);
                break;
            }
            default:
                break;
            }
            const bool tests =
                stmt->nodeKind == ASTNodeKind::IfStatement || stmt->nodeKind == ASTNodeKind::WhileStatement || stmt->nodeKind == ASTNodeKind::RepeatStatement;
            ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expression) {
                Flip(const_cast<std::shared_ptr<Expression> &>(expression), !tests, !tests);
            });
        }
    }

  private:
    // `not a or not b or not c or not d` and longer is mostly written `not (a and b and c and d)`
    size_t m_fewest = 4;
    // whether a test negates a group with an order test in it, `not (a and b > 0)`, which nothing else spells
    bool m_negatesGroups = false;

    static bool AllOrder(const std::shared_ptr<Expression> &group) {
        std::vector<std::shared_ptr<Expression>> terms;
        Fission::Conditions::Terms(group, "and", terms);
        return std::ranges::all_of(terms, [](const std::shared_ptr<Expression> &term) {
            const auto *compare = NodeAs<BinaryExpressionNode>(term);
            return compare && Fission::Conditions::IsOrder(compare->op);
        });
    }

    std::shared_ptr<Expression> AllOf(const std::shared_ptr<Expression> &test) {
        std::vector<std::shared_ptr<Expression>> terms;
        Fission::Conditions::Terms(test, "or", terms);
        for (const auto &term : terms)
            if (const auto group = Fission::Conditions::AsLogical(Fission::Conditions::NotOperand(term), "and"))
                m_negatesGroups = m_negatesGroups || (Fission::Conditions::HoldsOrder(group) && !AllOrder(group));
        for (auto &term : terms) {
            term = Fission::Conditions::NotOperand(term);
            if (!term || NodeAs<BinaryExpressionNode>(term))
                return test;
        }
        return terms.size() < m_fewest ? test : Fission::MakeShared<UnaryExpressionNode>("not ", Fission::Conditions::Chain("and", terms));
    }

    // `truthy`, `falsy`: whether anything takes the value itself when it is that
    static void Flip(std::shared_ptr<Expression> &slot, const bool truthy = true, const bool falsy = true) {
        if (auto flipped = Fission::Conditions::FlippedGroup(slot, !truthy && !falsy))
            slot = std::move(flipped);
        const auto either = Fission::Conditions::AsLogical(slot, "or"), both = Fission::Conditions::AsLogical(slot, "and");
        if (either || both) {
            Flip((either ? either : both)->left, either && truthy, both && falsy);
            Flip((either ? either : both)->right, truthy, falsy);
            return;
        }
        const auto *choice = NodeAs<IfExpressionNode>(slot);
        const bool negates = Fission::Conditions::NotOperand(slot) != nullptr;
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) {
            const bool tested = negates || (choice && &child == &choice->condition);
            Flip(const_cast<std::shared_ptr<Expression> &>(child), !tested && (!choice || truthy), !tested && (!choice || falsy));
        });
    }
};
