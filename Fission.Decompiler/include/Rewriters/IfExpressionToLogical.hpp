// Writes a choice whose first value is a truthy constant as `C and A or B` or as an if-expression, which compile alike: the form the
// program's other choices prove its author uses.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <memory>
#include <utility>
#include <vector>

class IfExpressionToLogical : public ASTRewriter {
  public:
    // `logical` also rewrites value arms into `C and A or B`; the boolean folds are exact and always run.
    void Run(std::vector<std::shared_ptr<Statement>> &statements, const bool logical = true) {
        m_logical = logical;
        if (logical) {
            m_counting = true;
            ASTRewriter::Run(statements);
            m_counting = false;
            m_asIf = m_ifs > m_logicals || (m_ifs == m_logicals && m_iteratesDirectly && !m_callsPairs);
        }
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        if (m_counting) {
            for (const auto &statement : stmts)
                Count(statement);
            return;
        }
        for (size_t at = 0; at < stmts.size(); ++at) {
            auto &statement = stmts[at];
            const bool branched = statement && statement->nodeKind == ASTNodeKind::IfStatement;
            FoldBooleanBranch(statement);
            if (m_logical)
                FoldAssignmentBranch(statement);
            if (branched && at > 0 && Initializes(stmts[at - 1], statement)) {
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at));
                --at;
            }
            ForEachStatementExpression(stmts[at], [&](const std::shared_ptr<Expression> &expression) {
                Transform(const_cast<std::shared_ptr<Expression> &>(expression), m_logical, m_asIf);
                if (m_asIf)
                    WriteAsIf(const_cast<std::shared_ptr<Expression> &>(expression), DecidesBranch(stmts[at]));
            });
        }
    }

  private:
    bool m_logical = true, m_counting = false, m_asIf = false;
    // choices only an if-expression, or only `and`/`or`, compiles to
    size_t m_ifs = 0, m_logicals = 0;
    bool m_iteratesDirectly = false, m_callsPairs = false;

    void Count(const std::shared_ptr<Statement> &statement) {
        if (const auto *loop = NodeAs<ForGeneralNode>(statement)) {
            const auto *call = NodeAs<CallExpressionNode>(loop->generator);
            const auto *callee = call ? NodeAs<IdentifierExpressionNode>(call->callee) : nullptr;
            const bool pairs = callee && callee->identifier && (callee->identifier->name == "pairs" || callee->identifier->name == "ipairs");
            (pairs ? m_callsPairs : m_iteratesDirectly) |= pairs || !call;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { Count(expression, DecidesBranch(statement)); });
    }

    static bool DecidesBranch(const std::shared_ptr<Statement> &statement) {
        return statement && (statement->nodeKind == ASTNodeKind::IfStatement || statement->nodeKind == ASTNodeKind::WhileStatement ||
                             statement->nodeKind == ASTNodeKind::RepeatStatement);
    }

    // `a and 1 or b and 2 or c` as `if a then 1 elseif b then 2 else c`, wherever it is a value
    static void WriteAsIf(std::shared_ptr<Expression> &slot, const bool tests) {
        // the operands of the `or` chain, last one first
        std::vector<std::shared_ptr<Expression> *> terms;
        auto *first = &slot;
        while (const auto either = Fission::Conditions::AsLogical(*first, "or")) {
            terms.push_back(&either->right);
            first = &either->left;
        }
        if (terms.empty()) {
            const auto *conditional = NodeAs<IfExpressionNode>(slot);
            const bool joins = conditional || Fission::Conditions::AsLogical(slot, "and");
            ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) {
                WriteAsIf(const_cast<std::shared_ptr<Expression> &>(child), (conditional && &child == &conditional->condition) || (tests && joins));
            });
            return;
        }
        terms.push_back(first);
        for (auto *term : terms)
            WriteAsIf(*term, tests);
        if (tests)
            return;
        auto value = *terms.front();
        size_t at = 1;
        for (; at < terms.size(); ++at) {
            const auto both = Fission::Conditions::AsLogical(*terms[at], "and");
            const auto kind = both ? FoldedConstant(both->right) : ConstantKind::None;
            if (kind != ConstantKind::Number && kind != ConstantKind::String)
                break;
            value = Fission::MakeShared<IfExpressionNode>(both->left, both->right, value);
        }
        if (at == 1)
            return;
        if (at == terms.size()) {
            slot = value;
            return;
        }
        auto chain = *terms.back();
        for (size_t next = terms.size() - 1; next > at; --next)
            chain = Fission::MakeShared<BinaryExpressionNode>("or", chain, *terms[next - 1]);
        slot = Fission::MakeShared<BinaryExpressionNode>("or", chain, value);
    }

    // `tests`: the expression only decides a branch, where `and`/`or` choose nothing
    void Count(const std::shared_ptr<Expression> &expression, const bool tests) {
        if (const auto *conditional = NodeAs<IfExpressionNode>(expression)) {
            m_ifs += !IsTruthyConstant(conditional->thenExpr) && !AsLiteral<BooleanLiteralNode>(conditional->thenExpr);
            Count(conditional->condition, true);
            Count(conditional->thenExpr, tests);
            Count(conditional->elseExpr, tests);
            return;
        }
        if (const auto either = Fission::Conditions::AsLogical(expression, "or"); either && !tests)
            if (const auto both = Fission::Conditions::AsLogical(either->left, "and"))
                m_logicals += !IsTruthyConstant(both->right) && !Fission::Conditions::IsBoolean(both->right);
        const bool joins = Fission::Conditions::AsLogical(expression, "or") || Fission::Conditions::AsLogical(expression, "and");
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Count(child, tests && joins); });
    }

    // `if c then x = false else x = true end` is the compiler's shape for `x = not c`: the test runs before the store either way
    static void FoldBooleanBranch(std::shared_ptr<Statement> &statement) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || !branch->elseBranch || branch->thenBranch->body.size() != 1 || branch->elseBranch->body.size() != 1)
            return;
        const auto *first = NameStore(branch->thenBranch->body.front());
        const auto *second = NameStore(branch->elseBranch->body.front());
        const auto yes = first ? AsLiteral<BooleanLiteralNode>(first->right) : nullptr;
        const auto no = second ? AsLiteral<BooleanLiteralNode>(second->right) : nullptr;
        if (!yes || !no || yes->value == no->value || !Fission::Conditions::SameOperand(first->left, second->left))
            return;
        std::shared_ptr<Expression> value = Fission::MakeShared<IfExpressionNode>(branch->condition, first->right, second->right);
        Transform(value, false, false);
        if (!NodeCast<IfExpressionNode>(value))
            statement = Fission::MakeShared<AssignmentStatementNode>(first->left, value);
    }

    // `local x` and the store `x = value` right after it: the value moves into the declaration
    static bool Initializes(const std::shared_ptr<Statement> &before, const std::shared_ptr<Statement> &statement) {
        const auto declaration = NodeCast<VariableDeclarationNode>(before);
        const auto *store = NameStore(statement);
        if (!declaration || !store || declaration->value || !declaration->extraIdentifiers.empty() || declaration->bExported ||
            !Fission::Conditions::SameOperand(declaration->identifier, store->left) ||
            DeclarationHoister::ExpressionMentions(store->right, NodeAs<IdentifierExpressionNode>(store->left)->identifier->name))
            return false;
        declaration->value = store->right;
        return true;
    }

    // the assignment of one value to one name
    static const AssignmentStatementNode *NameStore(const std::shared_ptr<Statement> &statement) {
        const auto *assignment = NodeAs<AssignmentStatementNode>(statement);
        const auto *name = assignment ? NodeAs<IdentifierExpressionNode>(assignment->left) : nullptr;
        return name && name->identifier && assignment->right && assignment->extraLeft.empty() && assignment->extraRight.empty() ? assignment : nullptr;
    }

    bool ExtractAssignmentValue(const std::shared_ptr<Statement> &statement, std::shared_ptr<Expression> &target, std::shared_ptr<Expression> &value) const {
        if (!statement)
            return false;
        if (const auto block = NodeCast<BlockStatementNode>(statement))
            return block->body.size() == 1 && ExtractAssignmentValue(block->body.front(), target, value);
        if (const auto *assignment = NameStore(statement)) {
            target = assignment->left;
            value = assignment->right;
            return true;
        }
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || !branch->elseBranch)
            return false;
        std::shared_ptr<Expression> thenTarget, elseTarget, thenValue, elseValue;
        if (!ExtractAssignmentValue(branch->thenBranch, thenTarget, thenValue) || !ExtractAssignmentValue(branch->elseBranch, elseTarget, elseValue))
            return false;
        if (!Fission::Conditions::SameOperand(thenTarget, elseTarget) || !IsTruthyConstant(thenValue))
            return false;
        target = thenTarget;
        value = Fission::MakeShared<IfExpressionNode>(branch->condition, thenValue, elseValue);
        return true;
    }

    void FoldAssignmentBranch(std::shared_ptr<Statement> &statement) const {
        if (!NodeCast<IfStatementNode>(statement))
            return;
        std::shared_ptr<Expression> target, value;
        if (!ExtractAssignmentValue(statement, target, value))
            return;
        statement = Fission::MakeShared<AssignmentStatementNode>(target, value);
    }

    // A truthy compile-time constant: only then does `C and A or B` compile to the if-expression's own jumps; any other
    // middle value gets a truthiness test of its own
    static bool IsTruthyConstant(const std::shared_ptr<Expression> &expression) {
        if (const auto boolean = AsLiteral<BooleanLiteralNode>(expression))
            return boolean->value;
        const auto kind = FoldedConstant(expression);
        if (kind == ConstantKind::Number || kind == ConstantKind::String)
            return true;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression)) {
            if (binary->op == "or")
                return IsTruthyConstant(binary->right) || IsTruthyConstant(binary->left);
            if (binary->op == "and")
                return IsTruthyConstant(binary->left) && IsTruthyConstant(binary->right);
        }
        if (const auto conditional = NodeCast<IfExpressionNode>(expression))
            return IsTruthyConstant(conditional->thenExpr) && IsTruthyConstant(conditional->elseExpr);
        return false;
    }

    // `asIf`: a choice between constants stays an if-expression
    static void Transform(std::shared_ptr<Expression> &slot, const bool logical, const bool asIf) {
        if (!slot)
            return;
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) {
            Transform(const_cast<std::shared_ptr<Expression> &>(child), logical, asIf);
        });

        auto conditional = NodeCast<IfExpressionNode>(slot);
        if (!conditional) {
            Straighten(slot);
            return;
        }

        // `if c then false else true` is exactly `not c`, and a comparison or `not` read as a value is already the boolean
        // `if c then true else false` picks
        const auto yes = AsLiteral<BooleanLiteralNode>(conditional->thenExpr), no = AsLiteral<BooleanLiteralNode>(conditional->elseExpr);
        if (yes && no && !yes->value && no->value) {
            slot = Fission::Conditions::Negated(conditional->condition);
            return;
        }
        if (yes && no && yes->value && !no->value && Fission::Conditions::IsBoolean(conditional->condition)) {
            slot = conditional->condition;
            return;
        }

        if (!logical)
            return;

        // `if c then a or b else b` is `c and a or b` for any `a`
        if (const auto either = Fission::Conditions::AsLogical(conditional->thenExpr, "or");
            either && Fission::Conditions::SameArm(either->right, conditional->elseExpr)) {
            slot = Fission::MakeShared<BinaryExpressionNode>(
                "or", Fission::MakeShared<BinaryExpressionNode>("and", conditional->condition, either->left), conditional->elseExpr
            );
            return;
        }
        if (asIf)
            return;

        std::vector<std::pair<std::shared_ptr<Expression>, std::shared_ptr<Expression>>> arms;
        auto cursor = conditional;
        while (cursor) {
            if (!IsTruthyConstant(cursor->thenExpr))
                return;
            arms.emplace_back(cursor->condition, cursor->thenExpr);
            cursor = NodeCast<IfExpressionNode>(cursor->elseExpr);
        }
        auto tail = conditional;
        while (const auto next = NodeCast<IfExpressionNode>(tail->elseExpr))
            tail = next;
        std::shared_ptr<Expression> result = tail->elseExpr;
        for (auto it = arms.rbegin(); it != arms.rend(); ++it)
            result = Fission::MakeShared<BinaryExpressionNode>("or", Fission::MakeShared<BinaryExpressionNode>("and", it->first, it->second), result);
        slot = result;
        Straighten(slot);
    }

    // `a and true or b` is `a or b` where `a` is a test, and `a or (b or c)` is `a or b or c`
    static void Straighten(std::shared_ptr<Expression> &slot) {
        const auto choice = NodeCast<BinaryExpressionNode>(slot);
        if (!choice || (choice->op != "or" && choice->op != "and"))
            return;
        for (auto either = choice; either && either->op == "or"; either = NodeCast<BinaryExpressionNode>(either->left)) {
            // the last term but one, then those ahead of it
            const auto before = Fission::Conditions::AsLogical(either->left, "or");
            auto &term = before ? before->right : either->left;
            if (const auto test = Fission::Conditions::AsLogical(term, "and"); test && Fission::Conditions::IsTrueWhenTruthy(test->left))
                if (const auto yes = AsLiteral<BooleanLiteralNode>(test->right); yes && yes->value)
                    term = test->left;
        }
        std::vector<std::shared_ptr<Expression>> terms;
        for (auto next = choice; next; next = Fission::Conditions::AsLogical(next->right, choice->op.c_str())) {
            terms.push_back(next->left);
            if (!Fission::Conditions::AsLogical(next->right, choice->op.c_str()))
                terms.push_back(next->right);
        }
        if (terms.size() < 3)
            return;
        slot = terms.front();
        for (size_t at = 1; at < terms.size(); ++at)
            slot = Fission::MakeShared<BinaryExpressionNode>(choice->op, slot, terms[at]);
    }
};
