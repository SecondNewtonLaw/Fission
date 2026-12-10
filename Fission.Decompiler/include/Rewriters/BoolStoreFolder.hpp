//
// Created by Dottik on 10/12/2026.
//

// `if c then x = true else x = false end` stores the test's outcome: `x = c`. Arms that end in the same exit, which the
// lifter copies into each, are joined first so the stores meet in one diamond.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <memory>
#include <span>
#include <string>
#include <vector>

class BoolStoreFolder : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(stmts[index]);
            if (!branch || !branch->condition || !branch->thenBranch)
                continue;
            if (Fold(stmts[index], *branch))
                continue;
            JoinGuard(stmts, index, branch) || JoinArms(stmts, index, branch);
        }
    }

  private:
    static std::string Render(const std::span<const std::shared_ptr<Statement>> body) {
        SourceGenerator generator;
        for (const auto &statement : body)
            if (statement)
                statement->Accept(&generator);
        return generator.buffer.str();
    }

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        const auto id = NodeCast<IdentifierExpressionNode>(expression);
        return id && id->identifier && !id->identifier->bIsGlobal ? &id->identifier->name : nullptr;
    }

    static bool Exits(const std::shared_ptr<Statement> &statement) {
        return statement && (statement->nodeKind == ASTNodeKind::ReturnExpression || statement->nodeKind == ASTNodeKind::BreakStatement ||
                             statement->nodeKind == ASTNodeKind::ContinueStatement);
    }

    // how many trailing statements `a` and `b` share, ending in an exit
    static size_t SharedTail(const std::span<const std::shared_ptr<Statement>> a, const std::span<const std::shared_ptr<Statement>> b) {
        if (a.empty() || b.empty() || !Exits(a.back()) || !Exits(b.back()))
            return 0;
        size_t shared = 0;
        while (shared < a.size() && shared < b.size() && Render(a.subspan(a.size() - shared - 1, 1)) == Render(b.subspan(b.size() - shared - 1, 1)))
            ++shared;
        return shared;
    }

    // the tail may only read what both arms leave behind, not a local one of them declared
    static bool Declares(const std::span<const std::shared_ptr<Statement>> body, const std::span<const std::shared_ptr<Statement>> tail) {
        return std::ranges::any_of(body, [&](const std::shared_ptr<Statement> &statement) {
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const auto *name = declaration ? NameOf(declaration->identifier) : nullptr;
            const auto function = NodeCast<FunctionDeclarationNode>(statement);
            return (statement && statement->nodeKind == ASTNodeKind::CallExpression && std::static_pointer_cast<CallExpressionNode>(statement)->bIsLocalDeclaration) ||
                   (declaration && !name) ||
                   std::ranges::any_of(tail, [&](const std::shared_ptr<Statement> &later) {
                       return (name && DeclarationHoister::Mentions(later, *name)) ||
                              (function && function->bIsLocalDeclaration && DeclarationHoister::Mentions(later, function->functionName));
                   });
        });
    }

    // `if c then A; T end B; T`, with T leaving the block: `if c then A else B end T`
    bool JoinGuard(std::vector<std::shared_ptr<Statement>> &stmts, const size_t index, const std::shared_ptr<IfStatementNode> &branch) {
        if (branch->elseBranch && !branch->elseBranch->body.empty())
            return false;
        auto &arm = branch->thenBranch->body;
        const auto rest = std::span<const std::shared_ptr<Statement>>(stmts).subspan(index + 1);
        size_t shared = SharedTail(arm, rest);
        // identical paths keep one statement each, so the arms read as the same work behind a test
        if (shared && shared == arm.size() && shared == rest.size())
            --shared;
        if (!shared || Declares(std::span(arm).first(arm.size() - shared), rest.last(shared)) ||
            Declares(rest.first(rest.size() - shared), rest.last(shared)))
            return false;
        auto joined = Fission::MakeShared<IfStatementNode>(*branch);
        joined->thenBranch = Fission::MakeShared<BlockStatementNode>();
        joined->thenBranch->body.assign(arm.begin(), arm.end() - static_cast<std::ptrdiff_t>(shared));
        joined->elseBranch = Fission::MakeShared<BlockStatementNode>();
        joined->elseBranch->body.assign(rest.begin(), rest.end() - static_cast<std::ptrdiff_t>(shared));
        std::shared_ptr<Statement> folded = joined;
        if (!Fold(folded, *joined) && !Identical(*joined))
            return false;
        std::vector<std::shared_ptr<Statement>> tail(rest.end() - static_cast<std::ptrdiff_t>(shared), rest.end());
        stmts.resize(index);
        stmts.push_back(std::move(folded));
        stmts.insert(stmts.end(), tail.begin(), tail.end());
        return true;
    }

    // `if c then A; T else B; T end`: `if c then A else B end T`
    bool JoinArms(std::vector<std::shared_ptr<Statement>> &stmts, const size_t index, const std::shared_ptr<IfStatementNode> &branch) {
        if (!branch->elseBranch)
            return false;
        auto &a = branch->thenBranch->body;
        auto &b = branch->elseBranch->body;
        size_t shared = SharedTail(a, b);
        if (shared && shared == a.size() && shared == b.size())
            --shared;
        if (!shared || Declares(std::span(a).first(a.size() - shared), std::span(a).last(shared)) ||
            Declares(std::span(b).first(b.size() - shared), std::span(b).last(shared)))
            return false;
        auto joined = Fission::MakeShared<IfStatementNode>(*branch);
        joined->thenBranch = Fission::MakeShared<BlockStatementNode>();
        joined->thenBranch->body.assign(a.begin(), a.end() - static_cast<std::ptrdiff_t>(shared));
        joined->elseBranch = Fission::MakeShared<BlockStatementNode>();
        joined->elseBranch->body.assign(b.begin(), b.end() - static_cast<std::ptrdiff_t>(shared));
        std::shared_ptr<Statement> folded = joined;
        if (!Fold(folded, *joined) && !Identical(*joined))
            return false;
        std::vector<std::shared_ptr<Statement>> tail(a.end() - static_cast<std::ptrdiff_t>(shared), a.end());
        stmts[index] = std::move(folded);
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index) + 1, tail.begin(), tail.end());
        return true;
    }

    // both arms do the same, which leaves only the test to run
    static bool Identical(const IfStatementNode &branch) {
        return !branch.thenBranch->body.empty() && Render(branch.thenBranch->body) == Render(branch.elseBranch->body);
    }

    // a value that is always true or false
    static bool Boolean(const std::shared_ptr<Expression> &expression) {
        if (AsLiteral<BooleanLiteralNode>(expression))
            return true;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "not ";
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return false;
        const auto &op = binary->op;
        if (op == "==" || op == "~=" || op == "<" || op == "<=" || op == ">" || op == ">=")
            return true;
        return (op == "and" || op == "or") && Boolean(binary->left) && Boolean(binary->right);
    }

    static std::shared_ptr<Expression> Truth(const std::shared_ptr<Expression> &condition) {
        if (Boolean(condition))
            return condition;
        return Fission::MakeShared<UnaryExpressionNode>("not ", Fission::MakeShared<UnaryExpressionNode>("not ", condition));
    }

    static std::shared_ptr<Expression> Not(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not " && Boolean(unary->operand))
            return unary->operand;
        if (const auto binary = NodeCast<BinaryExpressionNode>(condition); binary && binary->nodeKind == ASTNodeKind::BinaryExpression && (binary->op == "==" || binary->op == "~="))
            return Fission::MakeShared<BinaryExpressionNode>(binary->op == "==" ? "~=" : "==", binary->left, binary->right);
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    // a local, or a constant key of one: storing there runs nothing the test could observe out of order
    static bool PlainTarget(const std::shared_ptr<Expression> &target) {
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(target))
            return identifier->identifier && !identifier->identifier->bIsGlobal;
        const auto member = NodeCast<MemberExpressionNode>(target);
        return member && member->table && PlainTarget(member->table) && (AsLiteral<StringLiteralNode>(member->key) || AsLiteral<NumberLiteralNode>(member->key));
    }

    static std::shared_ptr<AssignmentStatementNode> Store(const std::shared_ptr<BlockStatementNode> &arm) {
        if (!arm || arm->body.size() != 1)
            return nullptr;
        const auto store = NodeCast<AssignmentStatementNode>(arm->body[0]);
        return store && PlainTarget(store->left) ? store : nullptr;
    }

    static std::optional<bool> Literal(const std::shared_ptr<Expression> &expression) {
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return literal->value;
        return std::nullopt;
    }

    // `if c then yes else no` where one side is a boolean literal and the other always true or false
    static std::shared_ptr<Expression> Choose(const std::shared_ptr<Expression> &condition, const std::shared_ptr<Expression> &yes, const std::shared_ptr<Expression> &no) {
        const auto a = Literal(yes), b = Literal(no);
        if (a && b)
            return *a == *b ? nullptr : *a ? Truth(condition) : Not(condition);
        if (b && Boolean(yes))
            return Fission::MakeShared<BinaryExpressionNode>(*b ? "or" : "and", *b ? Not(condition) : Truth(condition), yes);
        if (a && Boolean(no))
            return Fission::MakeShared<BinaryExpressionNode>(*a ? "or" : "and", *a ? Truth(condition) : Not(condition), no);
        return nullptr;
    }

    // a diamond whose two arms store into one place, one of them a boolean literal
    static bool Fold(std::shared_ptr<Statement> &slot, const IfStatementNode &branch) {
        if (!branch.elseBranch || branch.thenBranch->body.size() != 1 || branch.elseBranch->body.size() != 1 ||
            Render(branch.thenBranch->body) == Render(branch.elseBranch->body))
            return false;
        const auto yes = Store(branch.thenBranch), no = Store(branch.elseBranch);
        if (!yes || !no || Render({Fission::MakeShared<ExpressionStatementNode>(yes->left)}) != Render({Fission::MakeShared<ExpressionStatementNode>(no->left)}))
            return false;
        auto value = Choose(branch.condition, yes->right, no->right);
        if (!value)
            return false;
        slot = Fission::MakeShared<AssignmentStatementNode>(yes->left, std::move(value));
        return true;
    }

    static std::string Render(const std::vector<std::shared_ptr<Statement>> &body) { return Render(std::span<const std::shared_ptr<Statement>>(body)); }
};
