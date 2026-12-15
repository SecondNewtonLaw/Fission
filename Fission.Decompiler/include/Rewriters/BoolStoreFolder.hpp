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
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

class BoolStoreFolder : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        m_rendered.clear();
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(stmts[index]);
            if (!branch || !branch->condition || !branch->thenBranch)
                continue;
            if (Fold(stmts[index], *branch, stmts, index)) {
                m_rendered.clear(); // the fold replaced the statement
                continue;
            }
            if (JoinGuard(stmts, index, branch) || JoinArms(stmts, index, branch))
                m_rendered.clear(); // the join rebuilt and dropped statements
        }
    }

  private:
    // rendered text is only an equality key; the pinned key keeps a dropped node's address from answering for a new
    // one, and a successful join or fold drops the entries it rewrote
    std::unordered_map<const Statement *, std::pair<std::shared_ptr<Statement>, std::string>> m_rendered;
    DeclarationHoister::MentionCache m_mentions;

    static const std::string &EmptyText() {
        static const std::string empty;
        return empty;
    }

    template <typename Node> const std::string &Rendered(const std::shared_ptr<Node> &node) {
        if (!node)
            return EmptyText();
        const auto key = static_cast<const Statement *>(node.get());
        if (const auto cached = m_rendered.find(key); cached != m_rendered.end())
            return cached->second.second;
        SourceGenerator generator;
        node->Accept(&generator);
        return m_rendered.emplace(key, std::pair<std::shared_ptr<Statement>, std::string>{node, generator.buffer.str()}).first->second.second;
    }

    // a statement list renders as the concatenation of its statements, so compare that text without rebuilding it
    bool SameStatements(const std::span<const std::shared_ptr<Statement>> a, const std::span<const std::shared_ptr<Statement>> b) {
        size_t i = 0, j = 0, offsetA = 0, offsetB = 0;
        while (true) {
            while (i < a.size() && offsetA == Rendered(a[i]).size()) {
                ++i;
                offsetA = 0;
            }
            while (j < b.size() && offsetB == Rendered(b[j]).size()) {
                ++j;
                offsetB = 0;
            }
            if (i == a.size() || j == b.size())
                return i == a.size() && j == b.size();
            const std::string_view textA(Rendered(a[i])), textB(Rendered(b[j]));
            const size_t length = std::min(textA.size() - offsetA, textB.size() - offsetB);
            if (textA.substr(offsetA, length) != textB.substr(offsetB, length))
                return false;
            offsetA += length;
            offsetB += length;
        }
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
    size_t SharedTail(const std::span<const std::shared_ptr<Statement>> a, const std::span<const std::shared_ptr<Statement>> b) {
        if (a.empty() || b.empty() || !Exits(a.back()) || !Exits(b.back()))
            return 0;
        size_t shared = 0;
        while (shared < a.size() && shared < b.size() && Rendered(a[a.size() - shared - 1]) == Rendered(b[b.size() - shared - 1]))
            ++shared;
        return shared;
    }

    // the tail may only read what both arms leave behind, not a local one of them declared
    bool Declares(const std::span<const std::shared_ptr<Statement>> body, const std::span<const std::shared_ptr<Statement>> tail) {
        return std::ranges::any_of(body, [&](const std::shared_ptr<Statement> &statement) {
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const auto *name = declaration ? NameOf(declaration->identifier) : nullptr;
            const auto function = NodeCast<FunctionDeclarationNode>(statement);
            return (statement && statement->nodeKind == ASTNodeKind::CallExpression && std::static_pointer_cast<CallExpressionNode>(statement)->bIsLocalDeclaration) ||
                   (declaration && !name) ||
                   std::ranges::any_of(tail, [&](const std::shared_ptr<Statement> &later) {
                       return (name && m_mentions.Mentions(later, *name)) ||
                              (function && function->bIsLocalDeclaration && m_mentions.Mentions(later, function->functionName));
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
        if (!Fold(folded, *joined, stmts, index) && !Identical(*joined))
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
        if (!Fold(folded, *joined, stmts, index) && !Identical(*joined))
            return false;
        std::vector<std::shared_ptr<Statement>> tail(a.end() - static_cast<std::ptrdiff_t>(shared), a.end());
        stmts[index] = std::move(folded);
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index) + 1, tail.begin(), tail.end());
        return true;
    }

    // both arms do the same, which leaves only the test to run
    bool Identical(const IfStatementNode &branch) {
        return !branch.thenBranch->body.empty() && SameStatements(branch.thenBranch->body, branch.elseBranch->body);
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

    static bool Pure(const std::shared_ptr<Expression> &expression) {
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression))
            return identifier->identifier && !identifier->identifier->bIsGlobal;
        if (AsLiteral<BooleanLiteralNode>(expression) || AsLiteral<NumberLiteralNode>(expression) || AsLiteral<StringLiteralNode>(expression))
            return true;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "not " && Pure(unary->operand);
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        return binary && binary->nodeKind == ASTNodeKind::BinaryExpression && (binary->op == "and" || binary->op == "or") && Pure(binary->left) &&
               Pure(binary->right);
    }

    static bool ExpressionCaptures(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression))
            return function->capturedNames.contains(name) || BlockCaptures(function->lpFunctionBody, name);
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || ExpressionCaptures(child, name); });
        return found;
    }

    static bool StatementCaptures(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->capturedNames.contains(name) || BlockCaptures(function->lpFunctionBody, name);
        bool found = false;
        if (const auto expression = AsExpression(statement))
            found = ExpressionCaptures(expression, name);
        else
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &child) { found = found || ExpressionCaptures(child, name); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || StatementCaptures(child, name);
        });
        return found;
    }

    static bool BlockCaptures(const std::shared_ptr<BlockStatementNode> &block, const std::string &name) {
        return block && std::ranges::any_of(block->body, [&](const std::shared_ptr<Statement> &statement) { return StatementCaptures(statement, name); });
    }

    // a local declared in `scope` before `index` that no closure captures, so no call can write it
    static bool UnwrittenLocal(const std::string &name, const std::vector<std::shared_ptr<Statement>> &scope, size_t index) {
        for (size_t declared = index; declared-- > 0;) {
            const auto declaration = NodeCast<VariableDeclarationNode>(scope[declared]);
            const auto *declaredName = declaration ? NameOf(declaration->identifier) : nullptr;
            if (!declaration || (declaredName && *declaredName != name))
                continue;
            if (!declaredName)
                return false;
            return std::ranges::none_of(scope.begin() + static_cast<std::ptrdiff_t>(declared) + 1, scope.end(),
                                        [&](const std::shared_ptr<Statement> &later) { return StatementCaptures(later, name); });
        }
        return false;
    }

    // a member store on anything but a local evaluates its table before the test's calls run; a local's register is read at the store
    bool StoreBaseSafe(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &condition, const std::vector<std::shared_ptr<Statement>> &scope,
                              size_t index) {
        if (Pure(condition))
            return true;
        const auto member = NodeCast<MemberExpressionNode>(target);
        if (!member)
            return true;
        const auto base = NodeCast<IdentifierExpressionNode>(member->table);
        if (!base || !base->identifier || base->identifier->bIsGlobal)
            return false;
        const auto *function = m_functionStack.empty() ? nullptr : m_functionStack.back();
        return UnwrittenLocal(base->identifier->name, scope, index) ||
               (function && std::ranges::any_of(function->argumentsNames, [&](const auto &argument) {
                    const auto named = argument.second ? NodeCast<IdentifierExpressionNode>(argument.second->argumentName) : nullptr;
                    return named && named->identifier && named->identifier->name == base->identifier->name;
                }));
    }

    // a diamond whose two arms store into one place, one of them a boolean literal
    bool Fold(std::shared_ptr<Statement> &slot, const IfStatementNode &branch, const std::vector<std::shared_ptr<Statement>> &scope, size_t index) {
        if (!branch.elseBranch || branch.thenBranch->body.size() != 1 || branch.elseBranch->body.size() != 1)
            return false;
        const auto yes = Store(branch.thenBranch), no = Store(branch.elseBranch);
        if (!yes || !no || Rendered(branch.thenBranch->body.front()) == Rendered(branch.elseBranch->body.front()) ||
            Rendered(yes->left) != Rendered(no->left))
            return false;
        auto value = Choose(branch.condition, yes->right, no->right);
        if (!value || !StoreBaseSafe(yes->left, branch.condition, scope, index))
            return false;
        slot = Fission::MakeShared<AssignmentStatementNode>(yes->left, std::move(value));
        return true;
    }
};
