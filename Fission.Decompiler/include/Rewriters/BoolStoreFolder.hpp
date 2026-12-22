//
// Created by Dottik on 10/12/2026.
//

// `if c then x = true else x = false end` stores the test's outcome: `x = c`. Arms that end in the same exit, which the
// lifter copies into each, are joined first so the stores meet in one diamond.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

class BoolStoreFolder : public Fission::ScopedRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        m_rendered.clear();
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(stmts[index]);
            if (!branch || !branch->condition || !branch->thenBranch)
                continue;
            if (Fold(stmts[index], *branch)) {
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

    // whether the names `body` binds, taken out of the block, would leave a reader in `tail` or the `until` behind
    bool Declares(const std::span<const std::shared_ptr<Statement>> body, const std::span<const std::shared_ptr<Statement>> tail) {
        bool read = false;
        const auto visit = [&](const std::string &name) {
            read = read || DeclarationHoister::ExpressionMentions(m_tailScopeExpr, name) ||
                   std::ranges::any_of(tail, [&](const std::shared_ptr<Statement> &later) { return m_mentions.Mentions(later, name); });
        };
        for (const auto &statement : body)
            Fission::ForEachDeclaredName(statement, visit);
        return read;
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
        // the tail has to end the block
        if (!branch->elseBranch || index + 1 != stmts.size())
            return false;
        auto &a = branch->thenBranch->body;
        auto &b = branch->elseBranch->body;
        size_t shared = SharedTail(a, b);
        if (shared && shared == a.size() && shared == b.size())
            --shared;
        if (!shared || Declares(std::span(a).first(a.size() - shared), std::span(a).last(shared)) ||
            Declares(std::span(b).first(b.size() - shared), std::span(b).last(shared)) || Declares(std::span(a).last(shared), {}))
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
    bool Identical(const IfStatementNode &branch) {
        return !branch.thenBranch->body.empty() && SameStatements(branch.thenBranch->body, branch.elseBranch->body);
    }

    static std::shared_ptr<Expression> Truth(const std::shared_ptr<Expression> &condition) {
        if (Fission::Conditions::IsBoolean(condition))
            return condition;
        return Fission::MakeShared<UnaryExpressionNode>("not ", Fission::MakeShared<UnaryExpressionNode>("not ", condition));
    }

    // a local, or a constant key of one
    static bool PlainTarget(const std::shared_ptr<Expression> &target) {
        if (LocalName(target))
            return true;
        const auto member = NodeCast<MemberExpressionNode>(target);
        return member && member->table && PlainTarget(member->table) && (AsLiteral<StringLiteralNode>(member->key) || AsLiteral<NumberLiteralNode>(member->key));
    }

    static std::shared_ptr<AssignmentStatementNode> Store(const std::shared_ptr<BlockStatementNode> &arm) {
        if (!arm || arm->body.size() != 1)
            return nullptr;
        const auto store = NodeCast<AssignmentStatementNode>(arm->body[0]);
        return store && store->extraLeft.empty() && store->extraRight.empty() && PlainTarget(store->left) ? store : nullptr;
    }

    static std::optional<bool> Literal(const std::shared_ptr<Expression> &expression) {
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return literal->value;
        return std::nullopt;
    }

    // `if c then yes else no` where one side is a boolean literal and the other always true or false
    static std::shared_ptr<Expression> Choose(const std::shared_ptr<Expression> &condition, const std::shared_ptr<Expression> &yes, const std::shared_ptr<Expression> &no) {
        using namespace Fission::Conditions;
        const auto a = Literal(yes), b = Literal(no);
        if (a && b)
            return *a == *b ? nullptr : *a ? Truth(condition) : Negated(condition);
        if (b && IsBoolean(yes))
            return Fission::MakeShared<BinaryExpressionNode>(*b ? "or" : "and", *b ? Negated(condition) : Truth(condition), yes);
        if (a && IsBoolean(no))
            return Fission::MakeShared<BinaryExpressionNode>(*a ? "or" : "and", *a ? Truth(condition) : Negated(condition), no);
        return nullptr;
    }

    // An arm finds its table after the test, one store ahead of it. A register local is read when the store runs, either way.
    bool MayFindPlaceFirst(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &condition) {
        const auto *member = NodeAs<MemberExpressionNode>(target);
        return !member || Model().IsRegisterLocal(member->table) ||
               Fission::MaySwap(Model().OfExpression(member->table), Model().OfExpression(condition));
    }

    // a diamond whose two arms store into one place, one of them a boolean literal
    bool Fold(std::shared_ptr<Statement> &slot, const IfStatementNode &branch) {
        if (!branch.elseBranch)
            return false;
        const auto yes = Store(branch.thenBranch), no = Store(branch.elseBranch);
        if (!yes || !no || Rendered(branch.thenBranch->body.front()) == Rendered(branch.elseBranch->body.front()) ||
            Rendered(yes->left) != Rendered(no->left))
            return false;
        auto value = Choose(branch.condition, yes->right, no->right);
        if (!value || !MayFindPlaceFirst(yes->left, branch.condition))
            return false;
        slot = Fission::MakeShared<AssignmentStatementNode>(yes->left, std::move(value));
        return true;
    }
};
