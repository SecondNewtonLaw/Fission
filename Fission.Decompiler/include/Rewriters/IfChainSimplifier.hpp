//
// Created by Dottik on 2/6/2026.
//

// Flips inverted branches so nested else blocks render as elseif chains.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <array>
#include <functional>
#include <iterator>
#include <memory>
#include <set>
#include <span>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

class IfChainSimplifier : public Fission::ScopedRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        ForgetRendered();
        if (IsFunctionBody(stmts))
            RunToEnd(stmts);
        HoistSharedReturn(stmts);
        Simplify(
            stmts, IsChainLink(
                       stmts, m_enclosingStatement && m_enclosingStatement->nodeKind == ASTNodeKind::IfStatement
                                  ? static_cast<const IfStatementNode *>(m_enclosingStatement)
                                  : nullptr
                   )
        );
        if (IsFunctionBody(stmts))
            FlattenClosingElse(stmts);
        ChainOneSubject(stmts);
    }

    // the value a test compares with a plain one: `x.Kind` of `x.Kind == "Hit"`
    static std::shared_ptr<Expression> ComparedValue(const std::shared_ptr<Expression> &condition) {
        const auto *test = NodeAs<BinaryExpressionNode>(condition);
        if (!test || test->op != "==")
            return nullptr;
        auto plain = test->right;
        while (const auto *member = NodeAs<MemberExpressionNode>(plain))
            plain = member->table;
        return plain && (plain->nodeKind == ASTNodeKind::IdentifierExpression ||
                         (plain->nodeKind == ASTNodeKind::LiteralValue && !AsLiteral<TableLiteralNode>(plain)))
                   ? test->left
                   : nullptr;
    }

    // Guards in a row that return for one value or another of the same thing are an elseif chain in the source.
    void ChainOneSubject(std::vector<std::shared_ptr<Statement>> &stmts) {
        constexpr size_t kLongest = 128;
        const auto subjectOf = [&](size_t at) -> std::string {
            const auto *guard = NodeAs<IfStatementNode>(stmts[at]);
            const auto compared = guard && guard->thenBranch && !guard->thenBranch->body.empty() ? ComparedValue(guard->condition) : nullptr;
            const auto *returned = compared ? NodeAs<ReturnStatementNode>(guard->thenBranch->body.back()) : nullptr;
            return returned && !returned->returnValues.empty() ? Rendered(compared) : std::string{};
        };
        const auto open = [&](size_t at) { return !static_cast<const IfStatementNode &>(*stmts[at]).elseBranch; };
        bool joined = false;
        for (size_t first = 0; first + 1 < stmts.size();) {
            const std::string subject = subjectOf(first);
            size_t last = first;
            while (!subject.empty() && open(last) && last + 1 < stmts.size() && subjectOf(last + 1) == subject)
                ++last;
            if (last - first < kLongest)
                for (size_t at = last; at > first; --at) {
                    auto rest = Fission::MakeShared<BlockStatementNode>();
                    rest->body.push_back(std::move(stmts[at]));
                    static_cast<IfStatementNode &>(*stmts[at - 1]).elseBranch = rest;
                    joined = true;
                }
            first = last + 1;
        }
        if (joined)
            std::erase(stmts, nullptr);
    }

    // before child rewrites flatten an arm that now ends in an exit out of its chain
    void PrepareLoopStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        NestTailNegatedCompareGuards(stmts, m_tailScopeExpr);
    }

    // an arm of the statement closing the loop body also falls to the latch
    static void NestTailNegatedCompareGuards(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &tail) {
        // `if a then ...; exit end; rest` runs rest only when not a: once nesting lets the arm fall through, rest is its else
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch || branch->elseBranch || !branch->thenBranch || !AlwaysExits(branch->thenBranch->body) ||
                DeclaresTailRead(std::span(stmts).subspan(i + 1), tail))
                continue;
            NestTailNegatedCompareGuards(branch->thenBranch->body, nullptr);
            if (AlwaysExits(branch->thenBranch->body))
                continue;
            branch->elseBranch = Fission::MakeShared<BlockStatementNode>();
            branch->elseBranch->body.assign(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end());
            stmts.resize(i + 1);
            break;
        }
        // `if not (a < b) then continue else rest end` closing the body is `if a < b then rest end`
        if (const auto branch = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back());
            branch && branch->elseBranch && branch->thenBranch && branch->thenBranch->body.size() == 1 &&
            NodeCast<ContinueStatementNode>(branch->thenBranch->body.front()))
            if (const auto compare = NegatedCompare(branch->condition)) {
                branch->condition = compare;
                branch->thenBranch = branch->elseBranch;
                branch->elseBranch = nullptr;
            }
        if (const auto branch = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back())) {
            if (branch->thenBranch)
                NestTailNegatedCompareGuards(branch->thenBranch->body, nullptr);
            if (branch->elseBranch)
                NestTailNegatedCompareGuards(branch->elseBranch->body, nullptr);
        }
    }

    void RewriteLoopStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        WrapSkipGuards(stmts, m_tailScopeExpr);
        HoistCopiedLoopTail(stmts);
        ElseContinuedArms(stmts, m_tailScopeExpr);
        if (!m_loopRepeat)
            ContinueNestedTails(stmts);
        GuardClosingReturn(stmts);
        if (stmts.size() < 3 || (!NodeCast<AssignmentStatementNode>(stmts.back()) && !NodeCast<ExpressionStatementNode>(stmts.back())) ||
            DeclaresTailRead(std::span(stmts).last(1), m_tailScopeExpr))
            return;
        size_t first = stmts.size() - 1;
        while (first > 0) {
            const auto branch = NodeCast<IfStatementNode>(stmts[first - 1]);
            if (!branch || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.size() < 2 ||
                !NodeCast<ContinueStatementNode>(branch->thenBranch->body.back()))
                break;
            --first;
        }
        if (stmts.size() - first < 3)
            return;
        auto tail = Fission::MakeShared<BlockStatementNode>();
        tail->body.push_back(stmts.back());
        for (size_t i = stmts.size() - 1; i-- > first;) {
            auto branch = std::static_pointer_cast<IfStatementNode>(stmts[i]);
            branch->thenBranch->body.pop_back();
            branch->elseBranch = tail;
            tail = Fission::MakeShared<BlockStatementNode>();
            tail->body.push_back(branch);
        }
        auto chain = tail->body.front();
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(first), stmts.end());
        stmts.push_back(chain);
    }

    // `if c then ...; return else rest end` closing a loop body: the bare return leaves the loop, so it is a guard before rest
    void GuardClosingReturn(std::vector<std::shared_ptr<Statement>> &stmts) const {
        auto *const branch = stmts.empty() ? nullptr : NodeAs<IfStatementNode>(stmts.back());
        if (!branch || !branch->thenBranch || branch->thenBranch->body.empty() || !branch->elseBranch || branch->elseBranch->body.empty())
            return;
        const auto returned = NodeCast<ReturnStatementNode>(branch->thenBranch->body.back());
        auto &rest = branch->elseBranch->body;
        if (!returned || !returned->returnValues.empty() || NodeAs<IfStatementNode>(rest.front()) || AlwaysExits(rest) || !MayOpen(rest, {}))
            return;
        const auto moved = std::move(rest);
        branch->elseBranch.reset();
        stmts.insert(stmts.end(), moved.begin(), moved.end());
    }

    // in a body that falls to the latch, `if c then ...; continue end; rest` runs rest only when not c: the continue is the
    // end of the arm, and rest its else
    static void ElseContinuedArms(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &tail) {
        const auto continued = [](const std::shared_ptr<BlockStatementNode> &arm) {
            return arm && arm->body.size() >= 2 && NodeCast<ContinueStatementNode>(arm->body.back());
        };
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch || branch->elseBranch || !continued(branch->thenBranch) || DeclaresTailRead(std::span(stmts).subspan(i + 1), tail))
                continue;
            branch->thenBranch->body.pop_back();
            branch->elseBranch = Fission::MakeShared<BlockStatementNode>();
            branch->elseBranch->body.assign(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end());
            stmts.resize(i + 1);
            break;
        }
        const auto last = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back());
        if (!last)
            return;
        for (const auto &arm : {last->thenBranch, last->elseBranch}) {
            if (continued(arm))
                arm->body.pop_back();
            if (arm)
                ElseContinuedArms(arm->body, tail);
        }
    }

    // `if c then A else ...; if d then B else ... end end` closing a loop body nests once per test, as deep as the chain is
    // long; the same code is a run of `if c then A continue end` guards. A chain of one stays an if/else.
    static void ContinueNestedTails(std::vector<std::shared_ptr<Statement>> &stmts) {
        const auto nests = [](const std::shared_ptr<Statement> &statement) {
            const auto branch = NodeCast<IfStatementNode>(statement);
            if (!branch || !branch->thenBranch || branch->thenBranch->body.empty() || !branch->elseBranch || branch->elseBranch->body.size() < 2)
                return false;
            const auto inner = NodeCast<IfStatementNode>(branch->elseBranch->body.back());
            return inner && inner->elseBranch;
        };
        if (stmts.empty() || !nests(stmts.back()) || !nests(std::static_pointer_cast<IfStatementNode>(stmts.back())->elseBranch->body.back()))
            return;
        while (!stmts.empty() && nests(stmts.back())) {
            const auto branch = std::static_pointer_cast<IfStatementNode>(stmts.back());
            auto rest = std::move(branch->elseBranch->body);
            branch->elseBranch.reset();
            const auto &last = branch->thenBranch->body.back();
            if (!NodeCast<BreakStatementNode>(last) && !NodeCast<ContinueStatementNode>(last) && !NodeCast<ReturnStatementNode>(last))
                branch->thenBranch->body.push_back(Fission::MakeShared<ContinueStatementNode>());
            stmts.insert(stmts.end(), std::make_move_iterator(rest.begin()), std::make_move_iterator(rest.end()));
        }
    }

  private:
    friend class BranchShaper;

    // rendered text is only an equality key; the pinned key keeps a rewritten-away node's address from answering for
    // a new one, and every phase that edits the list drops its entries first
    std::unordered_map<const Statement *, std::pair<std::shared_ptr<Statement>, std::string>> m_rendered;

    void ForgetRendered() { m_rendered.clear(); }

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

    // whether the statements of an arm may stand in the block around it ahead of `after`: none of their locals is read there
    bool MayOpen(const std::vector<std::shared_ptr<Statement>> &arm, const std::span<const std::shared_ptr<Statement>> after) const {
        bool read = DeclaresTailRead(arm, m_tailScopeExpr);
        if (!after.empty())
            for (const auto &statement : arm)
                Fission::ForEachDeclaredName(statement, [&](const std::string &name) {
                    read = read || std::ranges::any_of(after, [&](const auto &later) { return DeclarationHoister::Mentions(later, name); });
                });
        return !read;
    }

    enum class SkipKind { Continue, Wrap, Free };

    // `if c then continue end` with nothing else in its arm
    static const IfStatementNode *SkipGuard(const std::shared_ptr<Statement> &statement) {
        const auto *guard = NodeAs<IfStatementNode>(statement);
        return guard && !guard->elseBranch && guard->thenBranch && guard->thenBranch->body.size() == 1 &&
                       NodeCast<ContinueStatementNode>(guard->thenBranch->body.front())
                   ? guard
                   : nullptr;
    }

    // An order test written plainly prints as continue; `not (a < b)` prints as a wrap. Both in one condition reads as continue.
    static void ProvenShape(const std::shared_ptr<Expression> &condition, bool &continues, bool &wraps) {
        const auto *binary = NodeAs<BinaryExpressionNode>(condition);
        if (binary && (binary->op == "and" || binary->op == "or")) {
            ProvenShape(binary->left, continues, wraps);
            ProvenShape(binary->right, continues, wraps);
        } else if (binary && Fission::Conditions::IsOrder(binary->op)) {
            continues = true;
        } else if (const auto *negation = NodeAs<UnaryExpressionNode>(condition); negation && negation->op == "not ") {
            const auto *compare = NodeAs<BinaryExpressionNode>(negation->operand);
            wraps = wraps || (compare && Fission::Conditions::IsOrder(compare->op));
        }
    }

    static SkipKind KindOf(const std::shared_ptr<Expression> &condition) {
        bool continues = false, wraps = false;
        ProvenShape(condition, continues, wraps);
        return continues ? SkipKind::Continue : wraps ? SkipKind::Wrap : SkipKind::Free;
    }

    // the guard at `at` takes everything after it as its arm; the list ends there
    static void WrapRest(std::vector<std::shared_ptr<Statement>> &stmts, size_t at) {
        auto *guard = NodeAs<IfStatementNode>(stmts[at]);
        guard->condition = Fission::Conditions::SpelledTest(Fission::Conditions::Inverted(guard->condition));
        guard->thenBranch->body.assign(stmts.begin() + static_cast<std::ptrdiff_t>(at + 1), stmts.end());
        stmts.resize(at + 1);
    }

    // Skip points in a list that falls to the loop latch, from the last run to the first. A run is contiguous skip points,
    // ending in the closing if of the list when that is already a wrap; its length decides how many free ones wrap.
    static void WrapSkipGuards(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &tail) {
        if (const auto last = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back()))
            for (const auto &arm : {last->thenBranch, last->elseBranch})
                if (arm)
                    WrapSkipGuards(arm->body, nullptr);
        const auto closing = [&](size_t at) {
            const auto *guard = NodeAs<IfStatementNode>(stmts[at]);
            return at + 1 == stmts.size() && !SkipGuard(stmts[at]) && guard && !guard->elseBranch && guard->thenBranch && !guard->thenBranch->body.empty();
        };
        std::vector<std::pair<size_t, size_t>> runs;
        for (size_t at = 0; at < stmts.size(); ++at) {
            if (!SkipGuard(stmts[at]) && !closing(at))
                continue;
            size_t end = at;
            while (end + 1 < stmts.size() && (SkipGuard(stmts[end + 1]) || closing(end + 1)))
                ++end;
            runs.emplace_back(at, end);
            at = end;
        }
        for (size_t run = runs.size(); run-- > 0;) {
            const auto [first, finish] = runs[run];
            const size_t count = finish - first + 1;
            bool blocked = false;
            for (size_t at = finish + 1; at-- > first;) {
                if (closing(at))
                    continue;
                if (at + 1 == stmts.size()) {
                    blocked = true;
                    continue;
                }
                const auto kind = KindOf(SkipGuard(stmts[at])->condition);
                if (kind == SkipKind::Continue) {
                    blocked = true;
                    continue;
                }
                if ((kind == SkipKind::Wrap || (!blocked && (count <= 3 || at == finish))) && !DeclaresTailRead(std::span(stmts).subspan(at + 1), tail))
                    WrapRest(stmts, at);
            }
        }
    }

    // A false jump of `<`/`<=` to the latch prints as `if not (a < b) then continue end`; the source wrote `if a < b then ... end`
    // around the rest of the body, since a continue guard would test `a >= b` with its own jump.
    // equality has no NaN gap, so `a ~= b` and `not (a == b)` invert to `a == b` exactly
    static std::shared_ptr<Expression> NegatedCompare(const std::shared_ptr<Expression> &condition) {
        const auto negation = NodeCast<UnaryExpressionNode>(condition);
        const auto compare = negation && negation->op == "not " ? NodeCast<BinaryExpressionNode>(negation->operand) : nullptr;
        if (compare && (compare->op == "<" || compare->op == "<=" || compare->op == ">" || compare->op == ">=" || compare->op == "==" || compare->op == "~="))
            return compare;
        if (const auto bare = NodeCast<BinaryExpressionNode>(condition); bare && bare->op == "~=")
            return Fission::Conditions::Inverted(condition);
        return nullptr;
    }

    // whether a local declared at the top level of `stmts` is read by `tail`, the expression after a loop body
    static bool DeclaresTailRead(std::span<const std::shared_ptr<Statement>> stmts, const std::shared_ptr<Expression> &tail) {
        bool read = false;
        if (tail)
            for (const auto &stmt : stmts)
                Fission::ForEachDeclaredName(stmt, [&](const std::string &name) { read = read || DeclarationHoister::ExpressionMentions(tail, name); });
        return read;
    }

    // whether `block`, or an arm of an `if` in it, declares a name `code` mentions
    static bool DeclaresNameOf(std::span<const std::shared_ptr<Statement>> block, std::span<const std::shared_ptr<Statement>> code) {
        return std::ranges::any_of(block, [&](const std::shared_ptr<Statement> &stmt) {
            bool declares = false;
            Fission::ForEachDeclaredName(stmt, [&](const std::string &name) {
                declares = declares || std::ranges::any_of(code, [&](const auto &reader) { return DeclarationHoister::Mentions(reader, name); });
            });
            const auto *branch = NodeAs<IfStatementNode>(stmt);
            return declares || (branch && ((branch->thenBranch && DeclaresNameOf(branch->thenBranch->body, code)) ||
                                           (branch->elseBranch && DeclaresNameOf(branch->elseBranch->body, code))));
        });
    }

    // the chain closing a loop body whose arms end in copies of one tail the lifter duplicated: the source ran it once after the chain,
    // and an arm without it skipped it with `continue`
    void HoistCopiedLoopTail(std::vector<std::shared_ptr<Statement>> &stmts) {
        // `if c then break end` closing a repeat body tests the `until` the arms fall to: `until c or d`
        const auto breakGuard = [](const std::shared_ptr<Statement> &statement) {
            const auto guard = NodeCast<IfStatementNode>(statement);
            return guard && guard->condition && !guard->elseBranch && guard->thenBranch && guard->thenBranch->body.size() == 1 &&
                   NodeCast<BreakStatementNode>(guard->thenBranch->body.front());
        };
        size_t at = stmts.size();
        while (m_loopRepeat && m_loopRepeat->condition && at > 1 && breakGuard(stmts[at - 1]))
            --at;
        const auto chain = at == 0 ? nullptr : NodeCast<IfStatementNode>(stmts[at - 1]);
        if (!chain || (at != stmts.size() && Continues(std::span(stmts).first(at))))
            return;
        std::vector<std::shared_ptr<BlockStatementNode>> arms;
        for (auto branch = chain;;) {
            if (!branch->thenBranch || !branch->elseBranch || branch->elseBranch->body.empty())
                return;
            arms.push_back(branch->thenBranch);
            const auto next = branch->elseBranch->body.size() == 1 ? NodeCast<IfStatementNode>(branch->elseBranch->body.front()) : nullptr;
            if (!next) {
                arms.push_back(branch->elseBranch);
                break;
            }
            branch = next;
        }
        const auto copies = [&](const std::shared_ptr<Statement> &lhs, const std::shared_ptr<Statement> &rhs) {
            return lhs && rhs && lhs->originPc >= 0 && lhs->originPc == rhs->originPc && lhs->nodeKind == rhs->nodeKind &&
                   (NodeCast<AssignmentStatementNode>(lhs) || NodeCast<ExpressionStatementNode>(lhs) || NodeCast<CompoundBinaryExpressionNode>(lhs) ||
                    NodeCast<VariableDeclarationNode>(lhs)) &&
                   Rendered(lhs) == Rendered(rhs);
        };
        std::vector<size_t> holding;
        size_t length = 0;
        for (size_t i = 0; i < arms.size() && holding.empty(); ++i)
            for (size_t j = i + 1; j < arms.size(); ++j)
                if (!arms[i]->body.empty() && !arms[j]->body.empty() && copies(arms[i]->body.back(), arms[j]->body.back())) {
                    holding = {i};
                    break;
                }
        if (holding.empty())
            return;
        const auto &reference = arms[holding.front()]->body;
        for (size_t j = holding.front() + 1; j < arms.size(); ++j)
            if (!arms[j]->body.empty() && copies(reference.back(), arms[j]->body.back()))
                holding.push_back(j);
        for (length = 1;; ++length) {
            bool extends = length < reference.size();
            for (const size_t at : holding)
                extends = extends && length < arms[at]->body.size() &&
                          copies(reference[reference.size() - 1 - length], arms[at]->body[arms[at]->body.size() - 1 - length]);
            if (!extends)
                break;
        }
        const auto exits = [](const std::vector<std::shared_ptr<Statement>> &body) {
            return !body.empty() && (NodeCast<BreakStatementNode>(body.back()) || AlwaysExits(body));
        };
        std::vector<std::shared_ptr<Statement>> tail(reference.end() - static_cast<std::ptrdiff_t>(length), reference.end());
        if (DeclaresTailRead(tail, m_tailScopeExpr) || std::ranges::any_of(holding, [&](const size_t arm) {
                return DeclaresNameOf(std::span(std::as_const(arms[arm]->body)).first(arms[arm]->body.size() - length), tail);
            }))
            return;
        for (size_t guard = stmts.size(); guard-- > at;)
            m_tailScopeExpr = m_loopRepeat->condition =
                JoinCondition("or", NodeCast<IfStatementNode>(stmts[guard])->condition, m_loopRepeat->condition);
        stmts.resize(at);
        for (size_t at = 0; at < arms.size(); ++at) {
            auto &body = arms[at]->body;
            if (std::ranges::contains(holding, at))
                body.resize(body.size() - length);
            else if (!exits(body))
                body.push_back(Fission::MakeShared<ContinueStatementNode>());
        }
        stmts.insert(stmts.end(), tail.begin(), tail.end());
        ForgetRendered();
    }

    static bool Continues(std::span<const std::shared_ptr<Statement>> body) {
        return std::ranges::any_of(body, [](const std::shared_ptr<Statement> &statement) {
            if (NodeCast<ContinueStatementNode>(statement))
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(statement))
                return (branch->thenBranch && Continues(branch->thenBranch->body)) || (branch->elseBranch && Continues(branch->elseBranch->body));
            const auto block = NodeCast<BlockStatementNode>(statement);
            return block && Continues(block->body);
        });
    }

    static bool AlwaysExits(const std::vector<std::shared_ptr<Statement>> &body) {
        if (body.empty())
            return false;
        if (NodeCast<ReturnStatementNode>(body.back()) || NodeCast<ContinueStatementNode>(body.back()))
            return true;
        const auto branch = NodeCast<IfStatementNode>(body.back());
        return branch && branch->thenBranch && branch->elseBranch && AlwaysExits(branch->thenBranch->body) && AlwaysExits(branch->elseBranch->body);
    }

    // `if c then return a else return b end` closing a function reads as a guard: `if c then return a end; return b`
    void FlattenClosingElse(std::vector<std::shared_ptr<Statement>> &stmts) {
        ForgetRendered();
        const auto returnsValue = [](const std::shared_ptr<BlockStatementNode> &arm) {
            const auto ret = arm && !arm->body.empty() ? NodeCast<ReturnStatementNode>(arm->body.back()) : nullptr;
            return ret && !ret->returnValues.empty();
        };
        // every arm returns, so a final `else` doing work is the function's own tail
        for (auto tail = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back()); tail;
             tail = NodeCast<IfStatementNode>(stmts.back())) {
            // a bare `return` closing an arm is the compiler's copy of the function's end, not a guard
            auto arm = tail;
            while (returnsValue(arm->thenBranch) && arm->elseBranch && arm->elseBranch->body.size() == 1)
                if (const auto next = NodeCast<IfStatementNode>(arm->elseBranch->body.front()))
                    arm = next;
                else
                    break;
            if (!returnsValue(arm->thenBranch) || !returnsValue(arm->elseBranch) || arm->elseBranch->body.size() < 2)
                break;
            auto rest = std::move(arm->elseBranch->body);
            arm->elseBranch.reset();
            stmts.insert(stmts.end(), rest.begin(), rest.end());
        }
        if (const auto tail = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back());
            tail && returnsValue(tail->thenBranch) && returnsValue(tail->elseBranch)) {
            auto rest = std::move(tail->elseBranch->body);
            tail->elseBranch.reset();
            stmts.insert(stmts.end(), rest.begin(), rest.end());
        }
        ChainValueDispatch(stmts);
    }

    // Two or more guards that each return a different value, then a final return, dispatch on a value: an elseif chain.
    void ChainValueDispatch(std::vector<std::shared_ptr<Statement>> &stmts) {
        ForgetRendered();
        const auto valueReturn = [](const std::shared_ptr<Statement> &stmt) {
            const auto ret = NodeCast<ReturnStatementNode>(stmt);
            return ret && !ret->returnValues.empty() ? ret : nullptr;
        };
        if (stmts.empty() || !valueReturn(stmts.back()))
            return;
        const auto returnGuard = [&](size_t at) {
            const auto guard = NodeCast<IfStatementNode>(stmts[at]);
            return guard && !guard->elseBranch && guard->thenBranch && guard->thenBranch->body.size() == 1 && valueReturn(guard->thenBranch->body.front())
                       ? guard
                       : nullptr;
        };
        // rendering a return renders every closure it holds; only a block with two guards can chain
        if (stmts.size() < 3 || !returnGuard(stmts.size() - 2) || !returnGuard(stmts.size() - 3))
            return;
        std::set<std::string> values{Rendered(stmts.back())};
        size_t first = stmts.size() - 1;
        while (first > 0) {
            const auto guard = returnGuard(first - 1);
            if (!guard || !values.insert(Rendered(guard->thenBranch->body.front())).second)
                break;
            --first;
        }
        if (stmts.size() - 1 - first < 2)
            return;
        auto tail = Fission::MakeShared<BlockStatementNode>();
        tail->body.push_back(stmts.back());
        for (size_t i = stmts.size() - 1; i-- > first;) {
            const auto guard = std::static_pointer_cast<IfStatementNode>(stmts[i]);
            guard->elseBranch = tail;
            tail = Fission::MakeShared<BlockStatementNode>();
            tail->body.push_back(guard);
        }
        stmts.resize(first);
        stmts.push_back(tail->body.front());
    }

    static bool NamesOneLocal(const std::shared_ptr<Statement> &statement) {
        const auto *returned = NodeAs<ReturnStatementNode>(statement);
        return returned && returned->valueRegister >= 0 && returned->returnValues.size() == 1 &&
               NodeCast<IdentifierExpressionNode>(returned->returnValues.front());
    }

    // whether the arm's return is the one the code runs on into: the compiler copies nothing but a lone RETURN to where a jump led to it
    static bool SameReturn(const std::shared_ptr<Statement> &own, const std::shared_ptr<Statement> &shared) {
        const auto *returned = NodeAs<ReturnStatementNode>(own);
        return returned && ((NamesOneLocal(own) && !returned->ownLine) || own->originPc < 0 || shared->originPc < 0 || own->originPc == shared->originPc);
    }

    static std::shared_ptr<IfStatementNode> ClosingIfElse(const std::shared_ptr<BlockStatementNode> &arm) {
        const auto closing = arm && !arm->body.empty() ? NodeCast<IfStatementNode>(arm->body.back()) : nullptr;
        return closing && closing->elseBranch ? closing : nullptr;
    }

    // the return the first arm of the if/else ends in
    static std::shared_ptr<Statement> FirstArmReturn(std::shared_ptr<IfStatementNode> branch) {
        while (const auto nested = ClosingIfElse(branch->thenBranch))
            branch = nested;
        return branch->thenBranch && !branch->thenBranch->body.empty() && NodeCast<ReturnStatementNode>(branch->thenBranch->body.back())
                   ? branch->thenBranch->body.back()
                   : nullptr;
    }

    // whether every arm of the if/else does something ahead of what it ends in
    static bool EveryArmWorks(const IfStatementNode &branch) {
        return std::ranges::all_of(std::array{branch.thenBranch, branch.elseBranch}, [](const std::shared_ptr<BlockStatementNode> &arm) {
            const auto nested = ClosingIfElse(arm);
            return nested ? EveryArmWorks(*nested) : arm && arm->body.size() > 1;
        });
    }

    // Luau copies the return that follows an if chain into each arm, so the chain arrives as guards that return.
    // Where a block continues into `return R`, `if c then A; return R end; rest` is `if c then A else rest end`.
    // A lone `if c then return R end` guard clause is left alone unless an arm with work shows the split.
    void HoistSharedReturn(std::vector<std::shared_ptr<Statement>> &stmts) {
        if (stmts.size() < 2)
            return;
        std::shared_ptr<Statement> hoisted = stmts.back();
        std::vector<std::shared_ptr<Statement>> body(stmts.begin(), stmts.end() - 1);
        bool closes = false;
        if (const auto last = NodeCast<IfStatementNode>(stmts.back())) {
            // an if/else closing the block returns the same value on every path
            hoisted = FirstArmReturn(last);
            if (!hoisted)
                return;
            const std::string hoistedText = Rendered(hoisted);
            if (!ReturnsOnEveryPath(last, hoistedText))
                return;
            body = stmts;
            // the compiler copies `return local` into the arms of the one if/else ahead of it; an arm with nothing else was a guard
            closes = EveryArmWorks(*last) && NamesOneLocal(hoisted) && !NodeAs<ReturnStatementNode>(hoisted)->ownLine;
        } else if (!NodeCast<ReturnStatementNode>(hoisted)) {
            return;
        }
        // a bare `if c then ...; return end` is the usual guard clause and stays one
        if (std::static_pointer_cast<ReturnStatementNode>(hoisted)->returnValues.empty())
            return;
        const auto workingGuard = [](const std::shared_ptr<Statement> &stmt) {
            const auto guard = NodeCast<IfStatementNode>(stmt);
            return guard && !guard->elseBranch && guard->thenBranch && guard->thenBranch->body.size() > 1 &&
                           NodeCast<ReturnStatementNode>(guard->thenBranch->body.back())
                       ? guard
                       : nullptr;
        };
        // rendering a return renders every closure it holds, so look for a candidate arm first
        if (!closes && std::ranges::none_of(body, [&](const std::shared_ptr<Statement> &stmt) { return workingGuard(stmt) != nullptr; }))
            return;
        const std::string returned = Rendered(hoisted);
        const auto split = closes || std::ranges::any_of(body, [&](const std::shared_ptr<Statement> &stmt) {
                               const auto guard = workingGuard(stmt);
                               return guard && SameReturn(guard->thenBranch->body.back(), hoisted) && Rendered(guard->thenBranch->body.back()) == returned;
                           });
        // statements from the first if on may move into an arm, scoping their locals to it; the hoisted return may not read one
        const auto moved =
            std::ranges::find_if(body, [](const std::shared_ptr<Statement> &stmt) { return NodeCast<IfStatementNode>(stmt) != nullptr; });
        if (!split || DeclaresNameOf({moved, body.end()}, {&hoisted, 1}))
            return;
        FoldIntoReturn(body, hoisted, returned);
        body.push_back(hoisted);
        stmts = std::move(body);
    }

    // whether some path through the list runs on to the end of the function, and all others leave
    static bool ReachesEnd(const std::vector<std::shared_ptr<Statement>> &body) {
        if (body.empty())
            return false;
        if (const auto *returned = NodeAs<ReturnStatementNode>(body.back()))
            return returned->reachesEnd.value_or(false);
        const auto *branch = NodeAs<IfStatementNode>(body.back());
        if (!branch || !branch->thenBranch || !branch->elseBranch)
            return false;
        const auto &then = branch->thenBranch->body, &otherwise = branch->elseBranch->body;
        return (ReachesEnd(then) && (ReachesEnd(otherwise) || AlwaysExits(otherwise))) || (ReachesEnd(otherwise) && AlwaysExits(then));
    }

    static bool IsEnd(const std::vector<std::shared_ptr<Statement>> &body) {
        const auto *returned = body.size() == 1 ? NodeAs<ReturnStatementNode>(body.front()) : nullptr;
        return returned && returned->isEnd;
    }

    // `if c then ...; <end> end; rest` closing a function is `if c then ... else rest end`
    void RunToEnd(std::vector<std::shared_ptr<Statement>> &stmts) {
        if ((stmts.size() > 1 || IsEnd(stmts)) && NodeAs<ReturnStatementNode>(stmts.back()) && ReachesEnd(stmts))
            stmts.pop_back();
        for (size_t i = 0; i < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch || !branch->thenBranch)
                continue;
            if (i + 1 != stmts.size()) {
                const auto runsOn = [](const IfStatementNode &link) {
                    const auto &arm = link.thenBranch->body;
                    return ReachesEnd(arm) && (arm.size() != 1 || !NodeAs<ReturnStatementNode>(arm.front()) || IsEnd(arm));
                };
                // the rest is the else of a chain whose every arm runs on past it
                auto link = branch;
                while (runsOn(*link) && link->elseBranch && link->elseBranch->body.size() == 1) {
                    const auto next = NodeCast<IfStatementNode>(link->elseBranch->body.front());
                    if (!next || !next->thenBranch)
                        break;
                    link = next;
                }
                if (link->elseBranch || !runsOn(*link))
                    continue;
                link->elseBranch = Fission::MakeShared<BlockStatementNode>();
                link->elseBranch->body.assign(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end());
                stmts.resize(i + 1);
            }
            for (const auto &arm : {branch->thenBranch, branch->elseBranch})
                if (arm) {
                    RunToEnd(arm->body);
                    Simplify(arm->body, IsChainLink(arm->body, branch.get()));
                }
        }
    }

    bool ReturnsOnEveryPath(const std::shared_ptr<IfStatementNode> &branch, const std::string &returned) {
        const auto arm = [&](const std::shared_ptr<BlockStatementNode> &block) {
            if (!block || block->body.empty())
                return false;
            if (const auto nested = NodeCast<IfStatementNode>(block->body.back()); nested && nested->elseBranch)
                return ReturnsOnEveryPath(nested, returned);
            return NodeCast<ReturnStatementNode>(block->body.back()) && Rendered(block->body.back()) == returned;
        };
        return branch->elseBranch && arm(branch->thenBranch) && arm(branch->elseBranch);
    }

    void FoldIntoReturn(std::vector<std::shared_ptr<Statement>> &block, const std::shared_ptr<Statement> &hoisted, const std::string &returned) {
        if (!block.empty() && SameReturn(block.back(), hoisted) && Rendered(block.back()) == returned)
            block.pop_back();
        for (size_t k = 0; k < block.size(); ++k) {
            const auto branch = NodeCast<IfStatementNode>(block[k]);
            if (!branch || !branch->thenBranch)
                continue;
            // a closing if flows into the return from both arms
            if (k + 1 != block.size()) {
                if (branch->elseBranch || branch->thenBranch->body.empty() || !SameReturn(branch->thenBranch->body.back(), hoisted) ||
                    Rendered(branch->thenBranch->body.back()) != returned)
                    continue;
                auto rest = Fission::MakeShared<BlockStatementNode>();
                rest->body.assign(block.begin() + static_cast<std::ptrdiff_t>(k + 1), block.end());
                block.resize(k + 1);
                branch->elseBranch = rest;
            }
            for (const auto &arm : {branch->thenBranch, branch->elseBranch})
                if (arm) {
                    FoldIntoReturn(arm->body, hoisted, returned);
                    Simplify(arm->body, IsChainLink(arm->body, branch.get()));
                }
            return;
        }
    }

    // whether the list is one `if`, an arm of `around` beside another: it prints as an `elseif`
    static bool IsChainLink(const std::vector<std::shared_ptr<Statement>> &stmts, const IfStatementNode *around) {
        if (!around || !around->thenBranch || !around->elseBranch || stmts.size() != 1 || !NodeAs<IfStatementNode>(stmts.front()))
            return false;
        const auto &then = around->thenBranch->body, &otherwise = around->elseBranch->body;
        return (&then == &stmts && !otherwise.empty()) || (&otherwise == &stmts && !then.empty());
    }

    // whether an else that leads with an `if` is an elseif of the returning arm ahead of it. A pass of a loop tests for one reason to
    // return after another; only a chain that ends in an else is one there
    bool GoesOnChain(const std::vector<std::shared_ptr<Statement>> &otherwise) const {
        auto next = NodeCast<IfStatementNode>(otherwise.front());
        if (!next || otherwise.size() != 1)
            return false;
        if (!IsLoopStatement(m_enclosingStatement))
            return true;
        while (next->elseBranch && next->elseBranch->body.size() == 1 && NodeCast<IfStatementNode>(next->elseBranch->body.front()))
            next = NodeCast<IfStatementNode>(next->elseBranch->body.front());
        return next->elseBranch != nullptr;
    }

    // whether the else of an arm that returns a value is the code after the `if`
    bool OpensRest(const BlockStatementNode &arm, const BlockStatementNode &otherwise) const {
        const auto &last = otherwise.body.back();
        if (GoesOnChain(otherwise.body) || NodeCast<BreakStatementNode>(last) || NodeCast<ContinueStatementNode>(last))
            return false;
        // two arms a pass of a loop can go on from are arms of one choice; two lone returns may be one expression
        const auto returned = NodeCast<ReturnStatementNode>(last);
        return !returned ||
               (!returned->returnValues.empty() && arm.body.size() + otherwise.body.size() > 2 && !Continues(arm.body) && !Continues(otherwise.body));
    }

    // `link`: the one `if` keeps its else, which goes on the chain
    void Simplify(std::vector<std::shared_ptr<Statement>> &stmts, bool link = false) {
        ForgetRendered();
        // a lone `break` the test itself jumps to had no `else` to stand on a chain with, unless its test is one turned round
        if (const auto *branch = link ? NodeAs<IfStatementNode>(stmts.front()) : nullptr;
            branch && !branch->bArmJumped && !Negated(branch->condition) && branch->thenBranch && branch->thenBranch->body.size() == 1 && branch->elseBranch &&
            !branch->elseBranch->body.empty() && NodeAs<BreakStatementNode>(branch->thenBranch->body.front()))
            link = false;
        // `if c then ...; continue else B end` is `if c then ...; continue end; B`; B's locals would outlive it unless nothing follows
        for (size_t i = 0; i < stmts.size() && !link; ++i) {
            auto *const branch = NodeAs<IfStatementNode>(stmts[i]);
            if (!branch || !branch->thenBranch || branch->thenBranch->body.empty() || !branch->elseBranch || branch->elseBranch->body.empty())
                continue;
            const auto &exit = branch->thenBranch->body.back();
            // a returning guard compiles the same with or without the else; an else leading with an `if` is an elseif chain
            const auto returned = NodeCast<ReturnStatementNode>(exit);
            const auto &last = branch->elseBranch->body.back();
            const bool returns =
                returned && !returned->returnValues.empty() && !branch->bFallthroughInElse && OpensRest(*branch->thenBranch, *branch->elseBranch);
            if (!NodeCast<ContinueStatementNode>(exit) && !NodeCast<BreakStatementNode>(exit) && !returns)
                continue;
            // of two arms that leave, the one the test falls into is the guard
            if (branch->bFallthroughInElse && (AlwaysExits(branch->elseBranch->body) || NodeCast<BreakStatementNode>(last)))
                continue;
            // a lone `break`/`continue` without an else compiles to the test's own jump; this one had a jump of its own
            if (branch->bArmJumped && branch->thenBranch->body.size() == 1 && !returned)
                continue;
            const bool declares = std::ranges::any_of(branch->elseBranch->body, [](const std::shared_ptr<Statement> &stmt) {
                const auto fn = NodeCast<FunctionDeclarationNode>(stmt);
                return NodeCast<VariableDeclarationNode>(stmt) || (fn && fn->bIsLocalDeclaration);
            });
            if ((declares && i + 1 != stmts.size()) || !MayOpen(branch->elseBranch->body, std::span(stmts).subspan(i + 1)))
                continue;
            auto rest = std::move(branch->elseBranch->body);
            branch->elseBranch.reset();
            stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), std::make_move_iterator(rest.begin()), std::make_move_iterator(rest.end()));
        }
        for (size_t index = 0; index < stmts.size(); ++index) {
            auto *const ifS = NodeAs<IfStatementNode>(stmts[index]);
            if (!ifS)
                continue;
            // an empty arm ahead of an `elseif` is the source's own: flipping it nests the chain one level deeper
            if (!ifS->bEmptyThen && ifS->thenBranch && ifS->thenBranch->body.empty() && ifS->elseBranch && !ifS->elseBranch->body.empty() &&
                !(ifS->elseBranch->body.size() == 1 && NodeAs<IfStatementNode>(ifS->elseBranch->body.front()))) {
                ifS->condition = Fission::Conditions::Inverted(ifS->condition);
                std::swap(ifS->thenBranch, ifS->elseBranch);
            }
            if (ifS->elseBranch && ifS->elseBranch->body.empty())
                ifS->elseBranch.reset();
            if (!ifS->thenBranch || ifS->thenBranch->body.empty() || !ifS->elseBranch || ifS->elseBranch->body.empty())
                continue;
            const bool lifterOrder = ifS->bFallthroughInElse;
            if (lifterOrder) {
                ifS->condition = Fission::Conditions::Inverted(ifS->condition);
                std::swap(ifS->thenBranch, ifS->elseBranch);
                ifS->bFallthroughInElse = false;
                // the test falls into an arm that leaves: the source is the guard `if c then ...; return end` and the rest after it
                const auto &exit = ifS->thenBranch->body.back();
                const auto returned = NodeCast<ReturnStatementNode>(exit);
                const bool leaves = NodeCast<BreakStatementNode>(exit) || NodeCast<ContinueStatementNode>(exit) ||
                                    (returned && !returned->returnValues.empty() && OpensRest(*ifS->thenBranch, *ifS->elseBranch));
                bool declares = false;
                for (const auto &inner : ifS->elseBranch->body)
                    Fission::ForEachDeclaredName(inner, [&](const std::string &) { declares = true; });
                if (leaves && !link && (!declares || index + 1 == stmts.size()) && MayOpen(ifS->elseBranch->body, {})) {
                    auto rest = std::move(ifS->elseBranch->body);
                    ifS->elseBranch.reset();
                    stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index + 1), std::make_move_iterator(rest.begin()), std::make_move_iterator(rest.end()));
                    continue;
                }
            }

            const bool condNegated = Negated(ifS->condition);
            const bool thenLeadsWithIf = NodeCast<IfStatementNode>(ifS->thenBranch->body.front()) != nullptr;
            const bool elseLeadsWithIf = NodeCast<IfStatementNode>(ifS->elseBranch->body.front()) != nullptr;
            // a relational test cannot invert, so it arrives as `not (a < b)` with the arms swapped
            const auto negated = Fission::Conditions::NotOperand(ifS->condition);
            const bool group = Fission::Conditions::AsLogical(negated, "and") || Fission::Conditions::AsLogical(negated, "or");
            if ((condNegated && thenLeadsWithIf && !elseLeadsWithIf) || (!lifterOrder && negated && !group && !elseLeadsWithIf)) {
                ifS->condition = Fission::Conditions::Inverted(ifS->condition);
                std::swap(ifS->thenBranch, ifS->elseBranch);
            }
            while (ifS->elseBranch && ifS->elseBranch->body.size() == 1) {
                auto inner = NodeCast<IfStatementNode>(ifS->elseBranch->body.front());
                if (!inner || !OneBody(ifS->thenBranch, inner->thenBranch))
                    break;
                ifS->condition = JoinCondition("or", ifS->condition, inner->condition);
                ifS->elseBranch = inner->elseBranch;
            }
            // `if a then if b then X else Y end else Y end` runs Y unless both hold
            while (ifS->thenBranch && ifS->thenBranch->body.size() == 1 && ifS->elseBranch && !ConstantTest(ifS->condition)) {
                auto inner = NodeCast<IfStatementNode>(ifS->thenBranch->body.front());
                if (!inner || !inner->elseBranch || ConstantTest(inner->condition) || !OneBody(ifS->elseBranch, inner->elseBranch))
                    break;
                ifS->condition = JoinCondition("and", ifS->condition, inner->condition);
                ifS->thenBranch = inner->thenBranch;
            }
        }
        ForgetRendered();
        for (size_t i = 0; i + 1 < stmts.size();) {
            auto *const first = NodeAs<IfStatementNode>(stmts[i]);
            auto *const next = NodeAs<IfStatementNode>(stmts[i + 1]);
            if (first && next && !first->elseBranch && first->thenBranch && first->thenBranch->body.size() == 1 &&
                NodeCast<ReturnStatementNode>(first->thenBranch->body.front()) && MayHaveEffects(first->condition) &&
                MayHaveEffects(next->condition)) {
                if (OneBody(first->thenBranch, next->thenBranch)) {
                    first->condition = JoinCondition("or", first->condition, next->condition);
                    first->elseBranch = next->elseBranch;
                    stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1));
                    continue;
                }
                if (OneBody(first->thenBranch, next->elseBranch)) {
                    first->condition = JoinCondition("or", first->condition, Fission::Conditions::Inverted(next->condition));
                    first->elseBranch = next->thenBranch;
                    stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1));
                    continue;
                }
                // `if a then return X end; if b then U end; return X`, U leaving: X runs unless `b` alone holds
                if (!next->elseBranch && next->thenBranch && AlwaysExits(next->thenBranch->body) && i + 3 == stmts.size() &&
                    !Apart(first->thenBranch->body.front(), stmts[i + 2]) && SameStatement(first->thenBranch->body.front(), stmts[i + 2]) && MayOpen(next->thenBranch->body, {})) {
                    first->condition = JoinCondition("or", first->condition, Fission::Conditions::Inverted(next->condition));
                    auto taken = std::move(next->thenBranch->body);
                    stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end());
                    stmts.insert(stmts.end(), std::make_move_iterator(taken.begin()), std::make_move_iterator(taken.end()));
                    continue;
                }
            }
            ++i;
        }
    }

    static bool Negated(const std::shared_ptr<Expression> &condition) {
        const auto *unary = NodeAs<UnaryExpressionNode>(condition);
        const auto *binary = NodeAs<BinaryExpressionNode>(condition);
        return (unary && unary->op == "not ") || (binary && binary->op == "~=");
    }

    // a literal test, possibly negated, is constant folding's to settle
    static bool SamePureLocalRead(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) {
        const auto left = NodeCast<IdentifierExpressionNode>(a);
        const auto right = NodeCast<IdentifierExpressionNode>(b);
        return left && right && left->identifier && right->identifier && !left->identifier->bIsGlobal && !right->identifier->bIsGlobal &&
               left->identifier->name == right->identifier->name;
    }

    static std::shared_ptr<Expression> JoinCondition(const char *op, const std::shared_ptr<Expression> &left, const std::shared_ptr<Expression> &right) {
        // `x and x` / `x or x` over a local read is one test: nothing between the reads can change its value.
        if (SamePureLocalRead(left, right))
            return left;
        return Fission::MakeShared<BinaryExpressionNode>(op, left, right);
    }

    static bool ConstantTest(std::shared_ptr<Expression> condition) {
        for (auto negated = NodeCast<UnaryExpressionNode>(condition); negated && negated->op == "not "; negated = NodeCast<UnaryExpressionNode>(condition))
            condition = negated->operand;
        return !condition || condition->nodeKind == ASTNodeKind::LiteralValue;
    }

    static bool MayHaveEffects(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        switch (expression->nodeKind) {
        case ASTNodeKind::CallExpression:
        case ASTNodeKind::MethodCallExpression:
        case ASTNodeKind::MemberExpression:
        case ASTNodeKind::IndexExpression:
            return true;
        case ASTNodeKind::IdentifierExpression:
        case ASTNodeKind::LiteralValue:
            return false;
        default: {
            bool effect = false;
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                if (!effect)
                    effect = MayHaveEffects(child);
            });
            return effect;
        }
        }
    }

    // whether the two are different instructions, written twice or copied as unrolling a loop does; one body two tests lead to is the
    // same instructions at both
    static bool Apart(const std::shared_ptr<Statement> &lhs, const std::shared_ptr<Statement> &rhs) {
        return lhs && rhs && lhs->originPc >= 0 && rhs->originPc >= 0 && lhs->originPc != rhs->originPc;
    }

    bool OneBody(const std::shared_ptr<BlockStatementNode> &lhs, const std::shared_ptr<BlockStatementNode> &rhs) {
        return lhs && rhs && (lhs->body.empty() || rhs->body.empty() || !Apart(lhs->body.front(), rhs->body.front())) && SameBody(lhs, rhs);
    }

    bool SameBody(const std::shared_ptr<BlockStatementNode> &lhs, const std::shared_ptr<BlockStatementNode> &rhs) {
        if (!lhs || !rhs || lhs->body.empty() || lhs->body.size() != rhs->body.size())
            return false;
        // rendering a chain arm renders everything nested in it; differing statement kinds settle most pairs first
        for (size_t i = 0; i < lhs->body.size(); ++i)
            if (!lhs->body[i] || !rhs->body[i] || lhs->body[i]->nodeKind != rhs->body[i]->nodeKind)
                return false;
        for (size_t i = 0; i < lhs->body.size(); ++i)
            if (!SameStatement(lhs->body[i], rhs->body[i]))
                return false;
        return true;
    }

    // an if renders from its condition and arms alone, so a differing condition settles it before either nested arm renders
    bool SameStatement(const std::shared_ptr<Statement> &lhs, const std::shared_ptr<Statement> &rhs) {
        if (lhs == rhs)
            return true;
        const auto left = NodeCast<IfStatementNode>(lhs), right = NodeCast<IfStatementNode>(rhs);
        if (!left || !right || !left->thenBranch || !right->thenBranch)
            return Rendered(lhs) == Rendered(rhs);
        // an absent and an empty arm both render as nothing
        const auto sameArm = [&](const std::shared_ptr<BlockStatementNode> &a, const std::shared_ptr<BlockStatementNode> &b) {
            const bool emptyA = !a || a->body.empty(), emptyB = !b || b->body.empty();
            if (emptyA || emptyB)
                return emptyA == emptyB;
            return SameBody(a, b);
        };
        if (!left->condition || !right->condition) {
            if (left->condition != right->condition)
                return false;
        } else if (Rendered(left->condition) != Rendered(right->condition)) {
            return false;
        }
        return sameArm(left->thenBranch, right->thenBranch) && sameArm(left->elseBranch, right->elseBranch);
    }
};

// Lays branches out as they were written. Where shapes compile alike, source lines tell a guard from the `if` around the rest, two tests
// from one, and an `elseif` from an `if` behind an arm that leaves.
class BranchShaper : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        const auto *around = m_enclosingStatement && m_enclosingStatement->nodeKind == ASTNodeKind::IfStatement
                                 ? static_cast<const IfStatementNode *>(m_enclosingStatement)
                                 : nullptr;
        m_link = around && around->elseBranch && &around->elseBranch->body == &stmts && stmts.size() == 1;
        for (size_t at = 0; at < stmts.size(); ++at) {
            SplitSkips(stmts, at);
            PlainOrder(stmts, at);
            NestTests(stmts[at]);
            if (stmts.size() == at + 1)
                LeaveElse(stmts);
            if (!m_link)
                ShapeChain(stmts, at);
        }
    }

    void RewriteLoopStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { ShapeLoopEnd(stmts, m_tailScopeExpr); }

  private:
    using Body = std::vector<std::shared_ptr<Statement>>;
    using Tests = std::vector<std::shared_ptr<Expression>>;

    // the statement is the `elseif` of another
    bool m_link = false;

    // the lines a guard's own exit and `end` take
    static constexpr int32_t kGuardLines = 3;

    static int32_t LinesBehindTest(std::shared_ptr<Expression> test) {
        while (true)
            if (const auto *group = NodeAs<BinaryExpressionNode>(test); group && (group->op == "and" || group->op == "or"))
                test = group->right;
            else if (const auto operand = Fission::Conditions::NotOperand(test); operand && test->linesBehind < 0)
                test = operand;
            else
                return test->linesBehind;
    }

    static std::shared_ptr<IfStatementNode>
    Guard(const std::shared_ptr<Statement> &from, const std::shared_ptr<Expression> &test, const std::shared_ptr<Statement> &exit) {
        auto guard = StandingFor(from, Fission::MakeShared<IfStatementNode>());
        guard->condition = test;
        guard->thenBranch = Fission::MakeShared<BlockStatementNode>();
        guard->thenBranch->body.push_back(exit);
        return guard;
    }

    // `if a or b then continue end` whose tests stand apart as two guards do
    static void SplitSkips(Body &stmts, size_t at) {
        const auto branch = NodeCast<IfStatementNode>(stmts[at]);
        if (!branch || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.size() != 1)
            return;
        const auto &exit = branch->thenBranch->body.front();
        const bool skips = NodeAs<ContinueStatementNode>(exit) != nullptr;
        if (!skips && !NodeAs<BreakStatementNode>(exit))
            return;
        Tests terms, group;
        Fission::Conditions::Terms(branch->condition, "or", terms);
        Body guards;
        for (size_t i = 0; i < terms.size(); ++i) {
            group.push_back(terms[i]);
            if (i + 1 < terms.size() && LinesBehindTest(terms[i]) < kGuardLines)
                continue;
            guards.push_back(Guard(
                stmts[at], Fission::Conditions::Chain("or", group),
                skips ? std::shared_ptr<Statement>(Fission::MakeShared<ContinueStatementNode>()) : Fission::MakeShared<BreakStatementNode>()
            ));
            group.clear();
        }
        if (guards.size() < 2)
            return;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at));
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(at), guards.begin(), guards.end());
    }

    // `if not (a < b) then break end; rest` as `if a < b then rest else break end`: an order test negated on its own is hardly ever written
    void PlainOrder(Body &stmts, const size_t at) const {
        const auto branch = NodeCast<IfStatementNode>(stmts[at]);
        const auto order = branch ? Fission::Conditions::NotOperand(branch->condition) : nullptr;
        const auto *compare = NodeAs<BinaryExpressionNode>(order);
        if (!compare || !Fission::Conditions::IsOrder(compare->op) || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.size() != 1 ||
            at + 1 == stmts.size() || LinesBehindTest(branch->condition) >= kGuardLines ||
            IfChainSimplifier::DeclaresTailRead(std::span(stmts).subspan(at + 1), m_tailScopeExpr))
            return;
        const auto returned = NodeCast<ReturnStatementNode>(branch->thenBranch->body.front());
        if (!NodeAs<BreakStatementNode>(branch->thenBranch->body.front()) && (!returned || returned->returnValues.empty()))
            return;
        const auto exit = branch->thenBranch;
        branch->condition = order;
        branch->thenBranch = Fission::MakeShared<BlockStatementNode>();
        branch->thenBranch->body.assign(stmts.begin() + static_cast<std::ptrdiff_t>(at + 1), stmts.end());
        stmts.resize(at + 1);
        if (IfChainSimplifier::AlwaysExits(branch->thenBranch->body))
            stmts.push_back(exit->body.front());
        else
            branch->elseBranch = exit;
    }

    // `if a and b then ... end` as `if a then if b then ... end end`, where each test sits on the line above what it guards
    static void NestTests(const std::shared_ptr<Statement> &statement) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || branch->elseBranch || !branch->thenBranch || branch->thenBranch->body.empty() || LinesBehindTest(branch->condition) != 1 ||
            LinesBehindArm(*branch->thenBranch) == 2)
            return;
        Tests terms, group, tests;
        Fission::Conditions::Terms(branch->condition, "and", terms);
        // one test over several lines has more to say than two
        constexpr size_t kMostNested = 4;
        if (terms.size() > kMostNested)
            return;
        for (size_t i = 0; i < terms.size(); ++i) {
            group.push_back(terms[i]);
            if (i + 1 < terms.size() && LinesBehindTest(terms[i]) != 1)
                continue;
            tests.push_back(Fission::Conditions::Chain("and", group));
            group.clear();
        }
        for (size_t i = tests.size(); i-- > 1;) {
            const auto inner = StandingFor(statement, Fission::MakeShared<IfStatementNode>());
            inner->condition = tests[i];
            inner->thenBranch = branch->thenBranch;
            branch->thenBranch = Fission::MakeShared<BlockStatementNode>();
            branch->thenBranch->body.push_back(inner);
        }
        branch->condition = tests.front();
    }

    // `if a then ... return x else rest end` closing a block is mostly written with the rest behind its `end`
    void LeaveElse(Body &stmts) const {
        const auto last = NodeCast<IfStatementNode>(stmts.back());
        if (m_link || !last || !last->thenBranch || !last->elseBranch || !Leaves(last->thenBranch->body))
            return;
        auto &rest = last->elseBranch->body;
        if (rest.empty() || (rest.size() == 1 && NodeAs<IfStatementNode>(rest.front())) || IfChainSimplifier::DeclaresTailRead(rest, m_tailScopeExpr))
            return;
        const auto moved = std::move(rest);
        last->elseBranch.reset();
        stmts.insert(stmts.end(), moved.begin(), moved.end());
    }

    static bool Leaves(const Body &body) { return !body.empty() && (NodeAs<BreakStatementNode>(body.back()) || IfChainSimplifier::AlwaysExits(body)); }

    // behind arms that all leave, `elseif` and a new `if` run alike
    static void ShapeChain(Body &stmts, size_t at) {
        auto link = NodeCast<IfStatementNode>(stmts[at]);
        while (link && link->thenBranch && Leaves(link->thenBranch->body)) {
            // a guard on one line ends there
            const bool oneLine = LinesBehindTest(link->condition) == 0;
            const int32_t lines = LinesBehindArm(*link->thenBranch) + (oneLine && link->thenBranch->linesBehind > 0);
            if (link->elseBranch && !link->elseBranch->body.empty()) {
                const auto next = link->elseBranch->body.size() == 1 ? NodeCast<IfStatementNode>(link->elseBranch->body.front()) : nullptr;
                if (next && lines >= 2) {
                    link->elseBranch.reset();
                    stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(at) + 1, next);
                    return;
                }
                link = next;
            } else {
                const auto next = at + 1 < stmts.size() ? NodeCast<IfStatementNode>(stmts[at + 1]) : nullptr;
                if (!next || lines != 1)
                    return;
                link->elseBranch = Fission::MakeShared<BlockStatementNode>();
                link->elseBranch->body.push_back(next);
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at) + 1);
                link = next;
            }
        }
    }

    // the locals a statement declares, by register
    template <class Visit> static void ForEachDeclared(const std::shared_ptr<Statement> &statement, Visit &&visit) {
        const auto each = [&](const std::shared_ptr<Expression> &target, bool alone) {
            if (const auto *name = NodeAs<IdentifierExpressionNode>(target);
                name && name->identifier && name->identifier->reg >= 0 && !name->identifier->bTemporary)
                visit(*name->identifier, alone);
        };
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            each(declaration->identifier, declaration->extraIdentifiers.empty() && declaration->value);
            for (const auto &extra : declaration->extraIdentifiers)
                each(extra, false);
            return;
        }
        const auto *held = NodeAs<ExpressionStatementNode>(statement);
        const auto *call = held ? NodeAs<CallExpressionNode>(held->expression) : nullptr;
        const auto *method = held ? NodeAs<NameCallExpressionNode>(held->expression) : nullptr;
        const auto *rets = call && call->bIsLocalDeclaration ? &call->rets : method && method->bIsLocalDeclaration ? &method->rets : nullptr;
        for (size_t at = 0; rets && at < rets->size(); ++at)
            each((*rets)[at], rets->size() == 1);
    }

    // From O1 on a local takes the register of one read no more, once a statement of that one's own block begins. So a local in the
    // arm standing in the register of one from around the `if`, which the test or the arm still reads, was declared beside it.
    static bool SharesBlock(std::span<const std::shared_ptr<Statement>> before, const IfStatementNode &branch) {
        std::array<const Identifier *, 256> holders{};
        bool any = false;
        for (const auto &statement : before)
            ForEachDeclared(statement, [&](const Identifier &local, bool) { any = true, holders[static_cast<uint8_t>(local.reg)] = &local; });
        if (!any)
            return false;
        const std::function<bool(const Body &)> reuses = [&](const Body &body) {
            for (const auto &statement : body) {
                bool found = false;
                ForEachDeclared(statement, [&](const Identifier &local, bool alone) {
                    const auto *holder = alone ? holders[static_cast<uint8_t>(local.reg)] : nullptr;
                    found = found || (holder && (DeclarationHoister::ExpressionMentions(branch.condition, holder->name) ||
                                                 (holder->name != local.name && std::ranges::any_of(branch.thenBranch->body, [&](const auto &reader) {
                                                      return DeclarationHoister::Mentions(reader, holder->name);
                                                  }))));
                });
                if (!found)
                    ForEachChildBlock(statement, [&](const Body &inner) { found = found || reuses(inner); });
                if (found)
                    return true;
            }
            return false;
        };
        return reuses(branch.thenBranch->body);
    }

    // a list that falls to the latch of its loop: `if a then ... end` closing it is `if not a then continue end ...` with the lines of a guard
    static void ShapeLoopEnd(Body &stmts, const std::shared_ptr<Expression> &tail, bool link = false) {
        while (true) {
            const auto branch = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back());
            if (!branch || !branch->thenBranch)
                return;
            if (branch->elseBranch) {
                if (branch->elseBranch->bWroteJump) {
                    branch->condition = Fission::Conditions::SpelledTest(Fission::Conditions::Inverted(branch->condition));
                    std::swap(branch->thenBranch, branch->elseBranch);
                }
                auto &skip = branch->thenBranch->body;
                auto &rest = branch->elseBranch->body;
                if (!branch->thenBranch->bWroteJump || skip.empty() || IfChainSimplifier::AlwaysExits(skip) || IfChainSimplifier::DeclaresTailRead(rest, tail))
                    break;
                skip.push_back(Fission::MakeShared<ContinueStatementNode>());
                const auto moved = std::move(rest);
                branch->elseBranch.reset();
                stmts.insert(stmts.end(), moved.begin(), moved.end());
                continue;
            }
            // an `elseif` holds no guard
            if (link)
                break;
            Tests terms;
            Fission::Conditions::Terms(branch->condition, "and", terms);
            size_t first = 0;
            while (first < terms.size() && LinesBehindTest(terms[first]) < kGuardLines)
                ++first;
            const bool proven = first == terms.size() && SharesBlock(std::span(stmts).first(stmts.size() - 1), *branch);
            if (proven)
                --first;
            if (first == terms.size() || IfChainSimplifier::DeclaresTailRead(branch->thenBranch->body, tail))
                break;
            const auto split = terms.begin() + static_cast<std::ptrdiff_t>(first) + 1;
            const auto held = Fission::Conditions::Chain("and", Tests(terms.begin(), split));
            // a comparison that skips is compiled as it is written
            if (!proven && Fission::Conditions::HoldsOrder(held))
                break;
            const auto guard =
                Guard(stmts.back(), Fission::Conditions::SpelledTest(Fission::Conditions::Inverted(held)), Fission::MakeShared<ContinueStatementNode>());
            stmts.back() = guard;
            if (split == terms.end()) {
                const auto &rest = branch->thenBranch->body;
                stmts.insert(stmts.end(), rest.begin(), rest.end());
            } else {
                branch->condition = Fission::Conditions::Chain("and", Tests(split, terms.end()));
                stmts.push_back(branch);
            }
        }
        const auto closing = NodeCast<IfStatementNode>(stmts.back());
        for (const auto &arm : {closing->thenBranch, closing->elseBranch})
            if (arm)
                ShapeLoopEnd(arm->body, nullptr, arm == closing->elseBranch && arm->body.size() == 1);
    }
};
