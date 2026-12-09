//
// Created by Dottik on 2/6/2026.
//

// Flips inverted branches so nested else blocks render as elseif chains.

#pragma once
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <cctype>
#include <memory>
#include <set>
#include <sstream>
#include <string>

class IfChainSimplifier : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        FlattenScopedGuardElse(stmts);
        HoistSharedReturn(stmts);
        Simplify(stmts);
        const bool functionBody = m_functionStack.empty() ? m_root == &stmts : &m_functionStack.back()->lpFunctionBody->body == &stmts;
        if (functionBody)
            FlattenClosingElse(stmts);
    }

  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        ASTRewriter::Run(statements);
    }

    // before child rewrites flatten an arm that now ends in an exit out of its chain
    void PrepareLoopStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        if (!m_tailScopeExpr)
            NestTailNegatedCompareGuards(stmts);
    }

    // an arm of the statement closing the loop body also falls to the latch
    static void NestTailNegatedCompareGuards(std::vector<std::shared_ptr<Statement>> &stmts) {
        // `if a then ...; exit end; rest` runs rest only when not a: once nesting lets the arm fall through, rest is its else
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch || branch->elseBranch || !branch->thenBranch || !AlwaysExits(branch->thenBranch->body))
                continue;
            NestTailNegatedCompareGuards(branch->thenBranch->body);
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
        NestNegatedCompareGuards(stmts);
        if (const auto branch = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back())) {
            if (branch->thenBranch)
                NestTailNegatedCompareGuards(branch->thenBranch->body);
            if (branch->elseBranch)
                NestTailNegatedCompareGuards(branch->elseBranch->body);
        }
    }

    void RewriteLoopStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // a repeat's `until` reads the body's locals, which nesting would scope away
        if (!m_tailScopeExpr)
            NestNegatedCompareGuards(stmts);
        if (const auto tail = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back()))
            NestContinueGuards(tail);
        if (stmts.size() < 3 ||
            (!NodeCast<AssignmentStatementNode>(stmts.back()) && !NodeCast<ExpressionStatementNode>(stmts.back())))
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

  private:
    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;

    static bool Mentions(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier && identifier->identifier->name == name)
            return true;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->capturedNames.contains(name))
            return true;
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || Mentions(child, name); });
        return found;
    }

    static bool StatementMentions(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->capturedNames.contains(name))
            return true;
        bool found = false;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { found = found || Mentions(expression, name); });
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || StatementMentions(child, name);
        });
        return found;
    }

    // `if c then break else B end; rest`: rest runs only after B, and reads B's locals as the source's flat body did
    void FlattenScopedGuardElse(std::vector<std::shared_ptr<Statement>> &stmts) const {
        for (size_t i = 0; i < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch || !branch->thenBranch || !branch->elseBranch || branch->thenBranch->body.empty())
                continue;
            const auto &exit = branch->thenBranch->body.back();
            if (!NodeCast<BreakStatementNode>(exit) && !NodeCast<ContinueStatementNode>(exit) && !NodeCast<ReturnStatementNode>(exit))
                continue;
            const bool readAfter = std::ranges::any_of(branch->elseBranch->body, [&](const std::shared_ptr<Statement> &statement) {
                std::string name;
                if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
                    if (const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier); identifier && identifier->identifier)
                        name = identifier->identifier->name;
                if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->bIsLocalDeclaration)
                    name = function->functionName;
                return !name.empty() && (Mentions(m_tailScopeExpr, name) || std::any_of(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), stmts.end(), [&](const auto &later) {
                                             return StatementMentions(later, name);
                                         }));
            });
            if (!readAfter)
                continue;
            const auto rest = std::move(branch->elseBranch->body);
            branch->elseBranch.reset();
            stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), rest.begin(), rest.end());
        }
    }

    // Luau threads an arm's closing `if c then A end` straight to the loop latch, the same jump as a
    // `continue` guard; inside an arm that ends the iteration the plain if is the source shape.
    static void NestContinueGuards(const std::shared_ptr<IfStatementNode> &branch) {
        for (const auto &arm : {branch->thenBranch, branch->elseBranch}) {
            if (!arm)
                continue;
            auto &body = arm->body;
            for (size_t i = 0; i + 1 < body.size(); ++i) {
                const auto guard = NodeCast<IfStatementNode>(body[i]);
                if (!guard || guard->elseBranch || !guard->thenBranch || guard->thenBranch->body.size() != 1 ||
                    !NodeCast<ContinueStatementNode>(guard->thenBranch->body.front()))
                    continue;
                guard->condition = InvertCondition(guard->condition);
                guard->thenBranch->body.assign(body.begin() + static_cast<std::ptrdiff_t>(i + 1), body.end());
                body.resize(i + 1);
                break;
            }
            if (const auto last = body.empty() ? nullptr : NodeCast<IfStatementNode>(body.back()))
                NestContinueGuards(last);
        }
    }

    // A false jump of `<`/`<=` to the latch prints as `if not (a < b) then continue end`; the source wrote `if a < b then ... end`
    // around the rest of the body, since a continue guard would test `a >= b` with its own jump.
    static std::shared_ptr<BinaryExpressionNode> NegatedCompare(const std::shared_ptr<Expression> &condition) {
        const auto negation = NodeCast<UnaryExpressionNode>(condition);
        const auto compare = negation && negation->op == "not " ? NodeCast<BinaryExpressionNode>(negation->operand) : nullptr;
        return compare && (compare->op == "<" || compare->op == "<=" || compare->op == ">" || compare->op == ">=") ? compare : nullptr;
    }

    static bool AlwaysExits(const std::vector<std::shared_ptr<Statement>> &body) {
        if (body.empty())
            return false;
        if (NodeCast<ReturnStatementNode>(body.back()) || NodeCast<ContinueStatementNode>(body.back()))
            return true;
        const auto branch = NodeCast<IfStatementNode>(body.back());
        return branch && branch->thenBranch && branch->elseBranch && AlwaysExits(branch->thenBranch->body) && AlwaysExits(branch->elseBranch->body);
    }

    static void NestNegatedCompareGuards(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (auto *body = &stmts; body;) {
            auto *next = static_cast<std::vector<std::shared_ptr<Statement>> *>(nullptr);
            for (size_t i = 0; i + 1 < body->size(); ++i) {
                const auto guard = NodeCast<IfStatementNode>((*body)[i]);
                if (!guard || guard->elseBranch || !guard->thenBranch || guard->thenBranch->body.size() != 1 ||
                    !NodeCast<ContinueStatementNode>(guard->thenBranch->body.front()))
                    continue;
                const auto compare = NegatedCompare(guard->condition);
                if (!compare)
                    continue;
                guard->condition = compare;
                guard->thenBranch->body.assign(body->begin() + static_cast<std::ptrdiff_t>(i + 1), body->end());
                body->resize(i + 1);
                next = &guard->thenBranch->body;
                break;
            }
            body = next;
        }
    }

    // `if c then return a else return b end` closing a function reads as a guard: `if c then return a end; return b`
    void FlattenClosingElse(std::vector<std::shared_ptr<Statement>> &stmts) {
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
            const auto rest = std::move(arm->elseBranch->body);
            arm->elseBranch.reset();
            stmts.insert(stmts.end(), rest.begin(), rest.end());
        }
        if (const auto tail = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back());
            tail && returnsValue(tail->thenBranch) && returnsValue(tail->elseBranch)) {
            const auto u = NodeCast<UnaryExpressionNode>(tail->condition);
            const size_t thenSize = tail->thenBranch->body.size(), elseSize = tail->elseBranch->body.size();
            if (thenSize == 1 && elseSize == 1 && u && u->op == "not ") {
                tail->condition = InvertCondition(tail->condition);
                std::swap(tail->thenBranch, tail->elseBranch);
            }
            const auto rest = std::move(tail->elseBranch->body);
            tail->elseBranch.reset();
            stmts.insert(stmts.end(), rest.begin(), rest.end());
        }
        ChainValueDispatch(stmts);
    }

    // Two or more guards that each return a different value, then a final return, dispatch on a value: an elseif chain.
    static void ChainValueDispatch(std::vector<std::shared_ptr<Statement>> &stmts) {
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
        std::set<std::string> values{Render(stmts.back())};
        size_t first = stmts.size() - 1;
        while (first > 0) {
            const auto guard = returnGuard(first - 1);
            if (!guard || !values.insert(Render(guard->thenBranch->body.front())).second)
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

    // Luau copies the return that follows an if chain into each arm, so the chain arrives as guards that return.
    // Where a block continues into `return R`, `if c then A; return R end; rest` is `if c then A else rest end`.
    // A lone `if c then return R end` guard clause is left alone unless an arm with work shows the split.
    void HoistSharedReturn(std::vector<std::shared_ptr<Statement>> &stmts) {
        if (stmts.size() < 2)
            return;
        std::shared_ptr<Statement> hoisted = stmts.back();
        std::vector<std::shared_ptr<Statement>> body(stmts.begin(), stmts.end() - 1);
        if (const auto last = NodeCast<IfStatementNode>(stmts.back())) {
            // an if/else closing the block returns the same value on every path
            if (!last->thenBranch || last->thenBranch->body.empty() || !NodeCast<ReturnStatementNode>(last->thenBranch->body.back()))
                return;
            hoisted = last->thenBranch->body.back();
            if (!ReturnsOnEveryPath(last, Render(hoisted)))
                return;
            body = stmts;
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
        if (std::ranges::none_of(body, [&](const std::shared_ptr<Statement> &stmt) { return workingGuard(stmt) != nullptr; }))
            return;
        const auto returned = Render(hoisted);
        const auto split = std::ranges::any_of(body, [&](const std::shared_ptr<Statement> &stmt) {
            const auto guard = workingGuard(stmt);
            return guard && Render(guard->thenBranch->body.back()) == returned;
        });
        // statements from the first if on may move into an arm, scoping their locals to it; the hoisted return may not read one
        const auto moved =
            std::ranges::find_if(body, [](const std::shared_ptr<Statement> &stmt) { return NodeCast<IfStatementNode>(stmt) != nullptr; });
        if (!split || DeclaresNameIn({moved, body.end()}, returned))
            return;
        FoldIntoReturn(body, returned);
        body.push_back(hoisted);
        stmts = std::move(body);
    }

    static bool ReturnsOnEveryPath(const std::shared_ptr<IfStatementNode> &branch, const std::string &returned) {
        const auto arm = [&](const std::shared_ptr<BlockStatementNode> &block) {
            if (!block || block->body.empty())
                return false;
            if (const auto nested = NodeCast<IfStatementNode>(block->body.back()); nested && nested->elseBranch)
                return ReturnsOnEveryPath(nested, returned);
            return NodeCast<ReturnStatementNode>(block->body.back()) && Render(block->body.back()) == returned;
        };
        return branch->elseBranch && arm(branch->thenBranch) && arm(branch->elseBranch);
    }

    void FoldIntoReturn(std::vector<std::shared_ptr<Statement>> &block, const std::string &returned) {
        if (!block.empty() && NodeCast<ReturnStatementNode>(block.back()) && Render(block.back()) == returned)
            block.pop_back();
        for (size_t k = 0; k < block.size(); ++k) {
            const auto branch = NodeCast<IfStatementNode>(block[k]);
            if (!branch || !branch->thenBranch)
                continue;
            // a closing if flows into the return from both arms
            if (k + 1 != block.size()) {
                if (branch->elseBranch || branch->thenBranch->body.empty() || Render(branch->thenBranch->body.back()) != returned)
                    continue;
                auto rest = Fission::MakeShared<BlockStatementNode>();
                rest->body.assign(block.begin() + static_cast<std::ptrdiff_t>(k + 1), block.end());
                block.resize(k + 1);
                branch->elseBranch = rest;
            }
            for (const auto &arm : {branch->thenBranch, branch->elseBranch})
                if (arm) {
                    FoldIntoReturn(arm->body, returned);
                    Simplify(arm->body);
                }
            return;
        }
    }

    static bool DeclaresNameIn(const std::vector<std::shared_ptr<Statement>> &block, const std::string &text) {
        const auto mentions = [&](const std::string &name) {
            for (auto at = text.find(name); at != std::string::npos; at = text.find(name, at + 1)) {
                const auto word = [&](size_t i) { return i < text.size() && (std::isalnum(static_cast<unsigned char>(text[i])) || text[i] == '_'); };
                if ((at == 0 || !word(at - 1)) && !word(at + name.size()))
                    return true;
            }
            return false;
        };
        for (const auto &stmt : block) {
            if (const auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
                SourceGenerator generator;
                decl->identifier->Accept(&generator);
                std::string names = generator.buffer.str();
                std::ranges::replace(names, ',', ' ');
                std::istringstream words(names);
                for (std::string name; words >> name;)
                    if (mentions(name))
                        return true;
            } else if (const auto expression = NodeCast<ExpressionStatementNode>(stmt)) {
                const auto declares = [&](const auto &call) {
                    return call && call->bIsLocalDeclaration && std::ranges::any_of(call->rets, [&](const std::shared_ptr<Expression> &ret) {
                               const auto identifier = NodeCast<IdentifierExpressionNode>(ret);
                               return identifier && identifier->identifier && mentions(identifier->identifier->name);
                           });
                };
                if (declares(NodeCast<CallExpressionNode>(expression->expression)) ||
                    declares(NodeCast<NameCallExpressionNode>(expression->expression)))
                    return true;
            } else if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && mentions(fn->functionName)) {
                return true;
            } else if (const auto branch = NodeCast<IfStatementNode>(stmt)) {
                if ((branch->thenBranch && DeclaresNameIn(branch->thenBranch->body, text)) ||
                    (branch->elseBranch && DeclaresNameIn(branch->elseBranch->body, text)))
                    return true;
            }
        }
        return false;
    }

    static std::string Render(const std::shared_ptr<Statement> &stmt) {
        SourceGenerator generator;
        stmt->Accept(&generator);
        return generator.buffer.str();
    }

    void Simplify(std::vector<std::shared_ptr<Statement>> &stmts) {
        // `if c then ...; continue else B end` is `if c then ...; continue end; B`; B's locals would outlive it unless nothing follows
        for (size_t i = 0; i < stmts.size(); ++i) {
            const auto branch = NodeCast<IfStatementNode>(stmts[i]);
            if (!branch || !branch->thenBranch || branch->thenBranch->body.empty() || !branch->elseBranch || branch->elseBranch->body.empty())
                continue;
            const auto &exit = branch->thenBranch->body.back();
            // a returning guard compiles the same with or without the else; an else leading with an `if` is an elseif chain
            const auto returned = NodeCast<ReturnStatementNode>(exit);
            const auto &last = branch->elseBranch->body.back();
            const bool returns = returned && !returned->returnValues.empty() && !branch->bFallthroughInElse &&
                                 !NodeCast<IfStatementNode>(branch->elseBranch->body.front()) &&
                                 !NodeCast<ReturnStatementNode>(last) && !NodeCast<BreakStatementNode>(last) &&
                                 !NodeCast<ContinueStatementNode>(last);
            if (!NodeCast<ContinueStatementNode>(exit) && !NodeCast<BreakStatementNode>(exit) && !returns)
                continue;
            const bool declares = std::ranges::any_of(branch->elseBranch->body, [](const std::shared_ptr<Statement> &stmt) {
                const auto fn = NodeCast<FunctionDeclarationNode>(stmt);
                return NodeCast<VariableDeclarationNode>(stmt) || (fn && fn->bIsLocalDeclaration);
            });
            if (declares && i + 1 != stmts.size())
                continue;
            const auto rest = std::move(branch->elseBranch->body);
            branch->elseBranch.reset();
            stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1), rest.begin(), rest.end());
        }
        for (size_t index = 0; index < stmts.size(); ++index) {
            auto ifS = NodeCast<IfStatementNode>(stmts[index]);
            if (!ifS)
                continue;
            if (ifS->thenBranch && ifS->thenBranch->body.empty() && ifS->elseBranch && !ifS->elseBranch->body.empty()) {
                ifS->condition = InvertCondition(ifS->condition);
                std::swap(ifS->thenBranch, ifS->elseBranch);
            }
            if (ifS->elseBranch && ifS->elseBranch->body.empty())
                ifS->elseBranch.reset();
            if (!ifS->thenBranch || ifS->thenBranch->body.empty() || !ifS->elseBranch || ifS->elseBranch->body.empty())
                continue;
            const bool lifterOrder = ifS->bFallthroughInElse;
            if (lifterOrder) {
                ifS->condition = InvertCondition(ifS->condition);
                std::swap(ifS->thenBranch, ifS->elseBranch);
                ifS->bFallthroughInElse = false;
                // the test falls into an arm that leaves: the source is the guard `if c then ...; return end` and the rest after it
                const auto &exit = ifS->thenBranch->body.back();
                const auto returned = NodeCast<ReturnStatementNode>(exit);
                const auto &last = ifS->elseBranch->body.back();
                const bool leaves = NodeCast<BreakStatementNode>(exit) || NodeCast<ContinueStatementNode>(exit) ||
                                    (returned && !returned->returnValues.empty() &&
                                     !NodeCast<IfStatementNode>(ifS->elseBranch->body.front()) &&
                                     !NodeCast<ReturnStatementNode>(last) && !NodeCast<BreakStatementNode>(last) &&
                                     !NodeCast<ContinueStatementNode>(last));
                const bool declares = std::ranges::any_of(ifS->elseBranch->body, [](const std::shared_ptr<Statement> &inner) {
                    const auto fn = NodeCast<FunctionDeclarationNode>(inner);
                    const auto expression = NodeCast<ExpressionStatementNode>(inner);
                    const auto call = expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr;
                    const auto method = expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr;
                    return NodeCast<VariableDeclarationNode>(inner) || (fn && fn->bIsLocalDeclaration) ||
                           (call && call->bIsLocalDeclaration) || (method && method->bIsLocalDeclaration);
                });
                if (leaves && (!declares || index + 1 == stmts.size())) {
                    const auto rest = std::move(ifS->elseBranch->body);
                    ifS->elseBranch.reset();
                    stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(index + 1), rest.begin(), rest.end());
                    continue;
                }
            }

            bool condNegated = false;
            if (auto u = NodeCast<UnaryExpressionNode>(ifS->condition); u && u->op == "not ")
                condNegated = true;
            if (auto b = NodeCast<BinaryExpressionNode>(ifS->condition); b && b->op == "~=")
                condNegated = true;

            const bool thenLeadsWithIf = NodeCast<IfStatementNode>(ifS->thenBranch->body.front()) != nullptr;
            const bool elseLeadsWithIf = NodeCast<IfStatementNode>(ifS->elseBranch->body.front()) != nullptr;
            // a relational test cannot invert, so it arrives as `not (a < b)` with the arms swapped
            const auto notTest = NodeCast<UnaryExpressionNode>(ifS->condition);
            if ((condNegated && thenLeadsWithIf && !elseLeadsWithIf) || (!lifterOrder && notTest && notTest->op == "not " && !elseLeadsWithIf)) {
                ifS->condition = InvertCondition(ifS->condition);
                std::swap(ifS->thenBranch, ifS->elseBranch);
            }
            while (ifS->elseBranch && ifS->elseBranch->body.size() == 1) {
                auto inner = NodeCast<IfStatementNode>(ifS->elseBranch->body.front());
                if (!inner || !SameBody(ifS->thenBranch, inner->thenBranch))
                    break;
                ifS->condition = Fission::MakeShared<BinaryExpressionNode>("or", ifS->condition, inner->condition);
                ifS->elseBranch = inner->elseBranch;
            }
        }
        for (size_t i = 0; i + 1 < stmts.size();) {
            auto first = NodeCast<IfStatementNode>(stmts[i]);
            auto next = NodeCast<IfStatementNode>(stmts[i + 1]);
            if (first && next && !first->elseBranch && first->thenBranch && first->thenBranch->body.size() == 1 &&
                NodeCast<ReturnStatementNode>(first->thenBranch->body.front()) && MayHaveEffects(first->condition) &&
                MayHaveEffects(next->condition)) {
                if (SameBody(first->thenBranch, next->thenBranch)) {
                    first->condition = Fission::MakeShared<BinaryExpressionNode>("or", first->condition, next->condition);
                    first->elseBranch = next->elseBranch;
                    stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1));
                    continue;
                }
                if (SameBody(first->thenBranch, next->elseBranch)) {
                    first->condition = Fission::MakeShared<BinaryExpressionNode>("or", first->condition, InvertCondition(next->condition));
                    first->elseBranch = next->thenBranch;
                    stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1));
                    continue;
                }
            }
            ++i;
        }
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

    static bool SameBody(const std::shared_ptr<BlockStatementNode> &lhs, const std::shared_ptr<BlockStatementNode> &rhs) {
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
    static bool SameStatement(const std::shared_ptr<Statement> &lhs, const std::shared_ptr<Statement> &rhs) {
        if (lhs == rhs)
            return true;
        const auto left = NodeCast<IfStatementNode>(lhs), right = NodeCast<IfStatementNode>(rhs);
        if (!left || !right || !left->thenBranch || !right->thenBranch)
            return Render(lhs) == Render(rhs);
        // an absent and an empty arm both render as nothing
        const auto sameArm = [](const std::shared_ptr<BlockStatementNode> &a, const std::shared_ptr<BlockStatementNode> &b) {
            const bool emptyA = !a || a->body.empty(), emptyB = !b || b->body.empty();
            if (emptyA || emptyB)
                return emptyA == emptyB;
            return SameBody(a, b);
        };
        if (!left->condition || !right->condition) {
            if (left->condition != right->condition)
                return false;
        } else {
            SourceGenerator a, b;
            left->condition->Accept(&a);
            right->condition->Accept(&b);
            if (a.buffer.str() != b.buffer.str())
                return false;
        }
        return sameArm(left->thenBranch, right->thenBranch) && sameArm(left->elseBranch, right->elseBranch);
    }

    // `not X` -> X; comparisons flip; anything else is wrapped in `not (...)`.
    static std::shared_ptr<Expression> InvertCondition(const std::shared_ptr<Expression> &cond) {
        if (auto u = NodeCast<UnaryExpressionNode>(cond); u && u->op == "not ")
            return u->operand;
        if (auto b = NodeCast<BinaryExpressionNode>(cond)) {
            std::string inv;
            if (b->op == "==")
                inv = "~=";
            else if (b->op == "~=")
                inv = "==";
            if (!inv.empty())
                return Fission::MakeShared<BinaryExpressionNode>(inv, b->left, b->right);
        }
        return Fission::MakeShared<UnaryExpressionNode>("not ", cond);
    }
};
