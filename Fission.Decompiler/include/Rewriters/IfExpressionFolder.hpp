// Folds pure branch assignments to one target into a Luau if-expression.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

class IfExpressionFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { FoldFunction(statements); }

  private:
    static std::shared_ptr<Expression> Negate(const std::shared_ptr<Expression> &condition) {
        if (const auto inverse = NodeCast<UnaryExpressionNode>(condition); inverse && inverse->op == "not ")
            return inverse->operand;
        if (const auto compare = NodeCast<BinaryExpressionNode>(condition); compare && (compare->op == "==" || compare->op == "~="))
            return Fission::MakeShared<BinaryExpressionNode>(compare->op == "==" ? "~=" : "==", compare->left, compare->right);
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    static bool EndsInBareReturn(const std::shared_ptr<BlockStatementNode> &arm) {
        const auto ret = arm && !arm->body.empty() ? NodeCast<ReturnStatementNode>(arm->body.back()) : nullptr;
        return ret && ret->returnValues.empty();
    }

    // Luau copies the function's closing `return` into the arms of its last if; falling off the end says the same.
    static void DropTailReturns(std::vector<std::shared_ptr<Statement>> &body) {
        const auto branch = body.empty() ? nullptr : NodeCast<IfStatementNode>(body.back());
        if (!branch)
            return;
        if (branch->elseBranch && branch->elseBranch->body.size() == 1 && EndsInBareReturn(branch->elseBranch))
            branch->elseBranch.reset();
        // the return arm laid out first is a guard: `if c then return end; X` (negating it jumps over X instead)
        if (branch->elseBranch && branch->thenBranch && branch->thenBranch->body.size() == 1 && EndsInBareReturn(branch->thenBranch)) {
            auto rest = std::move(branch->elseBranch->body);
            branch->elseBranch.reset();
            body.insert(body.end(), rest.begin(), rest.end());
            if (!body.empty())
                if (const auto ret = NodeCast<ReturnStatementNode>(body.back()); ret && ret->returnValues.empty() && body.size() > 1 &&
                                                                                                 body[body.size() - 2] != branch)
                    body.pop_back();
            DropTailReturns(body);
            return;
        }
        for (const auto &arm : {branch->thenBranch, branch->elseBranch}) {
            if (!arm)
                continue;
            if (arm->body.size() > 1 && EndsInBareReturn(arm))
                arm->body.pop_back();
            DropTailReturns(arm->body);
        }
    }

    // `if a then A; return end; if b then B else C end` closing a function is one chain: `if a then A elseif b ...`
    static void MergeTailGuards(std::vector<std::shared_ptr<Statement>> &body) {
        while (body.size() >= 2) {
            const auto chain = NodeCast<IfStatementNode>(body.back());
            const auto guard = NodeCast<IfStatementNode>(body[body.size() - 2]);
            if (!chain || !guard || guard->elseBranch || !guard->thenBranch || guard->thenBranch->body.size() < 2 || !EndsInBareReturn(guard->thenBranch))
                return;
            guard->thenBranch->body.pop_back();
            guard->elseBranch = Fission::MakeShared<BlockStatementNode>();
            guard->elseBranch->body.push_back(chain);
            body.pop_back();
        }
    }

    void FoldFunction(std::vector<std::shared_ptr<Statement>> &body) {
        Fold(body);
        if (!body.empty())
            if (auto ret = NodeCast<ReturnStatementNode>(body.back()); ret && ret->returnValues.empty())
                body.pop_back();
        DropTailReturns(body);
        MergeTailGuards(body);
    }

    // `<ident> = <expr>` -> capture name + value.
    static bool
    AsSimpleAssign(const std::shared_ptr<Statement> &s, std::string &name, std::shared_ptr<Expression> &value, std::shared_ptr<Expression> *target = nullptr) {
        auto asn = NodeCast<AssignmentStatementNode>(s);
        // `name = f()` lifts as a call statement whose single return is the target
        if (const auto statement = NodeCast<ExpressionStatementNode>(s); statement && !asn) {
            std::shared_ptr<Expression> call;
            std::vector<std::shared_ptr<Expression>> *rets = nullptr;
            if (const auto plain = NodeCast<CallExpressionNode>(statement->expression); plain && !plain->bIsLocalDeclaration) {
                auto copy = Fission::MakeShared<CallExpressionNode>(*plain);
                copy->inlineCall = true;
                rets = &copy->rets;
                call = copy;
            } else if (const auto method = NodeCast<NameCallExpressionNode>(statement->expression); method && !method->bIsLocalDeclaration) {
                auto copy = Fission::MakeShared<NameCallExpressionNode>(*method);
                copy->inlineCall = true;
                rets = &copy->rets;
                call = copy;
            }
            if (!rets || rets->size() != 1)
                return false;
            const auto ret = rets->front();
            const auto retId = NodeCast<IdentifierExpressionNode>(ret);
            if (!retId || !retId->identifier)
                return false;
            rets->clear();
            name = retId->identifier->name;
            value = call;
            if (target)
                *target = ret;
            return true;
        }
        if (!asn)
            return false;
        auto id = NodeCast<IdentifierExpressionNode>(asn->left);
        if (!id || !id->identifier)
            return false;
        name = id->identifier->name;
        value = asn->right;
        if (target)
            *target = asn->left;
        return true;
    }

    static bool Calls(const std::shared_ptr<Expression> &expr) {
        if (!expr)
            return false;
        if (NodeCast<CallExpressionNode>(expr) || NodeCast<NameCallExpressionNode>(expr))
            return true;
        if (auto bin = NodeCast<BinaryExpressionNode>(expr))
            return Calls(bin->left) || Calls(bin->right);
        if (auto un = NodeCast<UnaryExpressionNode>(expr))
            return Calls(un->operand);
        if (auto index = NodeCast<IndexExpressionNode>(expr))
            return Calls(index->left) || Calls(index->right);
        if (auto member = NodeCast<MemberExpressionNode>(expr))
            return Calls(member->table) || Calls(member->key);
        if (auto table = AsLiteral<TableLiteralNode>(expr))
            return std::ranges::any_of(table->expressions, [](const auto &value) { return Calls(value); });
        if (auto iff = NodeCast<IfExpressionNode>(expr))
            return Calls(iff->condition) || Calls(iff->thenExpr) || Calls(iff->elseExpr);
        return false;
    }

    static std::shared_ptr<Statement> OnlyStmt(const std::shared_ptr<BlockStatementNode> &b) {
        if (!b || b->body.size() != 1)
            return nullptr;
        return b->body[0];
    }

    // If `ifStmt` is a pure diamond that assigns a single target in every arm (the else arm may be a
    // nested diamond -> `elseif`), return the folded IfExpression and set `name`; else nullptr.
    std::shared_ptr<IfExpressionNode>
    AsIfExpr(const std::shared_ptr<IfStatementNode> &ifStmt, std::string &name, std::shared_ptr<Expression> *target = nullptr) {
        if (!ifStmt || !ifStmt->condition || !ifStmt->thenBranch || !ifStmt->elseBranch)
            return nullptr;
        std::string tn;
        std::shared_ptr<Expression> tv;
        std::shared_ptr<Expression> thenTarget;
        auto thenOnly = OnlyStmt(ifStmt->thenBranch);
        if (!thenOnly && ifStmt->thenBranch && ifStmt->thenBranch->body.size() == 2) {
            // `v = x; v = v or y` beside an arm storing that same `y` is the value arm of `c and x or y` the two paths share
            std::string en;
            std::shared_ptr<Expression> ev;
            const auto fallback = NodeCast<AssignmentStatementNode>(ifStmt->thenBranch->body[1]);
            const auto either = fallback ? AsLogical(fallback->right, "or") : nullptr;
            const auto stored = fallback ? NodeCast<IdentifierExpressionNode>(fallback->left) : nullptr;
            const auto read = either ? NodeCast<IdentifierExpressionNode>(either->left) : nullptr;
            if (!either || !stored || !read || !stored->identifier || !read->identifier || !AsSimpleAssign(ifStmt->thenBranch->body[0], tn, tv, &thenTarget) ||
                stored->identifier->name != tn || read->identifier->name != tn || !AsSimpleAssign(OnlyStmt(ifStmt->elseBranch), en, ev) || en != tn ||
                !SameOperand(either->right, ev))
                return nullptr;
            name = tn;
            if (target)
                *target = thenTarget;
            return Fission::MakeShared<IfExpressionNode>(ifStmt->condition, Fission::MakeShared<BinaryExpressionNode>("or", tv, either->right), ev);
        }
        if (!thenOnly || !AsSimpleAssign(thenOnly, tn, tv, &thenTarget))
            return nullptr;

        std::shared_ptr<Expression> elseExpr;
        auto elseOnly = OnlyStmt(ifStmt->elseBranch);
        std::string en;
        std::shared_ptr<Expression> ev;
        if (elseOnly && AsSimpleAssign(elseOnly, en, ev)) {
            if (en != tn)
                return nullptr;
            elseExpr = ev;
        } else if (auto nestedIf = NodeCast<IfStatementNode>(elseOnly)) {
            std::string nn;
            auto nested = AsIfExpr(nestedIf, nn);
            if (!nested || nn != tn)
                return nullptr;
            elseExpr = nested;
        } else {
            return nullptr;
        }

        name = tn;
        if (target)
            *target = thenTarget;
        if (auto inverse = NodeCast<UnaryExpressionNode>(ifStmt->condition);
            inverse && inverse->op == "not " && !NodeCast<IfExpressionNode>(elseExpr))
            return Fission::MakeShared<IfExpressionNode>(inverse->operand, elseExpr, tv);
        return Fission::MakeShared<IfExpressionNode>(ifStmt->condition, tv, elseExpr);
    }

    static std::string RenderExpression(const std::shared_ptr<Expression> &expr) {
        SourceGenerator generator;
        // The function-info banner is informational: two otherwise identical closures must compare equal.
        generator.bOmitInformationalComments = true;
        if (expr)
            expr->Accept(&generator);
        return generator.buffer.str();
    }

    // Operands are the same when they are the same node or spell the same pure expression. Besides
    // identifiers this covers equal closure literals: `if c then x or function() ... end else
    // function() ... end` is the lowering of `c and x or function() ... end`, and keeping both copies
    // creates an extra prototype that the source never had. Evaluating a closure literal has no
    // effect, so collapsing the duplicate is safe.
    static bool SameOperand(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) {
        if (a == b)
            return true;
        const auto ia = NodeCast<IdentifierExpressionNode>(a);
        const auto ib = NodeCast<IdentifierExpressionNode>(b);
        if (ia || ib)
            return ia && ib && ia->identifier && ib->identifier && ia->identifier->name == ib->identifier->name;
        const auto fa = NodeCast<FunctionDeclarationNode>(a);
        const auto fb = NodeCast<FunctionDeclarationNode>(b);
        if (fa || fb)
            return fa && fb && RenderExpression(a) == RenderExpression(b);
        return false;
    }

    // each path evaluates one copy of a shared arm, so copies the lifter duplicated count as one value
    static bool SameArm(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) {
        return SameOperand(a, b) || (a && b && a->nodeKind == b->nodeKind && RenderExpression(a) == RenderExpression(b));
    }

    static std::shared_ptr<BinaryExpressionNode> AsLogical(const std::shared_ptr<Expression> &expr, const char *op) {
        const auto binary = NodeCast<BinaryExpressionNode>(expr);
        return binary && binary->op == op ? binary : nullptr;
    }

    static void OrTerms(const std::shared_ptr<Expression> &expr, std::vector<std::shared_ptr<Expression>> &terms) {
        if (const auto either = AsLogical(expr, "or")) {
            OrTerms(either->left, terms);
            OrTerms(either->right, terms);
        } else {
            terms.push_back(expr);
        }
    }

    static std::shared_ptr<Expression> OrChain(const std::vector<std::shared_ptr<Expression>> &terms) {
        auto chain = terms.front();
        for (size_t i = 1; i < terms.size(); ++i)
            chain = Fission::MakeShared<BinaryExpressionNode>("or", chain, terms[i]);
        return chain;
    }

    // the `or` terms of `expr` ahead of a trailing run spelling `tail`'s terms, however either is nested
    static std::optional<std::vector<std::shared_ptr<Expression>>> TermsBeforeTail(const std::shared_ptr<Expression> &expr,
                                                                                  const std::vector<std::shared_ptr<Expression>> &tail) {
        std::vector<std::shared_ptr<Expression>> terms;
        OrTerms(expr, terms);
        if (terms.size() <= tail.size())
            return std::nullopt;
        const size_t lead = terms.size() - tail.size();
        for (size_t i = 0; i < tail.size(); ++i)
            if (!SameArm(terms[lead + i], tail[i]))
                return std::nullopt;
        terms.resize(lead);
        return terms;
    }

    // Exact rewrites; each operand is still read at most once per path:
    // `if c then x or y else y` == `c and x or y`, `if c then y else x and y` == `(c or x) and y`.
    static std::shared_ptr<Expression> Simplify(const std::shared_ptr<Expression> &expr) {
        const auto iff = NodeCast<IfExpressionNode>(expr);
        if (!iff)
            return expr;
        const auto thenExpr = Simplify(iff->thenExpr);
        const auto elseExpr = Simplify(iff->elseExpr);
        std::vector<std::shared_ptr<Expression>> tail;
        OrTerms(elseExpr, tail);
        if (const auto rest = TermsBeforeTail(thenExpr, tail)) {
            tail.insert(tail.begin(), Fission::MakeShared<BinaryExpressionNode>("and", iff->condition, OrChain(*rest)));
            return OrChain(tail);
        }
        if (const auto both = AsLogical(elseExpr, "and"); both && SameArm(both->right, thenExpr))
            return Fission::MakeShared<BinaryExpressionNode>("and", Fission::MakeShared<BinaryExpressionNode>("or", iff->condition, both->left), thenExpr);
        return Fission::MakeShared<IfExpressionNode>(iff->condition, thenExpr, elseExpr);
    }

    // `local v = <value expression>; return v` closing a block returns the expression directly.
    static void InlineReturnedValue(std::vector<std::shared_ptr<Statement>> &stmts) {
        if (stmts.size() < 2)
            return;
        const auto ret = NodeCast<ReturnStatementNode>(stmts.back());
        const auto decl = NodeCast<VariableDeclarationNode>(stmts[stmts.size() - 2]);
        if (!ret || ret->returnValues.size() != 1 || !decl || !decl->value || !SameOperand(decl->identifier, ret->returnValues.front()))
            return;
        if (!NodeCast<IfExpressionNode>(decl->value) && !AsLogical(decl->value, "and") && !AsLogical(decl->value, "or"))
            return;
        ret->returnValues.front() = decl->value;
        stmts.erase(stmts.end() - 2);
    }

    static std::shared_ptr<ReturnStatementNode> SingleReturn(const std::shared_ptr<BlockStatementNode> &arm) {
        return arm && arm->body.size() == 1 ? ValueReturn(arm->body.front()) : nullptr;
    }

    // a returned local leaves from its own register whichever form tested it
    static std::shared_ptr<ReturnStatementNode> ValueReturn(const std::shared_ptr<Statement> &statement) {
        const auto ret = NodeCast<ReturnStatementNode>(statement);
        const auto local = ret && ret->returnValues.size() == 1 ? NodeCast<IdentifierExpressionNode>(ret->returnValues.front()) : nullptr;
        if (!ret || ret->returnValues.size() != 1 || ret->valueRegister < 0 || (local && local->identifier && !local->identifier->bIsGlobal))
            return nullptr;
        return ret;
    }

    // `return if c then a else b` tests in a temporary above the returned register; the statement form tests in that register
    static void FoldReturnChoice(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = stmts.size(); i-- > 0;) {
            const auto ifStmt = NodeCast<IfStatementNode>(stmts[i]);
            const auto yes = ifStmt ? SingleReturn(ifStmt->thenBranch) : nullptr;
            if (!yes || ifStmt->conditionTemp <= yes->valueRegister)
                continue;
            const bool trailing = !ifStmt->elseBranch && i + 2 == stmts.size();
            const auto no = trailing ? ValueReturn(stmts.back()) : SingleReturn(ifStmt->elseBranch);
            if (!no || no->valueRegister != yes->valueRegister)
                continue;
            auto folded = Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{
                Fission::MakeShared<IfExpressionNode>(ifStmt->condition, yes->returnValues.front(), no->returnValues.front())});
            folded->valueRegister = yes->valueRegister;
            stmts[i] = folded;
            if (trailing)
                stmts.pop_back();
        }
    }

    static void FoldBooleanOrValue(std::vector<std::shared_ptr<Statement>> &stmts) {
        // each fold erases two statements before every later tail, so tail index i was i + 2 * folded
        std::optional<std::unordered_map<std::string, size_t>> lastMention;
        size_t folded = 0;
        for (size_t i = 0; i + 2 < stmts.size(); ++i) {
            const auto decl = NodeCast<VariableDeclarationNode>(stmts[i]);
            const auto temp = decl ? NodeCast<IdentifierExpressionNode>(decl->identifier) : nullptr;
            const auto initial = decl ? AsLiteral<BooleanLiteralNode>(decl->value) : nullptr;
            const auto guard = NodeCast<IfStatementNode>(stmts[i + 1]);
            const auto negated = guard ? NodeCast<UnaryExpressionNode>(guard->condition) : nullptr;
            const auto first = negated ? NodeCast<BinaryExpressionNode>(negated->operand) : nullptr;
            if (!temp || !temp->identifier || temp->identifier->bIsGlobal || !initial || !initial->value || decl->type || !guard || guard->elseBranch ||
                !guard->thenBranch || guard->thenBranch->body.size() != 1 || !negated || negated->op != "not " || !first ||
                (first->op != "==" && first->op != "~=" && first->op != "<" && first->op != "<=" && first->op != ">" && first->op != ">="))
                continue;

            std::string branchName, destinationName;
            std::shared_ptr<Expression> branchValue, destinationValue;
            if (!AsSimpleAssign(guard->thenBranch->body.front(), branchName, branchValue) || branchName != temp->identifier->name ||
                !AsSimpleAssign(stmts[i + 2], destinationName, destinationValue) || destinationName == branchName ||
                !SameOperand(decl->identifier, destinationValue))
                continue;
            const auto choice = NodeCast<IfExpressionNode>(branchValue);
            const auto yes = choice ? AsLiteral<BooleanLiteralNode>(choice->thenExpr) : nullptr;
            const auto no = choice ? AsLiteral<BooleanLiteralNode>(choice->elseExpr) : nullptr;
            const auto second = choice ? NodeCast<BinaryExpressionNode>(choice->condition) : nullptr;
            if (!yes || !no || yes->value == no->value || !second || (second->op != "==" && second->op != "~="))
                continue;
            if (!lastMention) {
                lastMention.emplace();
                for (size_t j = 0; j < stmts.size(); ++j) {
                    std::unordered_set<std::string> names;
                    ScopeAwareRenamer::CollectIdentifierNames(stmts[j], names);
                    for (const auto &name : names)
                        (*lastMention)[name] = j;
                }
            }
            std::unordered_set<std::string> names;
            ScopeAwareRenamer::CollectIdentifierNames(Fission::MakeShared<ExpressionStatementNode>(first), names);
            ScopeAwareRenamer::CollectIdentifierNames(Fission::MakeShared<ExpressionStatementNode>(second), names);
            const auto mention = lastMention->find(branchName);
            if (names.contains(branchName) || (mention != lastMention->end() && mention->second >= i + 3 + 2 * folded))
                continue;
            auto destination = std::static_pointer_cast<AssignmentStatementNode>(stmts[i + 2]);
            destination->right = Fission::MakeShared<BinaryExpressionNode>("or", first, yes->value ? second : Negate(second));
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i), stmts.begin() + static_cast<std::ptrdiff_t>(i + 2));
            ++folded;
        }
    }

    void Fold(std::vector<std::shared_ptr<Statement>> &stmts) {
        // Fold at THIS level first (top-down): AsIfExpr must see the raw nested `if` in an else arm to
        // build the `elseif` chain; recursing first would rewrite it out from under the detection.
        FoldLevel(stmts);
        // Folded nodes have no remaining block children.
        for (auto &s : stmts)
            FoldChildren(s);
        // Arms that just folded can complete an enclosing diamond.
        FoldLevel(stmts);
        InlineReturnedValue(stmts);
        FoldBooleanOrValue(stmts);
        FoldReturnChoice(stmts);
    }

    // a bare `local` the bytecode loads nil into keeps arms that store to it as statements; arms that declare were lifted apart from it
    static bool AssignsArms(const std::shared_ptr<IfStatementNode> &ifStmt) {
        return ifStmt->thenBranch && !ifStmt->thenBranch->body.empty() && NodeCast<AssignmentStatementNode>(ifStmt->thenBranch->body.back());
    }

    void FoldLevel(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = 0; i < stmts.size(); ++i) {
            Fission::CheckDecompileDeadline();
            auto ifStmt = NodeCast<IfStatementNode>(stmts[i]);
            if (!ifStmt)
                continue;
            std::string name;
            std::shared_ptr<Expression> foldTarget;
            auto ifExpr = Simplify(AsIfExpr(ifStmt, name, &foldTarget));
            if (!ifExpr)
                continue;

            // Merge with an immediately-preceding bare `local <name>` -> `local <name> = <ifexpr>`.
            if (i > 0) {
                if (auto decl = NodeCast<VariableDeclarationNode>(stmts[i - 1]); decl && !decl->value) {
                    if (auto did = NodeCast<IdentifierExpressionNode>(decl->identifier);
                        did && did->identifier && did->identifier->name == name && !(did->identifier->bHeldRegister && AssignsArms(ifStmt))) {
                        std::unordered_set<std::string> names;
                        ScopeAwareRenamer::CollectIdentifierNames(Fission::MakeShared<ExpressionStatementNode>(ifExpr), names);
                        const bool shadowsEarlierBinding =
                            names.contains(name) && std::any_of(stmts.begin(), stmts.begin() + static_cast<std::ptrdiff_t>(i - 1), [&](const auto &statement) {
                                auto earlier = NodeCast<VariableDeclarationNode>(statement);
                                auto id = earlier ? NodeCast<IdentifierExpressionNode>(earlier->identifier) : nullptr;
                                return id && id->identifier && id->identifier->name == name;
                            });
                        if (!names.contains(name) || shadowsEarlierBinding) {
                            stmts[i - 1] = Fission::MakeShared<VariableDeclarationNode>(decl->identifier, ifExpr);
                            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
                            --i;
                            continue;
                        }
                    }
                }
            }
            // Standalone diamond -> `<name> = <ifexpr>` (a reassignment expressed as an if-expression); arms that call
            // stay statements, as a chain assigning an existing local reads; a duplicated arm collapsing into and/or was one expression
            if (NodeCast<IfExpressionNode>(ifExpr) && Calls(ifExpr))
                continue;
            if (const auto decl = i > 0 ? NodeCast<VariableDeclarationNode>(stmts[i - 1]) : nullptr; decl && !decl->value)
                if (const auto did = NodeCast<IdentifierExpressionNode>(decl->identifier);
                    did && did->identifier && did->identifier->name == name && did->identifier->bHeldRegister && AssignsArms(ifStmt))
                    continue;
            // keep the folded arm's own target: rebuilding it drops flags such as bIsGlobal, which
            // would turn a global store into a local assignment and shadow the global for later reads.
            auto lhs = foldTarget ? foldTarget : Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name));
            stmts[i] = Fission::MakeShared<AssignmentStatementNode>(lhs, ifExpr);
        }
    }

    void FoldChildren(const std::shared_ptr<Statement> &s) {
        if (auto fdn = NodeCast<FunctionDeclarationNode>(s)) {
            if (fdn->lpFunctionBody)
                FoldFunction(fdn->lpFunctionBody->body);
            return;
        }
        ForEachStatementExpression(s, [&](const std::shared_ptr<Expression> &expr) { FoldExpression(expr); });
        ForEachChildBlock(s, [&](std::vector<std::shared_ptr<Statement>> &body) { Fold(body); });
    }

    void FoldExpression(const std::shared_ptr<Expression> &expr) {
        if (!expr)
            return;
        if (auto fn = NodeCast<FunctionDeclarationNode>(expr); fn && fn->lpFunctionBody)
            FoldFunction(fn->lpFunctionBody->body);
        else
            ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { FoldExpression(child); });
    }
};
