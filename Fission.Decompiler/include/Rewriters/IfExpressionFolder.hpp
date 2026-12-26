// Folds pure branch assignments to one target into a Luau if-expression.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class IfExpressionFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { FoldFunction(statements); }

  private:
    static bool EndsInBareReturn(const std::shared_ptr<BlockStatementNode> &arm) {
        const auto ret = arm && !arm->body.empty() ? NodeCast<ReturnStatementNode>(arm->body.back()) : nullptr;
        return ret && ret->returnValues.empty();
    }

    static bool EndsInWrittenReturn(const std::shared_ptr<BlockStatementNode> &arm) {
        return EndsInBareReturn(arm) && !std::static_pointer_cast<ReturnStatementNode>(arm->body.back())->reachesEnd.value_or(true);
    }

    // Luau copies the function's closing `return` into the arms of its last if; falling off the end says the same.
    // `link`: the body prints as an `elseif`
    static void DropTailReturns(std::vector<std::shared_ptr<Statement>> &body, const bool link = false) {
        const auto branch = body.empty() ? nullptr : NodeCast<IfStatementNode>(body.back());
        if (!branch)
            return;
        if (branch->elseBranch && branch->elseBranch->body.size() == 1 && EndsInBareReturn(branch->elseBranch))
            branch->elseBranch.reset();
        // the return arm laid out first is a guard: `if c then return end; X` (negating it jumps over X instead)
        if (branch->elseBranch && branch->thenBranch &&
            ((branch->thenBranch->body.size() == 1 && EndsInBareReturn(branch->thenBranch)) || (!link && EndsInWrittenReturn(branch->thenBranch)))) {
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
            OpenGuard(arm->body);
            if (arm->body.size() > 1 && EndsInBareReturn(arm))
                arm->body.pop_back();
            // a line fits an `else` between the arms: no `elseif`
            DropTailReturns(arm->body, arm == branch->elseBranch && arm->body.size() == 1 && LinesBehindArm(*branch->thenBranch) < 2);
            MergeTailGuards(arm->body);
        }
    }

    // `if a then A; return end; if b then B else C end` closing a function is one chain: `if a then A elseif b ...`
    static void MergeTailGuards(std::vector<std::shared_ptr<Statement>> &body) {
        while (body.size() >= 2) {
            const auto chain = NodeCast<IfStatementNode>(body.back());
            const auto guard = NodeCast<IfStatementNode>(body[body.size() - 2]);
            if (!chain || !guard || guard->elseBranch || !guard->thenBranch || guard->thenBranch->body.size() < 2 || !EndsInBareReturn(guard->thenBranch) ||
                EndsInWrittenReturn(guard->thenBranch))
                return;
            guard->thenBranch->body.pop_back();
            guard->elseBranch = Fission::MakeShared<BlockStatementNode>();
            guard->elseBranch->body.push_back(chain);
            body.pop_back();
        }
    }

    // `if a then S end; return` with that return laid out ahead of S: the source left first, `if not a then return end; S`
    static void OpenGuard(std::vector<std::shared_ptr<Statement>> &body) {
        const auto closing = body.empty() ? nullptr : NodeCast<IfStatementNode>(body.back());
        const bool within = closing && closing->elseBranch && closing->elseBranch->body.size() == 1;
        const auto branch = within ? closing : body.size() < 2 ? nullptr : NodeCast<IfStatementNode>(body[body.size() - 2]);
        const auto exit = within ? closing->elseBranch->body.front() : body.empty() ? nullptr : body.back();
        const auto *left = NodeAs<ReturnStatementNode>(exit);
        if (!branch || !left || !left->returnValues.empty() || left->originPc < 0 || (branch->elseBranch && !within) || !branch->thenBranch ||
            branch->thenBranch->body.empty() || branch->thenBranch->body.front()->originPc <= left->originPc)
            return;
        if (!within)
            body.pop_back();
        branch->elseBranch.reset();
        branch->condition = Fission::Conditions::SpelledTest(Fission::Conditions::Inverted(branch->condition));
        const auto rest = std::exchange(branch->thenBranch, Fission::MakeShared<BlockStatementNode>());
        branch->thenBranch->body.push_back(exit);
        body.insert(body.end(), rest->body.begin(), rest->body.end());
        OpenGuard(body);
    }

    void FoldFunction(std::vector<std::shared_ptr<Statement>> &body) {
        Fold(body);
        OpenGuard(body);
        if (!body.empty())
            if (auto ret = NodeCast<ReturnStatementNode>(body.back()); ret && ret->returnValues.empty())
                body.pop_back();
        DropTailReturns(body);
        MergeTailGuards(body);
        OpenClosingElse(body);
    }

    // Sources put the return a chain of returning arms falls to after the chain far more often than in an `else`.
    static void OpenClosingElse(std::vector<std::shared_ptr<Statement>> &body) {
        const auto returns = [](const std::shared_ptr<BlockStatementNode> &arm) {
            const auto *last = arm && !arm->body.empty() ? NodeAs<ReturnStatementNode>(arm->body.back()) : nullptr;
            return last && !last->returnValues.empty();
        };
        auto *arm = body.empty() ? nullptr : NodeAs<IfStatementNode>(body.back());
        while (arm && returns(arm->thenBranch) && arm->elseBranch && arm->elseBranch->body.size() == 1) {
            const auto rest = arm->elseBranch->body.front();
            if (returns(arm->elseBranch)) {
                arm->elseBranch.reset();
                body.push_back(rest);
                return;
            }
            arm = NodeAs<IfStatementNode>(rest);
        }
    }

    // the variable an assignment gives one value, and that value
    struct Store {
        std::shared_ptr<Expression> target, value;
    };

    static std::optional<Store> AsStore(const std::shared_ptr<Statement> &s) {
        if (const auto *assignment = NodeAs<AssignmentStatementNode>(s)) {
            const auto *name = NodeAs<IdentifierExpressionNode>(assignment->left);
            const bool plain = name && name->identifier && assignment->right && assignment->extraLeft.empty() && assignment->extraRight.empty();
            return plain ? std::optional{Store{assignment->left, assignment->right}} : std::nullopt;
        }
        const auto store = NodeAs<VariableDeclarationNode>(s) ? std::nullopt : Fission::AsVariableStore(s);
        return store && !store->declares ? std::optional{Store{store->target, store->value}} : std::nullopt;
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
    // nested diamond -> `elseif`), the target and the folded value. `nested`: the then arm may be one too
    static std::optional<Store> AsChoice(const std::shared_ptr<Statement> &statement, const bool nested) {
        const auto *branch = NodeAs<IfStatementNode>(statement);
        if (!branch || !branch->condition || !branch->thenBranch || !branch->elseBranch)
            return std::nullopt;
        const auto otherwise = OnlyStmt(branch->elseBranch);
        const auto fallback = AsStore(otherwise);
        const auto choose = [](const auto &condition, const auto &yes, const auto &no) { return Fission::MakeShared<IfExpressionNode>(condition, yes, no); };
        const auto &body = branch->thenBranch->body;
        if (body.size() == 2 && fallback) {
            // `v = x; v = v or y` beside an arm storing that same `y` is the value arm of `c and x or y` the two paths share
            const auto first = AsStore(body[0]), second = AsStore(body[1]);
            const auto either = first && second ? Fission::Conditions::AsLogical(second->value, "or") : nullptr;
            const auto same = [](const auto &a, const auto &b) { return Fission::Conditions::SameOperand(a, b); };
            if (!either || !same(first->target, second->target) || !same(first->target, either->left) || !same(first->target, fallback->target) ||
                !same(either->right, fallback->value) ||
                DeclarationHoister::ExpressionMentions(either->right, NodeAs<IdentifierExpressionNode>(first->target)->identifier->name))
                return std::nullopt;
            const auto shared = Fission::MakeShared<BinaryExpressionNode>("or", first->value, either->right);
            return Store{first->target, choose(branch->condition, shared, fallback->value)};
        }
        const auto first = OnlyStmt(branch->thenBranch);
        const auto stored = AsStore(first);
        const auto taken = stored || !nested ? stored : AsChoice(first, true);
        const auto chosen = !taken ? std::nullopt : fallback ? fallback : AsChoice(otherwise, nested);
        if (!chosen || !Fission::Conditions::SameOperand(taken->target, chosen->target))
            return std::nullopt;
        if (const auto operand = Fission::Conditions::NotOperand(branch->condition); operand && !NodeAs<IfExpressionNode>(chosen->value))
            return Store{taken->target, choose(operand, chosen->value, taken->value)};
        return Store{taken->target, choose(branch->condition, taken->value, chosen->value)};
    }

    // `local v = <choice>; return v` closing a block returns the choice directly, and so does a list of values with one among them; a
    // `return` on a line of its own reads locals.
    static void InlineReturnedValue(std::vector<std::shared_ptr<Statement>> &stmts) {
        const auto ret = stmts.empty() ? nullptr : NodeCast<ReturnStatementNode>(stmts.back());
        const size_t count = ret ? ret->returnValues.size() : 0;
        if (count == 0 || ret->ownLine)
            return;
        // the first values can be the ones above it, with the others in place already
        size_t above = 0;
        while (above < count && above + 1 < stmts.size() && Fission::AsVariableStore(stmts[stmts.size() - 2 - above]))
            ++above;
        while (above > 0 && !Fission::Conditions::SameOperand(Fission::AsVariableStore(stmts[stmts.size() - 1 - above])->target, ret->returnValues.front()))
            --above;
        if (above == 0)
            return;
        const auto first = stmts.end() - 1 - static_cast<std::ptrdiff_t>(above);
        std::vector<std::shared_ptr<Expression>> values;
        const auto isChoice = [](const std::shared_ptr<Expression> &value) {
            return NodeCast<IfExpressionNode>(value) || Fission::Conditions::AsLogical(value, "and") || Fission::Conditions::AsLogical(value, "or");
        };
        bool chooses = std::any_of(ret->returnValues.begin() + static_cast<std::ptrdiff_t>(above), ret->returnValues.end(), isChoice);
        for (size_t at = 0; at < above; ++at) {
            const auto &statement = first[static_cast<std::ptrdiff_t>(at)];
            const auto local = Fission::AsVariableStore(statement);
            if (!local || !local->declares || (local->call && count == 1) || !Fission::Conditions::SameOperand(local->target, ret->returnValues[at]))
                return;
            const auto &name = std::static_pointer_cast<IdentifierExpressionNode>(local->target)->identifier;
            const auto mentions = [&](const auto &later) { return DeclarationHoister::Mentions(later, name->name); };
            if (count > 1 && ((!name->bTemporary && !name->bSynthetic && !ScopeAwareRenamer::IsGeneratedName(name->name)) ||
                              std::any_of(first + static_cast<std::ptrdiff_t>(at) + 1, stmts.end() - 1, mentions) ||
                              std::any_of(ret->returnValues.begin() + static_cast<std::ptrdiff_t>(above), ret->returnValues.end(), mentions)))
                return;
            chooses = chooses || isChoice(local->value);
            values.push_back(at + 1 == count ? Fission::AdjustedToOne(local->value) : local->value);
        }
        if (!chooses)
            return;
        values.insert(values.end(), ret->returnValues.begin() + static_cast<std::ptrdiff_t>(above), ret->returnValues.end());
        ret->returnValues = std::move(values);
        stmts.erase(first, stmts.end() - 1);
    }

    // Whether `body` does nothing but store to locals `ret` returns, on every path.
    static bool OnlyStoresReturned(std::span<const std::shared_ptr<Statement>> body, const ReturnStatementNode &ret) {
        return !body.empty() && std::ranges::all_of(body, [&](const std::shared_ptr<Statement> &statement) {
            if (const auto *branch = NodeAs<IfStatementNode>(statement))
                return branch->thenBranch && branch->elseBranch && OnlyStoresReturned(branch->thenBranch->body, ret) &&
                       OnlyStoresReturned(branch->elseBranch->body, ret);
            const auto *store = NodeAs<AssignmentStatementNode>(statement);
            return store && store->extraLeft.empty() && store->left->nodeKind == ASTNodeKind::IdentifierExpression &&
                   std::ranges::any_of(ret.returnValues, [&](const auto &value) { return Fission::Conditions::SameOperand(value, store->left); });
        });
    }

    // `if c then v = a; return v, w end; v = b; return v, w`: the compiler copies the one `return` behind an if/else into its arm
    static bool JoinReturns(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at) {
        auto &branch = static_cast<IfStatementNode &>(*stmts[at]);
        if (branch.elseBranch || !branch.thenBranch || branch.thenBranch->body.size() < 2 || at + 2 >= stmts.size())
            return false;
        auto &arm = branch.thenBranch->body;
        const auto left = NodeCast<ReturnStatementNode>(arm.back()), last = NodeCast<ReturnStatementNode>(stmts.back());
        if (!left || !last || left->ownLine || left->returnValues.empty() ||
            !std::ranges::equal(left->returnValues, last->returnValues, Fission::Conditions::SameOperand) ||
            !OnlyStoresReturned(std::span(arm).first(arm.size() - 1), *last) ||
            !OnlyStoresReturned(std::span(stmts).subspan(at + 1, stmts.size() - at - 2), *last))
            return false;
        arm.pop_back();
        branch.elseBranch = Fission::MakeShared<BlockStatementNode>();
        branch.elseBranch->body.assign(stmts.begin() + static_cast<std::ptrdiff_t>(at + 1), stmts.end() - 1);
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(at + 1), stmts.end() - 1);
        return true;
    }

    static std::shared_ptr<ReturnStatementNode> OnlyReturn(const std::shared_ptr<BlockStatementNode> &arm) {
        return arm && arm->body.size() == 1 ? NodeCast<ReturnStatementNode>(arm->body.front()) : nullptr;
    }

    static std::shared_ptr<ReturnStatementNode> SingleReturn(const std::shared_ptr<BlockStatementNode> &arm) {
        return arm && arm->body.size() == 1 ? ValueReturn(arm->body.front()) : nullptr;
    }

    // a returned local leaves from its own register unless it is the arm of a choice
    static std::shared_ptr<ReturnStatementNode> ValueReturn(const std::shared_ptr<Statement> &statement) {
        const auto ret = NodeCast<ReturnStatementNode>(statement);
        const auto local = ret && ret->returnValues.size() == 1 ? NodeCast<IdentifierExpressionNode>(ret->returnValues.front()) : nullptr;
        if (!ret || ret->returnValues.size() != 1 || ret->valueRegister < 0 ||
            (local && local->identifier && !local->identifier->bIsGlobal && !ret->copiesLocal && !ret->loadsUpvalue))
            return nullptr;
        return ret;
    }

    // Whether no `else` or `end` fits between the lines of two returned values: they are the arms of one expression
    static bool SharesLines(const IfStatementNode &branch, const ReturnStatementNode &yes, const Statement &no) {
        if (branch.sourceLine < 0 || yes.sourceLine < branch.sourceLine || no.sourceLine < 0)
            return false;
        return no.sourceLine == yes.sourceLine || (no.sourceLine == yes.sourceLine + 1 && yes.sourceLine > branch.sourceLine);
    }

    // `local v = a; if v then return v end; return d` closing a block, `d` being loaded over `v` where the test does not skip it, is
    // `return a or d`: while `v` is a local, what is returned instead of it has a register of its own
    static bool FoldDefault(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at) {
        const auto &branch = static_cast<const IfStatementNode &>(*stmts[at]);
        const auto yes = OnlyReturn(branch.thenBranch), no = branch.elseBranch ? OnlyReturn(branch.elseBranch) : NodeCast<ReturnStatementNode>(stmts.back());
        const auto local = at > 0 ? Fission::AsVariableStore(stmts[at - 1]) : std::nullopt;
        if (!yes || !no || !local || !local->declares || yes->returnValues.size() != 1 || no->returnValues.size() != 1 || yes->valueRegister < 0 ||
            yes->valueRegister != no->valueRegister || yes->originPc < 0 || no->originPc < 0)
            return false;
        const auto inner = Fission::Conditions::NotOperand(branch.condition);
        const bool first = Fission::Conditions::SameOperand(local->target, yes->returnValues.front());
        const auto &kept = first ? *yes : *no, &loaded = first ? *no : *yes;
        if (!Fission::Conditions::SameOperand(local->target, inner ? inner : branch.condition) ||
            !Fission::Conditions::SameOperand(local->target, kept.returnValues.front()) || loaded.originPc >= kept.originPc ||
            DeclarationHoister::ExpressionMentions(
                loaded.returnValues.front(), std::static_pointer_cast<IdentifierExpressionNode>(local->target)->identifier->name
            ))
            return false;
        auto folded = Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{
            Fission::MakeShared<BinaryExpressionNode>(first == !inner ? "or" : "and", local->value, loaded.returnValues.front())
        });
        folded->valueRegister = kept.valueRegister;
        folded->originPc = kept.originPc;
        folded->sourceLine = kept.sourceLine;
        stmts.resize(at - 1);
        stmts.push_back(folded);
        return true;
    }

    // two returns of the same first values, made before the test between them: `return a, if c then b else d`
    static bool ChoosesLast(const ReturnStatementNode &yes, const ReturnStatementNode &no) {
        const auto &left = yes.returnValues, &right = no.returnValues;
        return left.size() > 1 && left.size() == right.size() && yes.firstValue.first >= 0 && yes.firstValue == no.firstValue &&
               std::equal(left.begin(), left.end() - 1, right.begin(), Fission::Conditions::SameArm);
    }

    // `local v = if c then a else b; return v`: the arm a jump leaves returns at once, on the line of the choice, and the other makes `v`
    static bool FoldReturnedLocal(std::vector<std::shared_ptr<Statement>> &stmts, const size_t at) {
        const auto &branch = static_cast<const IfStatementNode &>(*stmts[at]);
        const bool trailing = !branch.elseBranch && at + 3 == stmts.size();
        if (!trailing && (!branch.elseBranch || at + 1 != stmts.size()))
            return false;
        const auto pair = [](const std::shared_ptr<BlockStatementNode> &arm) { return arm && arm->body.size() == 2; };
        const bool kept = trailing || pair(branch.elseBranch);
        if (!kept && !pair(branch.thenBranch))
            return false;
        const auto &arm = trailing ? stmts : kept ? branch.elseBranch->body : branch.thenBranch->body;
        const auto left = SingleReturn(kept ? branch.thenBranch : branch.elseBranch);
        const auto last = NodeCast<ReturnStatementNode>(arm.back());
        const auto local = NodeCast<VariableDeclarationNode>(arm[arm.size() - 2]);
        if (!left || left->ownLine || !last || !local || !local->value || local->bExported || !local->extraIdentifiers.empty() ||
            last->returnValues.size() != 1 || !Fission::Conditions::SameOperand(local->identifier, last->returnValues.front()) ||
            local->declRegister != left->valueRegister || !last->ownLine || !SharesLines(branch, *left, *local))
            return false;
        auto &yes = left->returnValues.front(), &no = local->value;
        local->value = Fission::MakeShared<IfExpressionNode>(branch.condition, kept ? yes : no, kept ? no : yes);
        stmts.resize(at);
        stmts.push_back(local);
        stmts.push_back(last);
        return true;
    }

    // `return if c then a else b` tests in a temporary above the returned register, or copies a local it chooses, or stands on one line;
    // the statement form does none of these
    static void FoldReturnChoice(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = stmts.size(); i-- > 0;) {
            const auto ifStmt = NodeCast<IfStatementNode>(stmts[i]);
            const bool trailing = ifStmt && !ifStmt->elseBranch && i + 2 == stmts.size();
            if (ifStmt && JoinReturns(stmts, i))
                continue;
            if (ifStmt && (((trailing || i + 1 == stmts.size()) && FoldDefault(stmts, i)) || FoldReturnedLocal(stmts, i)))
                continue;
            auto yes = ifStmt ? SingleReturn(ifStmt->thenBranch) : nullptr;
            auto no = trailing ? ValueReturn(stmts.back()) : ifStmt ? SingleReturn(ifStmt->elseBranch) : nullptr;
            // one instruction returning either of two values returns an expression
            const auto first = ifStmt ? OnlyReturn(ifStmt->thenBranch) : nullptr;
            const auto second = trailing ? NodeCast<ReturnStatementNode>(stmts.back()) : ifStmt ? OnlyReturn(ifStmt->elseBranch) : nullptr;
            if (first && second && ChoosesLast(*first, *second)) {
                auto values = first->returnValues;
                values.back() = Fission::MakeShared<IfExpressionNode>(ifStmt->condition, values.back(), second->returnValues.back());
                stmts[i] = StandingFor(stmts[i], Fission::MakeShared<ReturnStatementNode>(std::move(values)));
                if (trailing)
                    stmts.pop_back();
                continue;
            }
            const bool shared = first && second && first->originPc >= 0 && second->originPc >= 0 && first->valueRegister >= 0 &&
                                first->returnValues.size() == 1 && second->returnValues.size() == 1 && first->originPc == second->originPc;
            if (shared) {
                yes = first;
                no = second;
            }
            if (!yes || !no || no->valueRegister != yes->valueRegister ||
                (!shared && ifStmt->conditionTemp <= yes->valueRegister && !yes->copiesLocal && !no->copiesLocal && !SharesLines(*ifStmt, *yes, *no)))
                continue;
            std::shared_ptr<Expression> value = Fission::MakeShared<IfExpressionNode>(ifStmt->condition, yes->returnValues.front(), no->returnValues.front());
            // `c and (a or b) or b`
            if (const auto either = shared ? Fission::Conditions::AsLogical(yes->returnValues.front(), "or") : nullptr;
                either && Fission::Conditions::SameArm(either->right, no->returnValues.front()))
                value = Fission::MakeShared<BinaryExpressionNode>(
                    "or", Fission::MakeShared<BinaryExpressionNode>("and", ifStmt->condition, either->left), no->returnValues.front()
                );
            auto folded = Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{value});
            folded->valueRegister = yes->valueRegister;
            folded->originPc = yes->originPc;
            folded->sourceLine = yes->sourceLine;
            stmts[i] = folded;
            if (trailing)
                stmts.pop_back();
        }
        // `if c then return a else return <choice> end` reads as a guard ahead of the choice
        const auto guard = stmts.empty() ? nullptr : NodeCast<IfStatementNode>(stmts.back());
        const auto last = guard ? SingleReturn(guard->elseBranch) : nullptr;
        if (last && SingleReturn(guard->thenBranch) && NodeAs<IfExpressionNode>(last->returnValues.front())) {
            guard->elseBranch.reset();
            stmts.push_back(last);
        }
    }

    // `local t = true; if not (a < b) then t = if c == d then true else false end; v = t` is `v = a < b or c == d`
    static void FoldBooleanOrValue(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &until) {
        // each fold erases two statements before every later tail, so tail index i was i + 2 * folded
        std::optional<std::unordered_map<std::string, size_t>> lastMention;
        size_t folded = 0;
        for (size_t i = 0; i + 2 < stmts.size(); ++i) {
            const auto decl = NodeCast<VariableDeclarationNode>(stmts[i]);
            const auto temp = decl ? NodeCast<IdentifierExpressionNode>(decl->identifier) : nullptr;
            const auto initial = decl ? AsLiteral<BooleanLiteralNode>(decl->value) : nullptr;
            const auto guard = NodeCast<IfStatementNode>(stmts[i + 1]);
            const auto first = guard ? NodeCast<BinaryExpressionNode>(Fission::Conditions::NotOperand(guard->condition)) : nullptr;
            if (!temp || !temp->identifier || temp->identifier->bIsGlobal || !initial || !initial->value || decl->type || decl->bExported ||
                !decl->extraIdentifiers.empty() || !guard || guard->elseBranch || !guard->thenBranch || guard->thenBranch->body.size() != 1 || !first ||
                !Fission::Conditions::IsComparison(first->op))
                continue;

            const auto stored = AsStore(guard->thenBranch->body.front()), copied = AsStore(stmts[i + 2]);
            const std::string branchName = temp->identifier->name;
            if (!stored || !copied || !Fission::Conditions::SameOperand(decl->identifier, stored->target) ||
                !Fission::Conditions::SameOperand(decl->identifier, copied->value) ||
                Fission::Conditions::SameOperand(decl->identifier, copied->target) || DeclarationHoister::ExpressionMentions(until, branchName))
                continue;
            const auto choice = NodeCast<IfExpressionNode>(stored->value);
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
            destination->right = Fission::MakeShared<BinaryExpressionNode>("or", first, yes->value ? second : Fission::Conditions::Negated(second));
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i), stmts.begin() + static_cast<std::ptrdiff_t>(i + 2));
            ++folded;
        }
    }

    // `until`: the test of the repeat whose body this is, which sees its locals
    void Fold(std::vector<std::shared_ptr<Statement>> &stmts, const std::shared_ptr<Expression> &until = nullptr) {
        // Fold at THIS level first (top-down): AsChoice must see the raw nested `if` in an else arm to
        // build the `elseif` chain; recursing first would rewrite it out from under the detection.
        FoldLevel(stmts);
        // Folded nodes have no remaining block children.
        for (auto &s : stmts)
            FoldChildren(s);
        // Arms that just folded can complete an enclosing diamond.
        FoldLevel(stmts);
        InlineReturnedValue(stmts);
        FoldBooleanOrValue(stmts, until);
        FoldReturnChoice(stmts);
    }

    // a bare `local` the bytecode loads nil into keeps arms that store to it as statements; arms that declare were lifted apart from it
    static bool AssignsArms(const std::shared_ptr<IfStatementNode> &ifStmt) {
        return ifStmt->thenBranch && !ifStmt->thenBranch->body.empty() && NodeCast<AssignmentStatementNode>(ifStmt->thenBranch->body.back());
    }

    // `v = v or b` right after `local v = <choice>` is the next step of the value: `local v = (<choice>) or b`
    static std::shared_ptr<Expression>
    TakeSteps(std::shared_ptr<Expression> value, const std::shared_ptr<Expression> &target, std::vector<std::shared_ptr<Statement>> &stmts, size_t next) {
        while (next < stmts.size()) {
            const auto step = AsStore(stmts[next]);
            const auto *logical = step ? NodeAs<BinaryExpressionNode>(step->value) : nullptr;
            if (!logical || (logical->op != "or" && logical->op != "and") || !Fission::Conditions::SameOperand(step->target, target) ||
                !Fission::Conditions::SameOperand(logical->left, target) ||
                DeclarationHoister::ExpressionMentions(logical->right, NodeAs<IdentifierExpressionNode>(target)->identifier->name))
                break;
            value = Fission::MakeShared<BinaryExpressionNode>(logical->op, value, logical->right);
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(next));
        }
        return value;
    }

    // whether a line fits between two arms, the `else` of a statement
    static bool WrittenApart(const IfStatementNode &branch) {
        const auto apart = [](const std::shared_ptr<BlockStatementNode> &arm) { return arm && arm->linesBehind >= 2; };
        if (apart(branch.thenBranch) || apart(branch.elseBranch))
            return true;
        const auto next = branch.elseBranch && branch.elseBranch->body.size() == 1 ? NodeCast<IfStatementNode>(branch.elseBranch->body.front()) : nullptr;
        return next && WrittenApart(*next);
    }

    // an `elseif` chain with no lines to tell: a variable already there takes its values as statements
    static bool ChainsUnlined(const IfStatementNode &branch) {
        return branch.thenBranch && branch.thenBranch->linesBehind < 0 && branch.elseBranch && branch.elseBranch->body.size() == 1 &&
               NodeAs<IfStatementNode>(branch.elseBranch->body.front());
    }

    // the later links of such a chain
    std::unordered_set<std::shared_ptr<Statement>> m_links;

    // tests nested deeper than read well in one expression stay statements, all of them
    void KeepNest(const std::shared_ptr<IfStatementNode> &statement) {
        constexpr size_t kDeepest = 6, kMostTests = 1024;
        if (m_links.contains(statement))
            return;
        std::vector<std::pair<std::shared_ptr<Statement>, size_t>> tests{{statement, 0}};
        bool deep = false;
        for (size_t at = 0; at < tests.size() && tests.size() < kMostTests; ++at) {
            const auto [test, depth] = tests[at];
            const auto &branch = static_cast<const IfStatementNode &>(*test);
            if (const auto then = OnlyStmt(branch.thenBranch); NodeAs<IfStatementNode>(then))
                tests.emplace_back(then, depth + 1);
            if (const auto otherwise = OnlyStmt(branch.elseBranch); NodeAs<IfStatementNode>(otherwise))
                tests.emplace_back(otherwise, depth);
            deep = deep || depth >= kDeepest;
        }
        if (deep)
            for (const auto &[test, depth] : tests)
                m_links.insert(test);
    }

    void KeepLinks(const std::shared_ptr<IfStatementNode> &statement) {
        const auto &branch = *statement;
        if (!ChainsUnlined(branch) || branch.thenBranch->body.empty())
            return;
        const auto storesWithNext = [&] {
            // an arm still ending in a choice is yet to fold
            const auto next = NodeAs<IfStatementNode>(branch.thenBranch->body.back()) ? std::nullopt : AsChoice(branch.elseBranch->body.front(), false);
            return next && std::ranges::any_of(branch.thenBranch->body, [&](const auto &statement) {
                       const auto stored = AsStore(statement);
                       return stored && Fission::Conditions::SameOperand(stored->target, next->target);
                   });
        };
        if (m_links.contains(statement) || storesWithNext())
            m_links.insert(branch.elseBranch->body.front());
    }

    // `v = a; if not v then <a choice of v> end` is `v = a or (<choice>)`, whatever the choice calls
    static void FoldGuarded(const std::shared_ptr<Statement> &before, IfStatementNode &guard) {
        const auto first = Fission::AsVariableStore(before);
        const auto body = guard.elseBranch ? nullptr : OnlyStmt(guard.thenBranch);
        const auto choice = first && body ? AsChoice(body, false) : std::nullopt;
        if (!choice || !Fission::Conditions::SameOperand(first->target, choice->target))
            return;
        const auto inner = Fission::Conditions::NotOperand(guard.condition);
        const auto &branch = static_cast<const IfStatementNode &>(*body);
        if (Fission::Conditions::SameOperand(inner ? inner : guard.condition, choice->target) && !WrittenApart(branch) && !ChainsUnlined(branch))
            guard.thenBranch->body.front() =
                StandingFor(body, Fission::MakeShared<AssignmentStatementNode>(choice->target, Fission::Conditions::Simplify(choice->value)));
    }

    void FoldLevel(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (size_t i = 0; i < stmts.size(); ++i) {
            Fission::CheckDecompileDeadline();
            auto ifStmt = NodeCast<IfStatementNode>(stmts[i]);
            if (!ifStmt)
                continue;
            KeepLinks(ifStmt);
            KeepNest(ifStmt);
            if (m_links.contains(ifStmt))
                continue;
            if (i > 0)
                FoldGuarded(stmts[i - 1], *ifStmt);
            // Merge with an immediately-preceding bare `local <name>` -> `local <name> = <ifexpr>`.
            const auto decl = i > 0 ? NodeCast<VariableDeclarationNode>(stmts[i - 1]) : nullptr;
            const bool empty = decl && !decl->value && !decl->bExported && decl->extraIdentifiers.empty();
            // a source `local` ahead of its arms loads nil; without that load they are one expression, however deep they nest
            const auto choice = AsChoice(ifStmt, empty && decl->declRegister < 0);
            if (!choice)
                continue;
            const auto value = Fission::Conditions::Simplify(choice->value);
            const bool bare = empty && Fission::Conditions::SameOperand(decl->identifier, choice->target);
            const auto *name = bare ? NodeAs<IdentifierExpressionNode>(decl->identifier) : nullptr;
            // a value ahead of the arms is the variable's first one
            const bool valued = decl && decl->value && decl->extraIdentifiers.empty() && Fission::Conditions::SameOperand(decl->identifier, choice->target);
            const bool held = (valued || (name && name->identifier->bHeldRegister)) && AssignsArms(ifStmt);
            if (name && !held) {
                const auto &spelled = name->identifier->name;
                // no instruction loads a hoisted declaration, so what is read under its name ahead of the first store is the one it hides
                const auto readsHidden = [&] {
                    return decl->declRegister < 0 && std::any_of(stmts.begin(), stmts.begin() + static_cast<std::ptrdiff_t>(i - 1), [&](const auto &earlier) {
                               return Fission::DeclaresName(earlier, spelled);
                           });
                };
                if (!DeclarationHoister::ExpressionMentions(value, spelled) || readsHidden()) {
                    stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i));
                    stmts[i - 1] =
                        StandingFor(ifStmt, Fission::MakeShared<VariableDeclarationNode>(decl->identifier, TakeSteps(value, decl->identifier, stmts, i)));
                    --i;
                    continue;
                }
            }
            // Standalone diamond -> `<name> = <ifexpr>` (a reassignment expressed as an if-expression); arms that call
            // stay statements, as a chain assigning an existing local reads; a duplicated arm collapsing into and/or was one expression
            if (held || (ifStmt->thenBranch->linesBehind < 0 && NodeCast<IfExpressionNode>(value) && Calls(value)) || WrittenApart(*ifStmt) ||
                ChainsUnlined(*ifStmt))
                continue;
            stmts[i] = StandingFor(ifStmt, Fission::MakeShared<AssignmentStatementNode>(choice->target, value));
        }
    }

    void FoldChildren(const std::shared_ptr<Statement> &s) {
        if (auto fdn = NodeCast<FunctionDeclarationNode>(s)) {
            if (fdn->lpFunctionBody)
                FoldFunction(fdn->lpFunctionBody->body);
            return;
        }
        ForEachStatementExpression(s, [&](const std::shared_ptr<Expression> &expr) { FoldExpression(expr); });
        const auto *repeat = NodeAs<RepeatStatementNode>(s);
        const auto *branch = NodeAs<IfStatementNode>(s);
        ForEachChildBlock(s, [&](std::vector<std::shared_ptr<Statement>> &body) {
            Fold(body, repeat ? repeat->condition : nullptr);
            // an arm of a chain keeps the else that goes on it
            if (!branch || !branch->elseBranch || &body != &branch->elseBranch->body || body.size() != 1)
                OpenClosingElse(body);
        });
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
