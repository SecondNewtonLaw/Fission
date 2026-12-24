//
// Created by Dottik on 22/12/2026.
//

// The end of a block that only chooses one variable's value, each way through it closing with a copy of the same statements, is one
// expression ahead of one copy: `v = a; if v then return v end; v = b; return v` is `return a or b`.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Fission {

class TailValueRewriter : public ScopedRewriter {
  public:
    using ScopedRewriter::ScopedRewriter;

  protected:
    enum class TailFold : uint8_t {
        // values the program stores as such
        Stores,
        // and, in the arms of an `if`, the results of call statements
        Results,
        // only `return a and b`
        Conjunctions,
    };

    // Folds the block from statement `at` to its end. False, with nothing changed, when it is anything else.
    bool FoldTail(std::vector<std::shared_ptr<Statement>> &statements, const size_t at, const TailFold fold) {
        Walk walk;
        const auto *branch = NodeAs<IfStatementNode>(statements[at]);
        if (!statements[at] || (branch && fold == TailFold::Conjunctions))
            return false;
        const auto *declaration = NodeAs<VariableDeclarationNode>(statements[at]);
        walk.results = branch && fold == TailFold::Results;
        if (branch) {
            walk.variable = ChosenIn(*branch, walk.results);
            if (!walk.variable || (!TestedIn(branch->thenBranch, walk.variable, 0) && !TestedIn(branch->elseBranch, walk.variable, 0)))
                return false;
        } else {
            const auto *test = at + 1 < statements.size() ? NodeAs<IfStatementNode>(statements[at + 1]) : nullptr;
            const auto store = test ? AsVariableStore(statements[at]) : std::nullopt;
            if (!store || store->call || !RunsWhenTruthy(test->condition, store->target))
                return false;
            walk.variable = store->target;
            walk.declared = store->declares;
        }
        const std::string name = *LocalName(walk.variable);
        const auto bare = at > 0 ? NodeCast<VariableDeclarationNode>(statements[at - 1]) : nullptr;
        const bool hoisted = bare && !bare->value && !bare->bExported && bare->extraIdentifiers.empty() && SameVariable(bare->identifier, walk.variable);
        if (!hoisted && !declaration && !IsPrivate(walk.variable))
            return false;
        if (branch && !ClosesWith(walk, *branch, std::span{statements}.subspan(at + 1), name))
            return false;

        const auto found = Follow(walk, Code{std::span{statements}.subspan(at), nullptr, walk.variable}, nullptr, Truth::Unknown, 0);
        if (!found || walk.tests == 0 || !walk.ending || !Unshared(found->value, NextVisitStamp()))
            return false;
        if (walk.chooses && (!branch || !branch->elseBranch || branch->elseBranch->body.empty()))
            return false;

        const auto value = WithoutFalse(found->value);
        // the block's own last statements can stay where they are
        const auto rest = walk.ending->statements;
        const size_t restAt = !rest.empty() && &rest.back() == &statements.back() ? static_cast<size_t>(rest.data() - statements.data()) : 0;
        const bool inPlace = restAt > at && std::ranges::find_if(rest, Leaves) == std::prev(rest.end());
        std::vector<std::shared_ptr<Statement>> ending;
        if (inPlace)
            ending.assign(rest.begin(), rest.begin() + static_cast<std::ptrdiff_t>((std::min)(rest.size(), size_t{3})));
        else
            for (auto way = *walk.ending; ending.empty() || !Leaves(ending.back());)
                ending.push_back(*Next(way));
        const bool reads = DeclarationHoister::ExpressionMentions(value, name);
        const auto *closing = NodeAs<ReturnStatementNode>(ending.front());
        const auto *returned = closing && closing->returnValues.size() == 1 ? LocalName(closing->returnValues.front()) : nullptr;
        if (fold == TailFold::Conjunctions && (!returned || *returned != name || !Conditions::AsLogical(value, "and")))
            return false;

        const auto first = statements.begin() + static_cast<std::ptrdiff_t>(at);
        const auto dropDeclaration = [&] {
            if (hoisted && !reads && !DeclarationHoister::ExpressionMentions(m_tailScopeExpr, name))
                statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(at) - 1);
        };
        if (returned && *returned == name) {
            statements.erase(first, statements.end());
            statements.push_back(MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{AdjustedToOne(value)}));
            dropDeclaration();
            return true;
        }
        if (auto *slot = ending.size() == 2 && IsBareReturn(ending.back()) ? ArgumentSlot(ending.front(), name) : nullptr;
            slot && Model().CanMoveInto(value, {}, ending.front(), *slot)) {
            *slot = AdjustedToOne(value);
            statements.erase(first, statements.end());
            statements.push_back(ending.front());
            if (!IsFunctionBody(statements))
                statements.push_back(ending.back());
            dropDeclaration();
            return true;
        }
        if (hoisted && reads)
            return false;
        auto kept = statements[at];
        if (hoisted)
            bare->value = value;
        else if (declaration)
            std::static_pointer_cast<VariableDeclarationNode>(kept)->value = value;
        else
            kept = MakeShared<AssignmentStatementNode>(walk.variable, value);
        const size_t from = hoisted ? at : at + 1;
        if (inPlace) {
            statements[at] = std::move(kept);
            statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(from), statements.begin() + static_cast<std::ptrdiff_t>(restAt));
            return true;
        }
        statements.resize(at);
        if (!hoisted)
            statements.push_back(std::move(kept));
        statements.insert(statements.end(), ending.begin(), ending.end());
        return true;
    }

    // Folds all that gives the proven temporary declared at `at` its value into the declaration: no statement of the source did.
    bool FoldTemporary(std::vector<std::shared_ptr<Statement>> &statements, const size_t at) {
        auto *declaration = NodeAs<VariableDeclarationNode>(statements[at]);
        const auto *name = declaration ? NodeAs<IdentifierExpressionNode>(declaration->identifier) : nullptr;
        if (!name || !name->identifier || !name->identifier->bTemporary || declaration->bExported || !declaration->extraIdentifiers.empty())
            return false;
        size_t end = at + 1;
        const auto gives = [&](const std::shared_ptr<Statement> &statement) {
            const auto store = AsVariableStore(statement);
            return NodeAs<IfStatementNode>(statement) ? DeclarationHoister::Mentions(statement, name->identifier->name)
                                                      : store && !store->declares && SameVariable(store->target, declaration->identifier);
        };
        bool branches = false;
        for (; end < statements.size() && gives(statements[end]); ++end)
            branches = branches || NodeAs<IfStatementNode>(statements[end]);
        if (!branches || end == statements.size())
            return false;
        Walk walk;
        walk.variable = declaration->identifier;
        walk.results = true;
        walk.ending = Code{std::span{statements}.subspan(end), nullptr, walk.variable};
        const auto found = Follow(walk, Code{std::span{statements}.subspan(at + 1), nullptr, walk.variable}, declaration->value, Truth::Unknown, 0);
        if (!found || !Unshared(found->value, NextVisitStamp()) || DeclarationHoister::ExpressionMentions(found->value, name->identifier->name))
            return false;
        declaration->value = WithoutFalse(found->value);
        statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(at) + 1, statements.begin() + static_cast<std::ptrdiff_t>(end));
        return true;
    }

    // Rendered text is only an equality key. Forget it whenever a statement changed.
    void ForgetText() { m_rendered.clear(); }

    std::string_view TextOf(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return {};
        auto &[pinned, text] = m_rendered[statement.get()];
        if (!pinned) {
            SourceGenerator generator;
            generator.bOmitInformationalComments = true;
            statement->Accept(&generator);
            text = generator.buffer.str();
            pinned = statement;
        }
        return text;
    }

    bool SameText(const std::vector<std::shared_ptr<Statement>> &a, const std::vector<std::shared_ptr<Statement>> &b) {
        return SameText(Code{a, nullptr, nullptr}, Code{b, nullptr, nullptr});
    }

  private:
    static constexpr uint32_t kDeepest = 64, kFuel = 4096;

    enum class Truth : uint8_t { Unknown, Truthy, Falsy };

    // what is left to run: the end of a block, then what follows the block
    struct Code {
        std::span<const std::shared_ptr<Statement>> statements;
        const Code *after = nullptr;
        // what the variable's name means there
        std::shared_ptr<Expression> variable;
    };

    // Steps to the next statement; null where the code ends or the name comes to mean another variable.
    const std::shared_ptr<Statement> *Next(Code &code) const {
        if (!StepIn(code))
            return nullptr;
        const auto &statement = code.statements.front();
        code.statements = code.statements.subspan(1);
        return &statement;
    }

    bool StepIn(Code &code) const {
        while (code.statements.empty()) {
            if (!code.after || !SameVariable(code.variable, code.after->variable))
                return false;
            code = *code.after;
        }
        return true;
    }

    // Whether both print alike up to where they leave. Statements render one after another, so the texts are compared piecewise.
    bool SameText(Code a, Code b) {
        std::string_view left, right;
        bool leftDone = false, rightDone = false;
        const auto fill = [&](Code &code, std::string_view &text, bool &done) {
            while (text.empty() && !done) {
                const auto *statement = Next(code);
                done = !statement || Leaves(*statement);
                if (statement)
                    text = TextOf(*statement);
            }
        };
        while (true) {
            if (left.empty() && right.empty() && !leftDone && !rightDone && a.statements.data() == b.statements.data() &&
                a.statements.size() == b.statements.size() && a.after == b.after)
                return true;
            fill(a, left, leftDone);
            fill(b, right, rightDone);
            const size_t length = std::min(left.size(), right.size());
            if (length == 0)
                return left.empty() && right.empty();
            if (left.substr(0, length) != right.substr(0, length))
                return false;
            left.remove_prefix(length);
            right.remove_prefix(length);
        }
    }

    struct Walk {
        std::shared_ptr<Expression> variable;
        // what every way comes to once the variable is chosen, up to where it leaves
        std::optional<Code> ending;
        std::deque<Code> open;
        uint32_t tests = 0, fuel = kFuel;
        bool results = false;
        // the value needs an `if` expression
        bool chooses = false;
        // the walk starts at the variable's declaration, whose own operands call straight into it
        bool declared = false;
    };

    // the value the variable has at the ending; `kept`: the one it had already
    struct Reached {
        std::shared_ptr<Expression> value;
        bool kept = false;
    };

    // an operand, joined to all that follows by `and` or by `or`
    struct Term {
        std::shared_ptr<Expression> value;
        bool conjunction = false;
    };

    // the statement is kept, so that its address cannot come to stand for another
    std::unordered_map<const Statement *, std::pair<std::shared_ptr<Statement>, std::string>> m_rendered;

    // The argument of a call statement that is the variable, or a key that is, when the call names it nowhere else.
    static std::shared_ptr<Expression> *ArgumentSlot(const std::shared_ptr<Statement> &statement, const std::string &name) {
        const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
        auto *call = wrapped ? NodeAs<CallExpressionNode>(wrapped->expression) : nullptr;
        auto *method = wrapped ? NodeAs<NameCallExpressionNode>(wrapped->expression) : nullptr;
        if ((!call && !method) || !(call ? call->rets : method->rets).empty() ||
            DeclarationHoister::ExpressionMentions(call ? call->callee : method->calledOn, name))
            return nullptr;
        std::shared_ptr<Expression> *slot = nullptr;
        for (auto &argument : call ? call->arguments : method->arguments) {
            if (!DeclarationHoister::ExpressionMentions(argument, name))
                continue;
            auto *index = NodeAs<IndexExpressionNode>(argument);
            auto &place = index ? index->right : argument;
            const auto *found = LocalName(place);
            if (slot || !found || *found != name || (index && DeclarationHoister::ExpressionMentions(index->left, name)))
                return nullptr;
            slot = &place;
        }
        return slot;
    }

    static bool Leaves(const std::shared_ptr<Statement> &statement) {
        return statement && (statement->nodeKind == ASTNodeKind::ReturnExpression || statement->nodeKind == ASTNodeKind::BreakStatement ||
                             statement->nodeKind == ASTNodeKind::ContinueStatement);
    }

    static bool IsBareReturn(const std::shared_ptr<Statement> &statement) {
        const auto *closing = NodeAs<ReturnStatementNode>(statement);
        return closing && closing->returnValues.empty();
    }

    // which value of the variable runs the `then` of a test of it alone; none for any other test
    std::optional<bool> RunsWhenTruthy(const std::shared_ptr<Expression> &condition, const std::shared_ptr<Expression> &variable) const {
        if (SameVariable(condition, variable))
            return true;
        const auto operand = Conditions::NotOperand(condition);
        return operand && SameVariable(operand, variable) ? std::optional{false} : std::nullopt;
    }

    static std::shared_ptr<Expression> ChosenIn(const IfStatementNode &branch, const bool results) {
        for (const auto &arm : {branch.thenBranch, branch.elseBranch})
            if (arm && !arm->body.empty())
                if (const auto store = AsVariableStore(arm->body.front()); store && (results || !store->call) && !store->declares)
                    return store->target;
        return nullptr;
    }

    bool TestedIn(const std::shared_ptr<BlockStatementNode> &block, const std::shared_ptr<Expression> &variable, const uint32_t depth) const {
        return block && depth < kDeepest && std::ranges::any_of(block->body, [&](const std::shared_ptr<Statement> &statement) {
            const auto *branch = NodeAs<IfStatementNode>(statement);
            return branch && (RunsWhenTruthy(branch->condition, variable) || TestedIn(branch->thenBranch, variable, depth + 1) ||
                              TestedIn(branch->elseBranch, variable, depth + 1));
        });
    }

    // Whether `code` leaves in the end, reading the variable before long.
    bool ClosesReading(Code code, const std::string &name) const {
        Code last = code;
        while (StepIn(last) && !Leaves(last.statements.back()))
            last.statements = {};
        if (last.statements.empty())
            return false;
        constexpr int kSoon = 256;
        for (int read = 0; read < kSoon; ++read) {
            const auto *statement = Next(code);
            if (!statement || DeclarationHoister::Mentions(*statement, name))
                return statement != nullptr;
            if (Leaves(*statement))
                return false;
        }
        return false;
    }

    // Takes for the ending what follows the branch, or what follows the store its `then` opens with.
    bool ClosesWith(Walk &walk, const IfStatementNode &branch, std::span<const std::shared_ptr<Statement>> after, const std::string &name) const {
        if (after.empty() && branch.thenBranch && !branch.thenBranch->body.empty() && AsVariableStore(branch.thenBranch->body.front()))
            after = std::span<const std::shared_ptr<Statement>>{branch.thenBranch->body}.subspan(1);
        if (after.empty())
            return true;
        walk.ending = Code{after, nullptr, walk.variable};
        return ClosesReading(*walk.ending, name);
    }

    // Whether `code` is the ending. The first piece of code asked about, if nothing said what the ending is, becomes it.
    bool IsEnding(Walk &walk, Code code) {
        if (!StepIn(code))
            return false;
        if (walk.ending)
            return SameText(code, *walk.ending);
        if (!ClosesReading(code, *LocalName(walk.variable)))
            return false;
        walk.ending = std::move(code);
        return true;
    }

    // The store of `statement` to the variable, or to a new one that takes its name over.
    std::optional<VariableStore> StoreTo(const Walk &walk, const std::shared_ptr<Statement> &statement, const std::shared_ptr<Expression> &variable) const {
        auto store = AsVariableStore(statement);
        if (!store || (store->call && !walk.results) || *LocalName(store->target) != *LocalName(variable) ||
            (!store->declares && !SameVariable(store->target, variable)))
            return std::nullopt;
        return store;
    }

    // a boolean `c or false` that no `and` ahead of it calls for
    static std::shared_ptr<Expression> WithoutFalse(const std::shared_ptr<Expression> &value) {
        const auto either = Conditions::AsLogical(value, "or");
        const auto last = either ? AsLiteral<BooleanLiteralNode>(either->right) : nullptr;
        return last && !last->value && Conditions::IsBoolean(either->left) && !Conditions::AsLogical(either->left, "and") ? either->left : value;
    }

    static std::shared_ptr<Expression> Chain(const std::vector<Term> &terms, const std::shared_ptr<Expression> &last) {
        std::vector<std::shared_ptr<Expression>> run{terms.empty() ? last : WithoutFalse(last)};
        bool conjunction = false;
        const auto join = [&] {
            auto chain = run.back();
            for (size_t at = run.size() - 1; at-- > 0;)
                chain = MakeShared<BinaryExpressionNode>(conjunction ? "and" : "or", chain, run[at]);
            run.assign(1, chain);
        };
        for (size_t at = terms.size(); at-- > 0;) {
            if (terms[at].conjunction != conjunction)
                join();
            conjunction = terms[at].conjunction;
            run.push_back(terms[at].value);
        }
        join();
        return run.front();
    }

    // `if condition then yes else no` as `and` and `or` alone, where the arms share what makes that exact or one is what the test left; null
    // elsewhere
    static std::shared_ptr<Expression>
    Merged(const std::shared_ptr<Expression> &condition, const std::shared_ptr<Expression> &yes, const std::shared_ptr<Expression> &no) {
        const auto taken = AsLiteral<BooleanLiteralNode>(yes), otherwise = AsLiteral<BooleanLiteralNode>(no);
        if (const auto operand = Conditions::NotOperand(condition)) {
            if (auto merged = Merged(operand, no, yes))
                return merged;
            // `x and true or false` jumps; `not not x` is two operations
            if (taken && otherwise && !taken->value && otherwise->value)
                return nullptr;
        }
        if (auto merged = Conditions::Simplify(MakeShared<IfExpressionNode>(condition, yes, no)); !NodeAs<IfExpressionNode>(merged))
            return merged;
        if ((!taken && !otherwise) || !Conditions::IsBoolean(condition))
            return nullptr;
        const bool left = taken ? taken->value : !otherwise->value;
        if (!left && Conditions::NotOperand(condition))
            return nullptr;
        return MakeShared<BinaryExpressionNode>(
            (taken ? taken : otherwise)->value ? "or" : "and", left ? condition : Conditions::Negated(condition), WithoutFalse(taken ? no : yes)
        );
    }

    bool IsTruthy(const std::shared_ptr<Expression> &expression) {
        if (const auto boolean = AsLiteral<BooleanLiteralNode>(expression))
            return boolean->value;
        if (const auto either = Conditions::AsLogical(expression, "or"))
            return IsTruthy(either->right);
        if (const auto both = Conditions::AsLogical(expression, "and"))
            return IsTruthy(both->left) && IsTruthy(both->right);
        const auto type = Model().TypeOf(expression);
        return type != EffectModel::Type::Unknown && type != EffectModel::Type::Nil && type != EffectModel::Type::Boolean;
    }

    // `elseFirst`: the compiler laid out `no` first, which makes it the value written after `then`
    std::shared_ptr<Expression>
    Choose(Walk &walk, std::shared_ptr<Expression> condition, std::shared_ptr<Expression> yes, std::shared_ptr<Expression> no, const bool elseFirst) {
        if (auto merged = Merged(condition, yes, no))
            return merged;
        yes = WithoutFalse(yes);
        no = WithoutFalse(no);
        if (elseFirst) {
            condition = Conditions::Inverted(condition);
            std::swap(yes, no);
        } else if (auto operand = Conditions::NotOperand(condition)) {
            condition = std::move(operand);
            std::swap(yes, no);
        }
        // `c and yes or no` tests every `yes` but a constant
        if (IsTruthy(yes) && FoldedConstant(yes) != ConstantKind::None)
            return MakeShared<BinaryExpressionNode>("or", MakeShared<BinaryExpressionNode>("and", condition, yes), no);
        // `not c and no or a or b`: another arm can go on to share that `b`
        if (Conditions::AsLogical(yes, "or") && IsTruthy(no)) {
            std::vector<std::shared_ptr<Expression>> terms;
            Conditions::OrTerms(yes, terms);
            terms.insert(terms.begin(), MakeShared<BinaryExpressionNode>("and", Conditions::Negated(condition), no));
            return Conditions::OrChain(terms);
        }
        walk.chooses = true;
        return MakeShared<IfExpressionNode>(condition, yes, no);
    }

    static bool Unshared(const std::shared_ptr<Expression> &expression, const uint32_t stamp) {
        if (!expression)
            return true;
        if (!MarkVisited(expression.get(), stamp))
            return false;
        bool unshared = true;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { unshared = unshared && Unshared(child, stamp); });
        return unshared;
    }

    // The value on reaching the ending from `code`, over every path. `held`: what the variable holds, null before the first store;
    // `truth`: what is known of it.
    std::optional<Reached> Follow(Walk &walk, Code code, std::shared_ptr<Expression> held, Truth truth, const uint32_t depth) {
        if (depth > kDeepest)
            return std::nullopt;
        std::vector<Term> terms;
        // the held value is the one given; the last term is the held value
        bool kept = held != nullptr, pending = false;
        while (true) {
            CheckDecompileDeadline();
            if (walk.fuel == 0)
                return std::nullopt;
            --walk.fuel;
            if (!StepIn(code))
                return std::nullopt;
            const auto &statement = code.statements.front();
            const Code rest{code.statements.subspan(1), code.after, code.variable};
            const auto *branch = NodeAs<IfStatementNode>(statement);
            const auto whenTruthy = branch ? RunsWhenTruthy(branch->condition, code.variable) : std::nullopt;
            const auto store = StoreTo(walk, statement, code.variable);

            if (held && (walk.ending || (!store && !whenTruthy)) && IsEnding(walk, code)) {
                if (pending)
                    terms.pop_back();
                const bool untouched = kept && terms.empty();
                return Reached{Chain(terms, held), untouched};
            }

            if (store) {
                if (held && (truth == Truth::Unknown || (walk.declared && store->fromCallTemp)))
                    return std::nullopt;
                if (DeclarationHoister::ExpressionMentions(store->value, *LocalName(store->target)) &&
                    (held || (!store->declares && !IsPrivate(store->target))))
                    return std::nullopt;
                held = store->value;
                truth = Truth::Unknown;
                kept = pending = false;
                code = rest;
                code.variable = store->target;
                continue;
            }

            const auto arm = [&](const std::shared_ptr<BlockStatementNode> &block) {
                if (!block || block->body.empty())
                    return rest;
                walk.open.push_back(rest);
                return Code{block->body, &walk.open.back(), code.variable};
            };
            if (whenTruthy) {
                if (!held)
                    return std::nullopt;
                const Truth thenTruth = *whenTruthy ? Truth::Truthy : Truth::Falsy, elseTruth = *whenTruthy ? Truth::Falsy : Truth::Truthy;
                if (truth != Truth::Unknown) {
                    code = arm(truth == thenTruth ? branch->thenBranch : branch->elseBranch);
                    continue;
                }
                ++walk.tests;
                const auto yes = Follow(walk, arm(branch->thenBranch), held, thenTruth, depth + 1);
                if (!yes)
                    return std::nullopt;
                if (yes->kept) {
                    terms.push_back({held, !*whenTruthy});
                    pending = true;
                    truth = elseTruth;
                    code = arm(branch->elseBranch);
                    continue;
                }
                const auto no = Follow(walk, arm(branch->elseBranch), held, elseTruth, depth + 1);
                if (!no)
                    return std::nullopt;
                if (no->kept) {
                    terms.push_back({held, *whenTruthy});
                    return Reached{Chain(terms, yes->value)};
                }
                const auto merged = *whenTruthy ? Merged(held, yes->value, no->value) : Merged(held, no->value, yes->value);
                return merged ? std::optional{Reached{Chain(terms, merged)}} : std::nullopt;
            }

            // a value whose test is over is out of the way once every arm stores another; a constant is what an arm storing none leaves
            const auto preset = held && truth == Truth::Unknown ? AsLiteral<BooleanLiteralNode>(held) : nullptr;
            if (branch && (!held || preset || truth != Truth::Unknown)) {
                if (DeclarationHoister::ExpressionMentions(branch->condition, *LocalName(code.variable)))
                    return std::nullopt;
                const auto left = preset ? held : nullptr;
                const auto known = !preset ? Truth::Unknown : preset->value ? Truth::Truthy : Truth::Falsy;
                const auto yes = Follow(walk, arm(branch->thenBranch), left, known, depth + 1);
                const auto no = yes ? Follow(walk, arm(branch->elseBranch), left, known, depth + 1) : std::nullopt;
                if (!no)
                    return std::nullopt;
                auto value = Choose(walk, branch->condition, yes->value, no->value, branch->bFallthroughInElse);
                // `true` ahead of a test that stores `false`: the end of `a and c or false`
                const auto stored = known == Truth::Truthy && yes->kept != no->kept ? AsLiteral<BooleanLiteralNode>((yes->kept ? no : yes)->value) : nullptr;
                if (stored && !stored->value && Conditions::IsBoolean(value) && !Conditions::AsLogical(value, "and"))
                    value = MakeShared<BinaryExpressionNode>("or", value, stored);
                return Reached{Chain(terms, value)};
            }

            // the last operand of `a and b`, folded into the `return` itself
            const auto *closing = pending && terms.back().conjunction ? NodeAs<ReturnStatementNode>(statement) : nullptr;
            auto ending = walk.ending.value_or(Code{});
            const auto *first = Next(ending);
            const auto *shared = first ? NodeAs<ReturnStatementNode>(*first) : nullptr;
            if (!closing || !shared || shared->returnValues.size() != 1 || closing->returnValues.size() != 1 || !LocalName(shared->returnValues.front()))
                return std::nullopt;
            const auto &last = closing->returnValues.front();
            if (IsMultiValue(last) || DeclarationHoister::ExpressionMentions(last, *LocalName(code.variable)))
                return std::nullopt;
            return Reached{Chain(terms, last)};
        }
    }
};

} // namespace Fission
