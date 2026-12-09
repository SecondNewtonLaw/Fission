//
// Created by Dottik on 9/12/2026.
//

// Drops the arms of tests whose outcome is fixed by literals and by locals that hold a literal and are never written
// again. Only operators on numbers, strings, booleans and nil are evaluated: none of them runs a metamethod or reads
// the environment, so calls and globals (which a caller can swap out) never decide a test.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SourceGenerator/Generator.hpp"
#include "SafetyGuard.hpp"

#include <boost/unordered/unordered_flat_set.hpp>
#include <cmath>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>

class DeadArmPruner {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        for (bool *flag : ConstLocalMarker{}.UnwrittenFlags(statements))
            m_unwritten.insert(flag);
        m_scopes.emplace_back();
        WalkBlock(statements);
        m_scopes.pop_back();
    }

  private:
    using Constant = std::variant<std::monostate, bool, double, std::string>;
    struct Binding {
        // the literal it holds, when it is a known constant
        std::optional<Constant> value;
        // nothing writes it after its declaration
        bool fixed = false;
        // what a test inside a guarded arm already established about it
        std::optional<bool> truthy;
    };
    std::vector<std::unordered_map<std::string, Binding>> m_scopes;
    boost::unordered_flat_set<const bool *> m_unwritten;

    static bool Truthy(const Constant &value) {
        if (std::holds_alternative<std::monostate>(value))
            return false;
        if (const auto *boolean = std::get_if<bool>(&value))
            return *boolean;
        return true;
    }

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        const auto id =
            expression && expression->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(expression) : nullptr;
        return id && id->identifier && !id->identifier->bIsGlobal ? &id->identifier->name : nullptr;
    }

    const Binding *Find(const std::string &name) const {
        for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
            if (const auto found = scope->find(name); found != scope->end())
                return &found->second;
        return nullptr;
    }

    void Bind(const std::shared_ptr<Expression> &target, std::optional<Constant> value = std::nullopt, const bool fixed = false) {
        if (const auto *name = NameOf(target)) {
            m_scopes.back()[*name] = Binding{std::move(value), fixed, std::nullopt};
            return;
        }
        ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) { Bind(child); });
    }

    std::optional<Constant> Evaluate(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
            return std::nullopt;
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return Constant{literal->value};
        if (const auto literal = AsLiteral<StringLiteralNode>(expression))
            return Constant{literal->value};
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return Constant{literal->value};
        if (AsLiteral<NilLiteralNode>(expression))
            return Constant{std::monostate{}};
        if (const auto *name = NameOf(expression)) {
            const auto *binding = Find(*name);
            return binding ? binding->value : std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            const auto operand = Evaluate(unary->operand);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return Constant{!Truthy(*operand)};
            if (const auto *number = std::get_if<double>(&*operand); number && unary->op == "-")
                return Constant{-*number};
            if (const auto *text = std::get_if<std::string>(&*operand); text && unary->op == "#")
                return Constant{static_cast<double>(text->size())};
            return std::nullopt;
        }
        if (const auto choice = NodeCast<IfExpressionNode>(expression)) {
            const auto condition = Evaluate(choice->condition);
            return condition ? Evaluate(Truthy(*condition) ? choice->thenExpr : choice->elseExpr) : std::nullopt;
        }
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return std::nullopt;
        const auto left = Evaluate(binary->left);
        if (!left)
            return std::nullopt;
        if (binary->op == "and")
            return Truthy(*left) ? Evaluate(binary->right) : left;
        if (binary->op == "or")
            return Truthy(*left) ? left : Evaluate(binary->right);
        const auto right = Evaluate(binary->right);
        if (!right)
            return std::nullopt;
        const auto *a = std::get_if<double>(&*left), *b = std::get_if<double>(&*right);
        if (a && b) {
            const auto &op = binary->op;
            if (op == "+")
                return Constant{*a + *b};
            if (op == "-")
                return Constant{*a - *b};
            if (op == "*")
                return Constant{*a * *b};
            if (op == "/")
                return Constant{*a / *b};
            if (op == "//")
                return Constant{std::floor(*a / *b)};
            if (op == "%")
                return Constant{*a - std::floor(*a / *b) * *b};
            if (op == "^")
                return Constant{std::pow(*a, *b)};
            if (op == "<")
                return Constant{*a < *b};
            if (op == "<=")
                return Constant{*a <= *b};
            if (op == ">")
                return Constant{*a > *b};
            if (op == ">=")
                return Constant{*a >= *b};
        }
        const auto *s = std::get_if<std::string>(&*left), *t = std::get_if<std::string>(&*right);
        if (s && t && binary->op == "..")
            return Constant{*s + *t};
        // primitives compare by value and never reach __eq; string ordering follows the locale, so it stays
        if (binary->op == "==" || binary->op == "~=")
            return Constant{(*left == *right) == (binary->op == "==")};
        return std::nullopt;
    }

    // a value whose arity a call list would see: it cannot stand in for `true and x` unparenthesized
    static bool Multiple(const std::shared_ptr<Expression> &expression) {
        return expression && (expression->nodeKind == ASTNodeKind::CallExpression || expression->nodeKind == ASTNodeKind::MethodCallExpression ||
                              expression->nodeKind == ASTNodeKind::VarArgExpression);
    }

    // reading locals and literals runs nothing; comparisons and arithmetic can reach a metamethod, globals the environment's
    static bool Pure(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return true;
        if (expression->nodeKind == ASTNodeKind::LiteralValue)
            return AsLiteral<TableLiteralNode>(expression) == nullptr;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return NameOf(expression) != nullptr;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "not " && Pure(unary->operand);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression)
            return (binary->op == "and" || binary->op == "or") && Pure(binary->left) && Pure(binary->right);
        if (const auto choice = NodeCast<IfExpressionNode>(expression))
            return Pure(choice->condition) && Pure(choice->thenExpr) && Pure(choice->elseExpr);
        return false;
    }

    // a test's truthiness when it is fixed; `residue` is the part that still has to run for its effects
    std::optional<bool> Decide(const std::shared_ptr<Expression> &expression, std::shared_ptr<Expression> &residue) const {
        residue = nullptr;
        if (const auto value = Evaluate(expression))
            return Truthy(*value);
        if (const auto *name = NameOf(expression)) {
            const auto *binding = Find(*name);
            return binding ? binding->truthy : std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression); unary && unary->op == "not ") {
            const auto inner = Decide(unary->operand, residue);
            return inner ? std::optional{!*inner} : std::nullopt;
        }
        std::shared_ptr<Expression> first, second;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression);
            binary && binary->nodeKind == ASTNodeKind::BinaryExpression && (binary->op == "and" || binary->op == "or")) {
            const bool isAnd = binary->op == "and";
            if (const auto left = Decide(binary->left, first)) {
                if (*left != isAnd) {
                    residue = first;
                    return left;
                }
                const auto right = Decide(binary->right, second);
                if (!right || (first && second))
                    return std::nullopt;
                residue = first ? first : second;
                return right;
            }
            // `x and false` is falsy and `x or true` truthy whatever x gives, but x still runs
            if (const auto right = Decide(binary->right, second); right && *right != isAnd) {
                if (second)
                    residue = Fission::MakeShared<BinaryExpressionNode>(binary->op, binary->left, second);
                else if (!Pure(binary->left))
                    residue = binary->left;
                return right;
            }
            return std::nullopt;
        }
        if (const auto choice = NodeCast<IfExpressionNode>(expression)) {
            const auto thenArm = Decide(choice->thenExpr, first);
            const auto elseArm = Decide(choice->elseExpr, second);
            if (thenArm && elseArm && *thenArm == *elseArm && !first && !second) {
                residue = Pure(choice->condition) ? nullptr : choice->condition;
                return thenArm;
            }
        }
        return std::nullopt;
    }

    // a test kept only for what evaluating it does; `local _` unless that would shadow a `_` read later
    static std::shared_ptr<Statement> Residue(std::shared_ptr<Expression> residue, const bool underscoreFree) {
        while (const auto unary = NodeCast<UnaryExpressionNode>(residue)) {
            if (unary->op != "not ")
                break;
            residue = unary->operand;
        }
        if (underscoreFree)
            return Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("_")), residue);
        auto test = Fission::MakeShared<IfStatementNode>();
        test->condition = std::move(residue);
        test->thenBranch = Fission::MakeShared<BlockStatementNode>();
        test->elseBranch = Fission::MakeShared<BlockStatementNode>();
        return test;
    }

    // the one iteration's loop variable value of a numeric `for` whose constant range runs exactly once
    std::optional<double> SingleIteration(const ForNumericNode &loop) const {
        const auto start = Evaluate(loop.startVariable), limit = Evaluate(loop.maxIncreased);
        const auto step = loop.increaseBy ? Evaluate(loop.increaseBy) : std::optional<Constant>{1.0};
        if (!start || !limit || !step)
            return std::nullopt;
        const auto *a = std::get_if<double>(&*start), *b = std::get_if<double>(&*limit), *c = std::get_if<double>(&*step);
        if (!a || !b || !c || !std::isfinite(*a) || !std::isfinite(*b) || !std::isfinite(*c))
            return std::nullopt;
        if ((*c > 0 && *a <= *b && *a + *c > *b) || (*c < 0 && *a >= *b && *a + *c < *b))
            return *a;
        return std::nullopt;
    }

    // a `break` or `continue` that leaves the loop whose body this is, rather than one nested in it
    static bool LeavesLoop(const std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::BreakStatement || statement->nodeKind == ASTNodeKind::ContinueStatement)
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(statement);
                branch && ((branch->thenBranch && LeavesLoop(branch->thenBranch->body)) || (branch->elseBranch && LeavesLoop(branch->elseBranch->body))))
                return true;
            if (const auto block = NodeCast<BlockStatementNode>(statement); block && LeavesLoop(block->body))
                return true;
        }
        return false;
    }

    static std::string Render(const std::vector<std::shared_ptr<Statement>> &body) {
        SourceGenerator generator;
        for (const auto &statement : body)
            if (statement)
                statement->Accept(&generator);
        return generator.buffer.str();
    }

    // places a block that runs exactly once where the statement that held it was; true when nothing after it can run
    static bool Splice(std::vector<std::shared_ptr<Statement>> &kept, std::vector<std::shared_ptr<Statement>> &body) {
        // nothing after an arm that always leaves can run, and Luau rejects it after a bare `return`
        const auto last = body.empty() ? nullptr : body.back();
        const bool leaves = last && (last->nodeKind == ASTNodeKind::ReturnExpression || last->nodeKind == ASTNodeKind::BreakStatement ||
                                     last->nodeKind == ASTNodeKind::ContinueStatement);
        // a trailing exit ends this block, so only what comes before it can be stranded
        if (NeedsScope(std::span<const std::shared_ptr<Statement>>(body).first(body.size() - (leaves ? 1 : 0)))) {
            auto scope = Fission::MakeShared<BlockStatementNode>();
            scope->body = std::move(body);
            scope->bEmitAsDoBlock = true;
            kept.push_back(std::move(scope));
        } else {
            for (auto &inner : body)
                kept.push_back(std::move(inner));
        }
        return leaves;
    }

    // a numeric `for` whose constant range runs no iteration
    bool EmptyRange(const ForNumericNode &loop) const {
        const auto start = Evaluate(loop.startVariable), limit = Evaluate(loop.maxIncreased);
        const auto step = loop.increaseBy ? Evaluate(loop.increaseBy) : std::optional<Constant>{1.0};
        if (!start || !limit || !step)
            return false;
        const auto *a = std::get_if<double>(&*start), *b = std::get_if<double>(&*limit), *c = std::get_if<double>(&*step);
        return a && b && c && std::isfinite(*a) && std::isfinite(*b) && ((*c > 0 && *a > *b) || (*c < 0 && *a < *b));
    }

    // the values the locals declared right before `kept`'s end hold when control reaches it
    void BindEntryValues(const std::vector<std::shared_ptr<Statement>> &kept) {
        auto &scope = m_scopes.emplace_back();
        for (auto statement = kept.rbegin(); statement != kept.rend(); ++statement) {
            const auto declaration = NodeCast<VariableDeclarationNode>(*statement);
            if (!declaration || declaration->bExported)
                break;
            const auto value = declaration->value ? Evaluate(declaration->value) : std::optional<Constant>{std::monostate{}};
            if (!value)
                break;
            if (const auto *name = NameOf(declaration->identifier))
                scope.try_emplace(*name, Binding{value, false, std::nullopt});
            else
                break;
        }
    }

    void Simplify(std::shared_ptr<Expression> &slot) {
        if (!slot)
            return;
        if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            WalkFunction(*std::static_pointer_cast<FunctionDeclarationNode>(slot));
            return;
        }
        if (const auto binary = slot->nodeKind == ASTNodeKind::BinaryExpression ? std::static_pointer_cast<BinaryExpressionNode>(slot) : nullptr;
            binary && (binary->op == "and" || binary->op == "or")) {
            Simplify(binary->left);
            if (const auto left = Evaluate(binary->left)) {
                const bool keepLeft = Truthy(*left) == (binary->op == "or");
                if (keepLeft || !Multiple(binary->right)) {
                    auto kept = keepLeft ? binary->left : binary->right;
                    slot = std::move(kept);
                    if (!keepLeft)
                        Simplify(slot);
                    return;
                }
            }
            Simplify(binary->right);
            return;
        }
        if (const auto choice = slot->nodeKind == ASTNodeKind::IfExpression ? std::static_pointer_cast<IfExpressionNode>(slot) : nullptr) {
            Simplify(choice->condition);
            if (const auto condition = Evaluate(choice->condition); condition && !Multiple(Truthy(*condition) ? choice->thenExpr : choice->elseExpr)) {
                auto kept = Truthy(*condition) ? choice->thenExpr : choice->elseExpr;
                slot = std::move(kept);
                Simplify(slot);
                return;
            }
            Simplify(choice->thenExpr);
            Simplify(choice->elseExpr);
            return;
        }
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) { Simplify(const_cast<std::shared_ptr<Expression> &>(child)); });
    }

    void WalkFunction(FunctionDeclarationNode &function) {
        m_scopes.emplace_back();
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                Bind(argument->argumentName);
        if (function.lpFunctionBody)
            WalkBlock(function.lpFunctionBody->body);
        m_scopes.pop_back();
    }

    // the name a test reads directly, and whether it holds when the test passes
    const std::string *Tested(const std::shared_ptr<Expression> &condition, bool &holds) const {
        holds = true;
        auto tested = condition;
        while (const auto unary = NodeCast<UnaryExpressionNode>(tested)) {
            if (unary->op != "not ")
                return nullptr;
            holds = !holds;
            tested = unary->operand;
        }
        const auto *name = NameOf(tested);
        const auto *binding = name ? Find(*name) : nullptr;
        return binding && binding->fixed ? name : nullptr;
    }

    void WalkScoped(const std::shared_ptr<BlockStatementNode> &block, const std::vector<std::shared_ptr<Expression>> &bindings = {},
                    const std::string *known = nullptr, const bool truthy = false) {
        auto &scope = m_scopes.emplace_back();
        if (known) {
            Binding fact = *Find(*known);
            fact.truthy = truthy;
            scope.emplace(*known, std::move(fact));
        }
        for (const auto &binding : bindings)
            Bind(binding);
        if (block)
            WalkBlock(block->body);
        m_scopes.pop_back();
    }

    // a pruned arm can leave `continue` as a loop body's last statement, where it does nothing
    static void TrimContinue(const std::shared_ptr<BlockStatementNode> &body) {
        while (body && !body->body.empty() && body->body.back() && body->body.back()->nodeKind == ASTNodeKind::ContinueStatement)
            body->body.pop_back();
    }

    // splicing an arm in place leaks its locals and can strand a `return` or `break` mid-block
    static bool NeedsScope(const std::span<const std::shared_ptr<Statement>> body) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            switch (subject->nodeKind) {
            case ASTNodeKind::VariableDeclaration:
            case ASTNodeKind::ReturnExpression:
            case ASTNodeKind::BreakStatement:
            case ASTNodeKind::ContinueStatement:
                return true;
            case ASTNodeKind::FunctionDeclarationNode:
                if (std::static_pointer_cast<FunctionDeclarationNode>(subject)->bIsLocalDeclaration)
                    return true;
                break;
            case ASTNodeKind::CallExpression:
                if (std::static_pointer_cast<CallExpressionNode>(subject)->bIsLocalDeclaration)
                    return true;
                break;
            case ASTNodeKind::MethodCallExpression:
                if (std::static_pointer_cast<NameCallExpressionNode>(subject)->bIsLocalDeclaration)
                    return true;
                break;
            default:
                break;
            }
        }
        return false;
    }

    template <typename Call> void BindCallResults(Call &call) {
        if (call.bIsLocalDeclaration)
            for (const auto &ret : call.rets)
                Bind(ret, std::nullopt, m_unwritten.contains(&call.bConst));
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &body) {
        std::vector<std::shared_ptr<Statement>> kept;
        kept.reserve(body.size());
        bool unreachable = false;
        for (size_t index = 0; index < body.size(); ++index) {
            auto &statement = body[index];
            const auto residueOf = [&](const std::shared_ptr<Expression> &residue) {
                return Residue(residue, std::none_of(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, body.end(),
                                                     [](const std::shared_ptr<Statement> &later) { return DeclarationHoister::Mentions(later, "_"); }));
            };
            Fission::CheckDecompileDeadline();
            if (unreachable)
                break;
            if (!statement)
                continue;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            switch (subject->nodeKind) {
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(subject);
                Simplify(branch->condition);
                std::shared_ptr<Expression> residue;
                if (const auto condition = Decide(branch->condition, residue)) {
                    const auto chosen = *condition ? branch->thenBranch : branch->elseBranch;
                    if (residue)
                        kept.push_back(residueOf(residue));
                    if (!chosen || chosen->body.empty())
                        continue;
                    WalkScoped(chosen);
                    unreachable = Splice(kept, chosen->body);
                    continue;
                }
                bool holds = true;
                const auto *known = Tested(branch->condition, holds);
                WalkScoped(branch->thenBranch, {}, known, holds);
                WalkScoped(branch->elseBranch, {}, known, !holds);
                // both arms do the same: only evaluating the test is left
                if (branch->thenBranch && branch->elseBranch && !branch->thenBranch->body.empty() &&
                    branch->thenBranch->body.size() == branch->elseBranch->body.size() && Render(branch->thenBranch->body) == Render(branch->elseBranch->body)) {
                    if (!Pure(branch->condition))
                        kept.push_back(residueOf(branch->condition));
                    unreachable = Splice(kept, branch->thenBranch->body);
                    continue;
                }
                break;
            }
            case ASTNodeKind::WhileStatement: {
                const auto loop = std::static_pointer_cast<WhileStatementNode>(subject);
                Simplify(loop->condition);
                std::shared_ptr<Expression> residue;
                BindEntryValues(kept);
                const auto entered = Decide(loop->condition, residue);
                m_scopes.pop_back();
                if (entered && !*entered) {
                    if (residue)
                        kept.push_back(residueOf(residue));
                    continue;
                }
                WalkScoped(loop->body);
                TrimContinue(loop->body);
                // `while flag do ... flag = false end` entered with `flag` set runs its body once
                if (entered && *entered && !residue && loop->body && !loop->body->body.empty() && !LeavesLoop(loop->body->body)) {
                    const auto *flag = NameOf(loop->condition);
                    const auto reset = NodeCast<AssignmentStatementNode>(loop->body->body.back());
                    const auto *target = reset ? NameOf(reset->left) : nullptr;
                    const auto cleared = reset ? Evaluate(reset->right) : std::nullopt;
                    if (flag && target && *flag == *target && cleared && !Truthy(*cleared) &&
                        std::none_of(loop->body->body.begin(), loop->body->body.end() - 1,
                                     [&](const std::shared_ptr<Statement> &inner) { return DeclarationHoister::Mentions(inner, *flag); })) {
                        unreachable = Splice(kept, loop->body->body);
                        continue;
                    }
                }
                break;
            }
            case ASTNodeKind::RepeatStatement: {
                // the condition sees the body's locals
                const auto loop = std::static_pointer_cast<RepeatStatementNode>(subject);
                m_scopes.emplace_back();
                if (loop->body)
                    WalkBlock(loop->body->body);
                TrimContinue(loop->body);
                Simplify(loop->condition);
                m_scopes.pop_back();
                break;
            }
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(subject);
                Simplify(loop->startVariable);
                Simplify(loop->maxIncreased);
                Simplify(loop->increaseBy);
                if (EmptyRange(*loop))
                    continue;
                WalkScoped(loop->lpLoopBody, {loop->loopVariable});
                TrimContinue(loop->lpLoopBody);
                if (const auto only = SingleIteration(*loop); only && loop->lpLoopBody && !LeavesLoop(loop->lpLoopBody->body)) {
                    std::vector<std::shared_ptr<Statement>> once;
                    once.reserve(loop->lpLoopBody->body.size() + 1);
                    once.push_back(Fission::MakeShared<VariableDeclarationNode>(loop->loopVariable, Fission::MakeShared<NumberLiteralNode>(*only)));
                    for (auto &inner : loop->lpLoopBody->body)
                        once.push_back(std::move(inner));
                    unreachable = Splice(kept, once);
                    continue;
                }
                break;
            }
            case ASTNodeKind::ForGeneral: {
                const auto loop = std::static_pointer_cast<ForGeneralNode>(subject);
                Simplify(loop->generator);
                Simplify(loop->state);
                Simplify(loop->index);
                WalkScoped(loop->body, loop->loopVariables);
                TrimContinue(loop->body);
                break;
            }
            case ASTNodeKind::FunctionDeclarationNode: {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(subject);
                if (function->bIsLocalDeclaration)
                    m_scopes.back()[function->functionName] = Binding{};
                WalkFunction(*function);
                break;
            }
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(subject);
                Simplify(declaration->value);
                std::optional<Constant> value;
                const bool fixed = declaration->value && m_unwritten.contains(&declaration->bConst);
                if (fixed)
                    value = Evaluate(declaration->value);
                Bind(declaration->identifier, std::move(value), fixed);
                break;
            }
            case ASTNodeKind::BlockStatement:
                WalkScoped(std::static_pointer_cast<BlockStatementNode>(subject));
                break;
            case ASTNodeKind::CallExpression:
            case ASTNodeKind::MethodCallExpression: {
                const auto expression = std::static_pointer_cast<Expression>(subject);
                const bool plain = subject->nodeKind == ASTNodeKind::CallExpression;
                const auto &rets = plain ? std::static_pointer_cast<CallExpressionNode>(expression)->rets : std::static_pointer_cast<NameCallExpressionNode>(expression)->rets;
                ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                    if (!std::ranges::contains(rets, child))
                        Simplify(const_cast<std::shared_ptr<Expression> &>(child));
                });
                if (plain)
                    BindCallResults(*std::static_pointer_cast<CallExpressionNode>(expression));
                else
                    BindCallResults(*std::static_pointer_cast<NameCallExpressionNode>(expression));
                break;
            }
            default:
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { Simplify(const_cast<std::shared_ptr<Expression> &>(slot)); });
                ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) {
                    m_scopes.emplace_back();
                    WalkBlock(nested);
                    m_scopes.pop_back();
                });
                break;
            }
            kept.push_back(std::move(statement));
        }
        body = std::move(kept);
    }
};
