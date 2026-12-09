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
#include "SafetyGuard.hpp"

#include <boost/unordered/unordered_flat_set.hpp>
#include <cmath>
#include <memory>
#include <optional>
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
    // a binding's literal value, or nullopt for one that is not a known constant
    std::vector<std::unordered_map<std::string, std::optional<Constant>>> m_scopes;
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

    std::optional<Constant> Lookup(const std::string &name) const {
        for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
            if (const auto found = scope->find(name); found != scope->end())
                return found->second;
        return std::nullopt;
    }

    void Bind(const std::shared_ptr<Expression> &target, std::optional<Constant> value = std::nullopt) {
        if (const auto *name = NameOf(target)) {
            m_scopes.back()[*name] = std::move(value);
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
        if (const auto *name = NameOf(expression))
            return Lookup(*name);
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

    // a test kept only for what evaluating it does
    static std::shared_ptr<Statement> Residue(std::shared_ptr<Expression> residue) {
        while (const auto unary = NodeCast<UnaryExpressionNode>(residue)) {
            if (unary->op != "not ")
                break;
            residue = unary->operand;
        }
        auto test = Fission::MakeShared<IfStatementNode>();
        test->condition = std::move(residue);
        test->thenBranch = Fission::MakeShared<BlockStatementNode>();
        test->elseBranch = Fission::MakeShared<BlockStatementNode>();
        return test;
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
                scope.try_emplace(*name, value);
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

    void WalkScoped(const std::shared_ptr<BlockStatementNode> &block, const std::vector<std::shared_ptr<Expression>> &bindings = {}) {
        m_scopes.emplace_back();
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
    static bool NeedsScope(const std::vector<std::shared_ptr<Statement>> &body) {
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
                Bind(ret);
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &body) {
        std::vector<std::shared_ptr<Statement>> kept;
        kept.reserve(body.size());
        bool unreachable = false;
        for (auto &statement : body) {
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
                        kept.push_back(Residue(residue));
                    if (!chosen || chosen->body.empty())
                        continue;
                    WalkScoped(chosen);
                    // nothing after an arm that always leaves can run, and Luau rejects it after a bare `return`
                    const auto last = chosen->body.empty() ? nullptr : chosen->body.back();
                    unreachable = last && (last->nodeKind == ASTNodeKind::ReturnExpression || last->nodeKind == ASTNodeKind::BreakStatement ||
                                           last->nodeKind == ASTNodeKind::ContinueStatement);
                    if (NeedsScope(chosen->body)) {
                        auto scope = Fission::MakeShared<BlockStatementNode>();
                        scope->body = std::move(chosen->body);
                        scope->bEmitAsDoBlock = true;
                        kept.push_back(std::move(scope));
                    } else {
                        for (auto &inner : chosen->body)
                            kept.push_back(std::move(inner));
                    }
                    continue;
                }
                WalkScoped(branch->thenBranch);
                WalkScoped(branch->elseBranch);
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
                        kept.push_back(Residue(residue));
                    continue;
                }
                WalkScoped(loop->body);
                TrimContinue(loop->body);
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
                    m_scopes.back()[function->functionName] = std::nullopt;
                WalkFunction(*function);
                break;
            }
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(subject);
                Simplify(declaration->value);
                std::optional<Constant> value;
                if (declaration->value && m_unwritten.contains(&declaration->bConst))
                    value = Evaluate(declaration->value);
                Bind(declaration->identifier, std::move(value));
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
