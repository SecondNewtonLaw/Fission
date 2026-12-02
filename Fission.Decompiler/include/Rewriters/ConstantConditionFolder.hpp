//
// Folds conditions that are constant once immutable `const name = <literal>` bindings are known.
// The hard-tier transform guards dead junk with opaque tests such as `v23 * v23 >= 67` where
// `v23 = 12`. Only the condition is rewritten, so lexical scopes and control transfer stay intact.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <variant>
#include <vector>

class ConstantConditionFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        CollectCaptures(statements);
        WalkBlock(statements, {});
    }

  private:
    std::unordered_set<std::string> m_captured;

    struct Constant {
        std::variant<std::monostate, bool, double, std::string> value;
    };
    using Environment = std::unordered_map<std::string, Constant>;

    static bool Truthy(const Constant &c) {
        if (std::holds_alternative<std::monostate>(c.value))
            return false;
        if (const auto *b = std::get_if<bool>(&c.value))
            return *b;
        // Luau treats every number and string as truthy, including 0, -0 and "".
        return std::holds_alternative<double>(c.value) || std::holds_alternative<std::string>(c.value);
    }

    static std::optional<double> Number(const Constant &c) {
        if (const auto *n = std::get_if<double>(&c.value))
            return *n;
        return std::nullopt;
    }

    static std::optional<std::string> String(const Constant &c) {
        if (const auto *s = std::get_if<std::string>(&c.value))
            return *s;
        return std::nullopt;
    }

    static std::string CalleeName(const std::shared_ptr<Expression> &callee) {
        if (auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(callee); id && id->identifier)
            return id->identifier->name;
        if (auto member = std::dynamic_pointer_cast<MemberExpressionNode>(callee); member && member->table) {
            auto table = std::dynamic_pointer_cast<IdentifierExpressionNode>(member->table);
            auto key = AsLiteral<StringLiteralNode>(member->key);
            if (table && table->identifier && key)
                return table->identifier->name + "." + key->value;
        }
        return {};
    }

    static bool lnUnary(const Constant &c) { return Number(c).has_value(); }

    static std::optional<Constant> Evaluate(const std::shared_ptr<Expression> &expr, const Environment &env) {
        if (!expr)
            return Constant{std::monostate{}};
        if (auto literal = AsLiteral<NumberLiteralNode>(expr))
            return Constant{literal->value};
        if (auto literal = AsLiteral<StringLiteralNode>(expr))
            return Constant{literal->value};
        if (auto literal = AsLiteral<BooleanLiteralNode>(expr))
            return Constant{literal->value};
        if (AsLiteral<NilLiteralNode>(expr))
            return Constant{std::monostate{}};
        if (auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(expr); id && id->identifier) {
            if (const auto found = env.find(id->identifier->name); found != env.end())
                return found->second;
            return std::nullopt;
        }

        if (auto unary = std::dynamic_pointer_cast<UnaryExpressionNode>(expr)) {
            const auto operand = Evaluate(unary->operand, env);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return Constant{!Truthy(*operand)};
            if (unary->op == "-") {
                if (const auto number = Number(*operand))
                    return Constant{-*number};
                return std::nullopt;
            }
            if (unary->op == "#") {
                if (const auto text = String(*operand))
                    return Constant{static_cast<double>(text->size())};
                return std::nullopt;
            }
            return std::nullopt;
        }

        if (auto call = std::dynamic_pointer_cast<CallExpressionNode>(expr)) {
            const auto name = CalleeName(call->callee);
            if (!name.empty()) {
                std::vector<Constant> args;
                args.reserve(call->arguments.size());
                for (const auto &argument : call->arguments) {
                    const auto value = Evaluate(argument, env);
                    if (!value)
                        return std::nullopt;
                    args.push_back(*value);
                }
                if (name == "tonumber" && args.size() == 1) {
                    if (const auto text = String(args[0])) {
                        char *end = nullptr;
                        const double parsed = std::strtod(text->c_str(), &end);
                        if (end && *end == '\0' && end != text->c_str())
                            return Constant{parsed};
                    }
                    return std::nullopt;
                }
                if (name == "type" && args.size() == 1) {
                    if (std::holds_alternative<std::monostate>(args[0].value))
                        return Constant{std::string("nil")};
                    if (std::holds_alternative<bool>(args[0].value))
                        return Constant{std::string("boolean")};
                    if (std::holds_alternative<double>(args[0].value))
                        return Constant{std::string("number")};
                    return Constant{std::string("string")};
                }
                if ((name == "string.len" || name == "utf8.len") && args.size() == 1) {
                    if (const auto text = String(args[0]))
                        return Constant{static_cast<double>(text->size())};
                    return std::nullopt;
                }
                if (args.size() == 1 && lnUnary(args[0])) {
                    const double value = *Number(args[0]);
                    if (name == "math.floor")
                        return Constant{std::floor(value)};
                    if (name == "math.ceil")
                        return Constant{std::ceil(value)};
                    if (name == "math.abs")
                        return Constant{std::fabs(value)};
                    if (name == "math.sqrt")
                        return Constant{std::sqrt(value)};
                    if (name == "math.sign")
                        return Constant{value > 0 ? 1.0 : value < 0 ? -1.0 : 0.0};
                    if (name == "math.round")
                        return Constant{std::floor(value + 0.5)};
                }
                if (name == "math.max" || name == "math.min") {
                    if (args.empty())
                        return std::nullopt;
                    const auto first = Number(args[0]);
                    if (!first)
                        return std::nullopt;
                    double value = *first;
                    for (size_t i = 1; i < args.size(); ++i) {
                        const auto number = Number(args[i]);
                        if (!number)
                            return std::nullopt;
                        value = name == "math.max" ? (std::max)(value, *number) : (std::min)(value, *number);
                    }
                    return Constant{value};
                }
                if (name == "math.fmod" && args.size() == 2) {
                    const auto a = Number(args[0]);
                    const auto b = Number(args[1]);
                    if (a && b)
                        return Constant{std::fmod(*a, *b)};
                }
                if (name == "math.clamp" && args.size() == 3) {
                    const auto a = Number(args[0]);
                    const auto lo = Number(args[1]);
                    const auto hi = Number(args[2]);
                    if (a && lo && hi)
                        return Constant{(std::max)(*lo, (std::min)(*hi, *a))};
                }
            }
        }

        auto binary = std::dynamic_pointer_cast<BinaryExpressionNode>(expr);
        if (!binary)
            return std::nullopt;

        const auto left = Evaluate(binary->left, env);
        if (!left)
            return std::nullopt;
        if (binary->op == "and")
            return Truthy(*left) ? Evaluate(binary->right, env) : left;
        if (binary->op == "or")
            return Truthy(*left) ? left : Evaluate(binary->right, env);

        const auto right = Evaluate(binary->right, env);
        if (!right)
            return std::nullopt;

        const auto ln = Number(*left), rn = Number(*right);
        const auto ls = String(*left), rs = String(*right);
        if (binary->op == "..") {
            if (ls && rs)
                return Constant{*ls + *rs};
            return std::nullopt;
        }
        if (ln && rn) {
            const double a = *ln, b = *rn;
            if (binary->op == "+")
                return Constant{a + b};
            if (binary->op == "-")
                return Constant{a - b};
            if (binary->op == "*")
                return Constant{a * b};
            if (binary->op == "/")
                return Constant{a / b};
            if (binary->op == "//")
                return Constant{std::floor(a / b)};
            if (binary->op == "%")
                return Constant{a - std::floor(a / b) * b};
            if (binary->op == "^")
                return Constant{std::pow(a, b)};
            if (binary->op == "==")
                return Constant{a == b};
            if (binary->op == "~=")
                return Constant{a != b};
            if (binary->op == "<")
                return Constant{a < b};
            if (binary->op == "<=")
                return Constant{a <= b};
            if (binary->op == ">")
                return Constant{a > b};
            if (binary->op == ">=")
                return Constant{a >= b};
        }
        if (ls && rs) {
            if (binary->op == "==")
                return Constant{*ls == *rs};
            if (binary->op == "~=")
                return Constant{*ls != *rs};
            if (binary->op == "<")
                return Constant{*ls < *rs};
            if (binary->op == "<=")
                return Constant{*ls <= *rs};
            if (binary->op == ">")
                return Constant{*ls > *rs};
            if (binary->op == ">=")
                return Constant{*ls >= *rs};
        }
        if (binary->op == "==" || binary->op == "~=") {
            const bool bothNil = std::holds_alternative<std::monostate>(left->value) && std::holds_alternative<std::monostate>(right->value);
            if (bothNil)
                return Constant{binary->op == "=="};
        }
        return std::nullopt;
    }

    void CollectCaptures(const std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &stmt : body) {
            if (!stmt)
                continue;
            if (auto fn = std::dynamic_pointer_cast<FunctionDeclarationNode>(stmt)) {
                for (const auto &name : fn->capturedNames)
                    m_captured.insert(name);
                if (fn->lpFunctionBody)
                    CollectCaptures(fn->lpFunctionBody->body);
                continue;
            }
            ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &nested) { CollectCaptures(nested); });
        }
    }

    static std::string DeclName(const std::shared_ptr<Expression> &identifier) {
        if (auto id = identifier && identifier->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(identifier)
                                                                                              : nullptr;
            id && id->identifier)
            return id->identifier->name;
        return {};
    }

    static bool MentionsBinding(const std::shared_ptr<Expression> &expr, const Environment &env) {
        if (!expr)
            return false;
        if (auto id = std::dynamic_pointer_cast<IdentifierExpressionNode>(expr); id && id->identifier)
            return env.contains(id->identifier->name);
        bool found = false;
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) {
            if (!found && MentionsBinding(child, env))
                found = true;
        });
        return found;
    }

    static void FoldCondition(std::shared_ptr<Expression> &condition, const Environment &env) {
        if (!condition)
            return;
        if (const auto value = Evaluate(condition, env))
            condition = Fission::MakeShared<BooleanLiteralNode>(Truthy(*value));
    }

    static bool NeedsScopeBlock(const std::vector<std::shared_ptr<Statement>> &body) {
        return std::any_of(body.begin(), body.end(), [](const std::shared_ptr<Statement> &stmt) {
            if (!stmt)
                return false;
            if (stmt->nodeKind == ASTNodeKind::VariableDeclaration || stmt->nodeKind == ASTNodeKind::ReturnExpression)
                return true;
            if (auto fn = std::dynamic_pointer_cast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration)
                return true;
            if (auto es = std::dynamic_pointer_cast<ExpressionStatementNode>(stmt)) {
                if (auto call = std::dynamic_pointer_cast<CallExpressionNode>(es->expression); call && call->bIsLocalDeclaration)
                    return true;
                if (auto call = std::dynamic_pointer_cast<NameCallExpressionNode>(es->expression); call && call->bIsLocalDeclaration)
                    return true;
            }
            return false;
        });
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &body, Environment env) {
        std::vector<std::shared_ptr<Statement>> out;
        out.reserve(body.size());
        for (auto &stmt : body) {
            Fission::CheckDecompileDeadline();
            if (!stmt)
                continue;
            if (auto ifS = std::dynamic_pointer_cast<IfStatementNode>(stmt)) {
                // Preserve literal-only dead branches (`if not true then ...`) for source fidelity;
                // only eliminate a branch whose constant came from a tracked immutable binding.
                const bool fromBinding = MentionsBinding(ifS->condition, env);
                const auto originalCondition = ifS->condition;
                FoldCondition(ifS->condition, env);
                if (!fromBinding)
                    ifS->condition = originalCondition;
                if (fromBinding) {
                    if (auto literal = AsLiteral<BooleanLiteralNode>(ifS->condition)) {
                        auto chosen = literal->value ? ifS->thenBranch : ifS->elseBranch;
                        if (!chosen || chosen->body.empty())
                            continue;
                        Environment branchEnv = env;
                        WalkBlock(chosen->body, branchEnv);
                        if (NeedsScopeBlock(chosen->body)) {
                            // Keeping the literal test is harmless; splicing a branch with locals or a
                            // return would leak scope or break the "return is last" rule.
                            out.push_back(std::move(stmt));
                            continue;
                        }
                        for (auto &inner : chosen->body)
                            out.push_back(std::move(inner));
                        continue;
                    }
                }
                if (ifS->thenBranch)
                    WalkBlock(ifS->thenBranch->body, env);
                if (ifS->elseBranch)
                    WalkBlock(ifS->elseBranch->body, env);
                out.push_back(std::move(stmt));
                continue;
            }
            switch (stmt->nodeKind) {
            case ASTNodeKind::VariableDeclaration: {
                auto decl = std::static_pointer_cast<VariableDeclarationNode>(stmt);
                const std::string name = DeclName(decl->identifier);
                if (!name.empty() && decl->bConst && decl->value && !m_captured.contains(name)) {
                    if (const auto value = Evaluate(decl->value, env))
                        env[name] = *value;
                    else
                        env.erase(name);
                } else if (!name.empty()) {
                    env.erase(name);
                }
                break;
            }
            case ASTNodeKind::AssignmentStatement: {
                auto asn = std::static_pointer_cast<AssignmentStatementNode>(stmt);
                if (const std::string name = DeclName(asn->left); !name.empty())
                    env.erase(name);
                break;
            }
            case ASTNodeKind::CompoundAssignment: {
                auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(stmt);
                if (const std::string name = DeclName(compound->left); !name.empty())
                    env.erase(name);
                break;
            }
            case ASTNodeKind::WhileStatement: {
                auto loop = std::static_pointer_cast<WhileStatementNode>(stmt);
                FoldCondition(loop->condition, env);
                if (loop->body)
                    WalkBlock(loop->body->body, env);
                break;
            }
            case ASTNodeKind::RepeatStatement: {
                auto loop = std::static_pointer_cast<RepeatStatementNode>(stmt);
                if (loop->body)
                    WalkBlock(loop->body->body, env);
                FoldCondition(loop->condition, env);
                break;
            }
            case ASTNodeKind::ForNumeric: {
                auto loop = std::static_pointer_cast<ForNumericNode>(stmt);
                if (const std::string name = DeclName(loop->loopVariable); !name.empty())
                    env.erase(name);
                if (loop->lpLoopBody)
                    WalkBlock(loop->lpLoopBody->body, env);
                break;
            }
            case ASTNodeKind::ForGeneral: {
                auto loop = std::static_pointer_cast<ForGeneralNode>(stmt);
                for (const auto &variable : loop->loopVariables)
                    if (const std::string name = DeclName(variable); !name.empty())
                        env.erase(name);
                if (loop->body)
                    WalkBlock(loop->body->body, env);
                break;
            }
            case ASTNodeKind::FunctionDeclarationNode: {
                auto fn = std::static_pointer_cast<FunctionDeclarationNode>(stmt);
                Environment inner = env;
                for (const auto &argument : fn->argumentsNames | std::views::values)
                    if (argument)
                        if (const std::string name = DeclName(argument->argumentName); !name.empty())
                            inner.erase(name);
                if (fn->lpFunctionBody)
                    WalkBlock(fn->lpFunctionBody->body, std::move(inner));
                break;
            }
            default:
                break;
            }
            out.push_back(std::move(stmt));
        }
        body = std::move(out);
    }
};
