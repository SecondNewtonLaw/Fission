// Names a generated local after the kind of value it holds (boolean -> flag, number -> value, ...).
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <cctype>
#include <functional>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class KindRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        std::vector<std::vector<std::shared_ptr<Statement>> *> roots;
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> seen;
        CollectScopes(statements, roots, seen);
        for (auto *body : roots) {
            // an `until` condition sees the repeat body's locals, so it renames with them
            const auto condition = m_repeatConditions.find(body);
            if (condition != m_repeatConditions.end())
                body->push_back(Fission::MakeShared<ExpressionStatementNode>(condition->second));
            RunRoot(*body);
            if (condition != m_repeatConditions.end())
                body->pop_back();
        }
    }

  private:
    std::unordered_map<const std::vector<std::shared_ptr<Statement>> *, std::shared_ptr<Expression>> m_repeatConditions;

    void CollectScopes(
        const std::vector<std::shared_ptr<Statement>> &statements, std::vector<std::vector<std::shared_ptr<Statement>> *> &roots,
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> &seen
    ) {
        if (!seen.insert(&statements).second)
            return;
        roots.push_back(const_cast<std::vector<std::shared_ptr<Statement>> *>(&statements));

        std::function<void(const std::shared_ptr<Expression> &)> collectExpression;
        collectExpression = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression)
                return;
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
                if (function->lpFunctionBody)
                    CollectScopes(function->lpFunctionBody->body, roots, seen);
                return;
            }
            ForEachSubExpression(expression, collectExpression);
        };

        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->lpFunctionBody)
                    CollectScopes(function->lpFunctionBody->body, roots, seen);
                continue;
            }
            if (statement->nodeKind == ASTNodeKind::RepeatStatement)
                if (const auto repeat = std::static_pointer_cast<RepeatStatementNode>(statement); repeat->body && repeat->condition)
                    m_repeatConditions.emplace(&repeat->body->body, repeat->condition);
            ForEachStatementExpression(statement, collectExpression);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { CollectScopes(body, roots, seen); });
        }
    }

    static void RunRoot(std::vector<std::shared_ptr<Statement>> &body) {
        // Names already present in this function body; sibling functions may reuse them.
        std::unordered_set<std::string> occupied;
        for (const auto &statement : body)
            ScopeAwareRenamer::CollectIdentifierNames(statement, occupied);
        std::unordered_set<std::string> claimed;
        ScopeAwareRenamer::Run(body, [&occupied, &claimed](const std::vector<std::shared_ptr<Statement>> &scope) {
            std::unordered_map<std::string, std::string> kinds;
            std::unordered_map<std::string, int> sources;
            for (const auto &statement : scope)
                Collect(statement, kinds, sources);
            std::vector<std::pair<std::string, std::string>> candidates;
            for (const auto &[name, kind] : kinds) {
                const std::vector<std::string> leaves = LeavesFor(kind == "mixed" ? "value" : kind);
                bool chosen = false;
                for (const std::string &leaf : leaves) {
                    if (occupied.contains(leaf) || claimed.contains(leaf))
                        continue;
                    claimed.insert(leaf);
                    candidates.emplace_back(name, leaf);
                    chosen = true;
                    break;
                }
                if (chosen || leaves.empty())
                    continue;
                for (size_t suffix = 2; suffix < 1000; ++suffix) {
                    const std::string candidate = leaves.front() + std::to_string(suffix);
                    if (occupied.contains(candidate) || claimed.contains(candidate))
                        continue;
                    claimed.insert(candidate);
                    candidates.emplace_back(name, candidate);
                    break;
                }
            }
            return candidates;
        });
    }

  private:
    static bool IsAutoName(const std::string &name) {
        if (name.size() > 8 && name.rfind("captured", 0) == 0 && std::isdigit(static_cast<unsigned char>(name[8])))
            return true;
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        for (size_t index = 1; index < name.size(); ++index)
            if (name[index] != '_' && !std::isdigit(static_cast<unsigned char>(name[index])))
                return false;
        return true;
    }

    static std::vector<std::string> LeavesFor(const std::string &kind) {
        std::vector<std::string> leaves;
        if (kind == "boolean")
            leaves = {"flag", "enabled", "condition", "active", "state", "ready", "valid", "ok", "success", "result"};
        else if (kind == "number")
            leaves = {"value", "amount", "count", "size", "index", "total", "number", "length", "position", "offset", "width", "height"};
        else if (kind == "string")
            leaves = {"text", "message", "format", "output", "string", "value", "label", "line"};
        else if (kind == "table")
            leaves = {"data", "object", "source", "target", "items", "list", "map", "set", "args", "props", "options", "config"};
        for (const std::string &common : {"value",  "result", "data",    "item",    "entry",  "node",    "record",  "output",   "input", "source",
                                          "target", "state",  "content", "payload", "object", "element", "current", "previous", "next",  "first"})
            if (std::ranges::find(leaves, common) == leaves.end())
                leaves.emplace_back(common);
        return leaves;
    }

    static std::string KindOf(const std::shared_ptr<Expression> &value) {
        if (!value)
            return {};
        switch (value->nodeKind) {
        case ASTNodeKind::LiteralValue:
            if (AsLiteral<BooleanLiteralNode>(value))
                return "boolean";
            if (AsLiteral<NumberLiteralNode>(value) || AsLiteral<IntegerLiteralNode>(value))
                return "number";
            if (AsLiteral<StringLiteralNode>(value))
                return "string";
            if (AsLiteral<TableLiteralNode>(value))
                return "table";
            return {};
        case ASTNodeKind::TableBinaryExpression:
            return "table";
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(value);
            if (binary->op == "and" || binary->op == "or") {
                const std::string left = KindOf(binary->left);
                return left == "boolean" ? left : "boolean";
            }
            if (binary->op == "..")
                return "string";
            if (binary->op == "==" || binary->op == "~=" || binary->op == "<" || binary->op == ">" || binary->op == "<=" || binary->op == ">=")
                return "boolean";
            if (binary->op == "+" || binary->op == "-" || binary->op == "*" || binary->op == "/" || binary->op == "%" || binary->op == "^" ||
                binary->op == "//")
                return "number";
            return {};
        }
        case ASTNodeKind::UnaryExpression:
            return std::static_pointer_cast<UnaryExpressionNode>(value)->op == "not " ? "boolean" : "number";
        case ASTNodeKind::MemberExpression:
        case ASTNodeKind::IndexExpression:
            return "value";
        case ASTNodeKind::VarArgExpression:
            return "value";
        case ASTNodeKind::IfExpression: {
            const std::string thenKind = KindOf(std::static_pointer_cast<IfExpressionNode>(value)->thenExpr);
            return thenKind == KindOf(std::static_pointer_cast<IfExpressionNode>(value)->elseExpr) ? thenKind : std::string{};
        }
        case ASTNodeKind::CallExpression:
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::dynamic_pointer_cast<CallExpressionNode>(value);
            if (call) {
                if (const auto callee = std::dynamic_pointer_cast<IdentifierExpressionNode>(call->callee); callee && callee->identifier) {
                    const std::string &name = callee->identifier->name;
                    if (name == "tostring" || name == "type" || name == "typeof")
                        return "string";
                    if (name == "tonumber" || name == "rawlen")
                        return "number";
                    if (name == "table.clone" || name == "table.create")
                        return "table";
                    if (name == "pairs" || name == "ipairs" || name == "next")
                        return "table";
                }
            }
            const auto member = call ? std::dynamic_pointer_cast<MemberExpressionNode>(call->callee) : nullptr;
            const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            if (key && (key->value == "format" || key->value == "sub" || key->value == "gsub" || key->value == "lower" || key->value == "upper" ||
                        key->value == "concat" || key->value == "rep"))
                return "string";
            if (key && (key->value == "floor" || key->value == "ceil" || key->value == "abs" || key->value == "min" || key->value == "max" ||
                        key->value == "sqrt" || key->value == "round" || key->value == "time" || key->value == "clock" || key->value == "len" ||
                        key->value == "find" || key->value == "match" || key->value == "byte"))
                return "number";
            if (key && (key->value == "clone" || key->value == "create" || key->value == "GetChildren" || key->value == "GetDescendants" ||
                        key->value == "FindFirstChild" || key->value == "WaitForChild" || key->value == "GetService"))
                return "table";
            if (key && (key->value == "IsA" || key->value == "IsDescendantOf" || key->value == "HasTag"))
                return "boolean";
            return "value";
        }
        default:
            return {};
        }
    }

    static void
    Collect(const std::shared_ptr<Statement> &statement, std::unordered_map<std::string, std::string> &kinds, std::unordered_map<std::string, int> &sources) {
        if (!statement)
            return;
        if (const auto declaration = std::dynamic_pointer_cast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(declaration->identifier);
                identifier && identifier->identifier && IsAutoName(identifier->identifier->name)) {
                ++sources[identifier->identifier->name];
                kinds[identifier->identifier->name] = KindOf(declaration->value);
            }
            return;
        }
        if (const auto assignment = std::dynamic_pointer_cast<AssignmentStatementNode>(statement)) {
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(assignment->left);
                identifier && identifier->identifier && IsAutoName(identifier->identifier->name)) {
                ++sources[identifier->identifier->name];
                const std::string kind = KindOf(assignment->right);
                auto &stored = kinds[identifier->identifier->name];
                if (stored.empty() || stored == kind)
                    stored = kind;
                else
                    stored = "mixed";
            }
            return;
        }
        if (const auto expression = std::dynamic_pointer_cast<ExpressionStatementNode>(statement)) {
            const std::shared_ptr<Expression> call = expression->expression;
            const std::vector<std::shared_ptr<Expression>> *rets = nullptr;
            if (const auto callNode = std::dynamic_pointer_cast<CallExpressionNode>(call); callNode && callNode->bIsLocalDeclaration)
                rets = &callNode->rets;
            else if (const auto callNode = std::dynamic_pointer_cast<NameCallExpressionNode>(call); callNode && callNode->bIsLocalDeclaration)
                rets = &callNode->rets;
            if (rets) {
                for (size_t index = 0; index < rets->size(); ++index) {
                    const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>((*rets)[index]);
                    if (!identifier || !identifier->identifier || !IsAutoName(identifier->identifier->name))
                        continue;
                    ++sources[identifier->identifier->name];
                    const std::string kind = index == 0 ? KindOf(call) : "value";
                    auto &stored = kinds[identifier->identifier->name];
                    if (stored.empty() || stored == kind)
                        stored = kind;
                    else
                        stored = "mixed";
                }
            }
            return;
        }
        if (const auto compound = std::dynamic_pointer_cast<CompoundBinaryExpressionNode>(statement)) {
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(compound->left);
                identifier && identifier->identifier && IsAutoName(identifier->identifier->name)) {
                ++sources[identifier->identifier->name];
                const std::string kind = compound->op == "..=" ? "string" : "number";
                auto &stored = kinds[identifier->identifier->name];
                if (stored.empty() || stored == kind)
                    stored = kind;
                else
                    stored = "mixed";
            }
            return;
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                Collect(child, kinds, sources);
        });
    }
};
