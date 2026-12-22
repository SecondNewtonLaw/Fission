// Gives typed `argN` parameters a conventional name (boolean -> flag, number -> value, ...).
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cctype>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

class ParameterRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements, bool inferUntyped = false) {
        auto map = ScopeAwareRenamer::Resolve(statements);
        std::unordered_set<const FunctionDeclarationNode *> finallyCallbacks;
        for (const auto &statement : statements)
            CollectFinallyCallbacks(statement, finallyCallbacks);
        for (uint32_t function = 1; function < map.Functions().size(); ++function)
            RenameParameters(map, function, inferUntyped, finallyCallbacks.contains(map.Functions()[function].node));
    }

    // `coroutine.finally(co, callback)`: the callback runs as `callback(status, ...)` once `co` finishes, errors or closes.
    static bool IsCoroutineFinally(const std::shared_ptr<Expression> &callee) {
        const auto member = NodeCast<MemberExpressionNode>(callee);
        if (!member || !IsNamed(member->table, "coroutine"))
            return false;
        if (const auto key = AsLiteral<StringLiteralNode>(member->key))
            return key->value == "finally";
        return IsNamed(member->key, "finally");
    }

  private:
    static bool IsGeneratedArgument(const std::string &name) {
        if (name.size() < 4 || name.compare(0, 3, "arg") != 0 || !std::isdigit(static_cast<unsigned char>(name[3])))
            return false;
        for (size_t index = 4; index < name.size(); ++index)
            if (name[index] != '_' && !std::isdigit(static_cast<unsigned char>(name[index])))
                return false;
        return true;
    }

    static std::string TypeName(const std::shared_ptr<Expression> &type) {
        if (const auto identifier = NodeCast<IdentifierExpressionNode>(type); identifier && identifier->identifier)
            return identifier->identifier->name;
        return {};
    }

    static std::vector<std::string> PreferredNames(const std::string &type) {
        if (type == "boolean")
            return {"flag"};
        if (type == "number")
            return {"value"};
        if (type == "string")
            return {"text"};
        if (type == "table")
            return {"data"};
        if (type == "thread")
            return {"co", "thread"};
        if (type == "any")
            return {"value"};
        return {};
    }

    struct UsageKind {
        bool boolean = false;
        bool table = false;
        bool number = false;
        bool string = false;
    };

    static bool IsNamed(const std::shared_ptr<Expression> &expression, const std::string &name) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->name == name;
    }

    using Usages = boost::unordered_flat_map<std::string, UsageKind>;

    static UsageKind *UsageOf(const std::shared_ptr<Expression> &expression, Usages &usages) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier)
            return nullptr;
        const auto found = usages.find(identifier->identifier->name);
        return found == usages.end() ? nullptr : &found->second;
    }

    static void ScanExpression(const std::shared_ptr<Expression> &expression, Usages &usages, bool condition = false) {
        if (!expression)
            return;
        if (auto *kind = UsageOf(expression, usages)) {
            kind->boolean = kind->boolean || condition;
            return;
        }
        const auto mark = [&](const std::shared_ptr<Expression> &operand, bool UsageKind::*field) {
            if (auto *kind = UsageOf(operand, usages))
                kind->*field = true;
        };
        switch (expression->nodeKind) {
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expression);
            mark(member->table, &UsageKind::table);
            ScanExpression(member->table, usages);
            ScanExpression(member->key, usages);
            return;
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(expression);
            mark(index->left, &UsageKind::table);
            ScanExpression(index->left, usages);
            ScanExpression(index->right, usages);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(expression);
            mark(call->calledOn, &UsageKind::table);
            ScanExpression(call->calledOn, usages);
            for (const auto &argument : call->arguments)
                ScanExpression(argument, usages);
            return;
        }
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(expression);
            const bool isIterator = IsNamed(call->callee, "pairs") || IsNamed(call->callee, "ipairs") || IsNamed(call->callee, "next");
            ScanExpression(call->callee, usages);
            for (const auto &argument : call->arguments) {
                if (isIterator)
                    mark(argument, &UsageKind::table);
                ScanExpression(argument, usages);
            }
            return;
        }
        case ASTNodeKind::UnaryExpression: {
            const auto unary = std::static_pointer_cast<UnaryExpressionNode>(expression);
            if (unary->op == "#")
                mark(unary->operand, &UsageKind::table);
            ScanExpression(unary->operand, usages, unary->op == "not " ? true : condition);
            return;
        }
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
            if (binary->op == "and" || binary->op == "or") {
                ScanExpression(binary->left, usages, condition);
                ScanExpression(binary->right, usages, condition);
                return;
            }
            if (binary->op == "..") {
                mark(binary->left, &UsageKind::string);
                mark(binary->right, &UsageKind::string);
            } else if (binary->op == "+" || binary->op == "-" || binary->op == "*" || binary->op == "/" || binary->op == "%" || binary->op == "^") {
                mark(binary->left, &UsageKind::number);
                mark(binary->right, &UsageKind::number);
            }
            ScanExpression(binary->left, usages);
            ScanExpression(binary->right, usages);
            return;
        }
        case ASTNodeKind::IfExpression: {
            const auto conditional = std::static_pointer_cast<IfExpressionNode>(expression);
            ScanExpression(conditional->condition, usages, true);
            ScanExpression(conditional->thenExpr, usages);
            ScanExpression(conditional->elseExpr, usages);
            return;
        }
        case ASTNodeKind::LiteralValue: {
            if (const auto table = AsLiteral<TableLiteralNode>(expression))
                for (const auto &entry : table->expressions)
                    ScanExpression(entry, usages);
            return;
        }
        default:
            return;
        }
    }

    static void ScanStatement(const std::shared_ptr<Statement> &statement, Usages &usages) {
        if (!statement)
            return;
        if (statement->nodeKind == ASTNodeKind::IfStatement) {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            ScanExpression(branch->condition, usages, true);
        } else if (statement->nodeKind == ASTNodeKind::WhileStatement) {
            ScanExpression(std::static_pointer_cast<WhileStatementNode>(statement)->condition, usages, true);
        } else if (statement->nodeKind == ASTNodeKind::RepeatStatement) {
            ScanExpression(std::static_pointer_cast<RepeatStatementNode>(statement)->condition, usages, true);
        } else if (statement->nodeKind == ASTNodeKind::ForGeneral) {
            if (auto *kind = UsageOf(std::static_pointer_cast<ForGeneralNode>(statement)->generator, usages))
                kind->table = true;
        } else if (statement->nodeKind == ASTNodeKind::ForNumeric) {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            for (const auto *bound : {&loop->startVariable, &loop->increaseBy, &loop->maxIncreased})
                if (auto *kind = UsageOf(*bound, usages))
                    kind->number = true;
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { ScanExpression(expression, usages); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                ScanStatement(child, usages);
        });
    }

    static std::string TypeOfUsage(const UsageKind &kind) {
        if (kind.table)
            return "table";
        if (kind.boolean)
            return "boolean";
        if (kind.number)
            return "number";
        if (kind.string)
            return "string";
        return "any";
    }

    static void RenameParameters(Fission::ScopeMap &map, uint32_t function, bool inferUntyped, bool finallyCallback) {
        const auto &node = *map.Functions()[function].node;
        if (!node.lpFunctionBody)
            return;
        struct Generated {
            int32_t index;
            uint32_t binding;
            std::string type;
        };
        std::vector<Generated> parameters;
        Usages usages;
        for (const auto &[index, argument] : node.argumentsNames) {
            const uint32_t binding = argument ? map.Of(argument->argumentName) : Fission::ScopeMap::kNone;
            if (binding == Fission::ScopeMap::kNone || !IsGeneratedArgument(map.Bindings()[binding].name))
                continue;
            parameters.push_back({index, binding, argument->type ? TypeName(*argument->type) : std::string{}});
            usages.try_emplace(map.Bindings()[binding].name);
        }
        if (parameters.empty())
            return;
        std::ranges::sort(parameters, {}, &Generated::index);
        if (inferUntyped) {
            for (const auto &statement : node.lpFunctionBody->body)
                ScanStatement(statement, usages);
            for (auto &parameter : parameters)
                if (parameter.type.empty())
                    parameter.type = TypeOfUsage(usages[map.Bindings()[parameter.binding].name]);
        }
        const Fission::ScopeMap::Span whole{map.Functions()[function].begin, map.Functions()[function].end};
        for (const auto &parameter : parameters) {
            const auto name = [&](const std::string &wanted) { return !map.Spells(wanted, whole) && map.Rename(parameter.binding, wanted); };
            const std::vector<std::string> leaves =
                parameter.index == 0 && finallyCallback ? std::vector<std::string>{"status"} : PreferredNames(parameter.type);
            bool named = map.Bindings()[parameter.binding].uncertain || leaves.empty() || std::ranges::any_of(leaves, name);
            for (size_t suffix = 2; !named && suffix < 1000; ++suffix)
                named = name(leaves.front() + std::to_string(suffix));
        }
    }

    static void CollectFinallyCallbacks(const std::shared_ptr<Statement> &statement, std::unordered_set<const FunctionDeclarationNode *> &out) {
        ScopeAwareRenamer::ForEachPart(
            statement, [&](const std::shared_ptr<Statement> &inner) { CollectFinallyCallbacks(inner, out); },
            [&](const std::shared_ptr<Expression> &expression) { CollectFinallyCallbacksIn(expression, out); }
        );
    }

    static void CollectFinallyCallbacksIn(const std::shared_ptr<Expression> &expression, std::unordered_set<const FunctionDeclarationNode *> &out) {
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            CollectFinallyCallbacks(function->lpFunctionBody, out);
            return;
        }
        if (const auto *call = NodeAs<CallExpressionNode>(expression); call && call->arguments.size() >= 2 && IsCoroutineFinally(call->callee))
            if (const auto *callback = NodeAs<FunctionDeclarationNode>(call->arguments[1]))
                out.insert(callback);
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectFinallyCallbacksIn(child, out); });
    }
};
