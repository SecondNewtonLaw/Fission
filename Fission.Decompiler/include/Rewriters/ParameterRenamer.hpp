// Gives typed `argN` parameters a conventional name (boolean -> flag, number -> value, ...).
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cctype>
#include <memory>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

class ParameterRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements, bool inferUntyped = false) {
        m_inferUntyped = inferUntyped;
        ProcessStatements(statements);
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
    bool m_inferUntyped = false;
    std::unordered_set<const FunctionDeclarationNode *> m_finallyCallbacks;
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
            return {"flag", "enabled", "condition", "active", "state"};
        if (type == "number")
            return {"value", "amount", "count", "size", "index"};
        if (type == "string")
            return {"text", "message", "format"};
        if (type == "table")
            return {"data", "object", "source", "target"};
        if (type == "thread")
            return {"co", "thread"};
        if (type == "any")
            return {"value", "object", "data"};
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


    void RenameFunction(const std::shared_ptr<FunctionDeclarationNode> &function) {
        if (!function || !function->lpFunctionBody || std::ranges::none_of(function->argumentsNames, [](const auto &entry) {
                const auto identifier = entry.second ? NodeCast<IdentifierExpressionNode>(entry.second->argumentName) : nullptr;
                return identifier && identifier->identifier && IsGeneratedArgument(identifier->identifier->name);
            }))
            return;
        std::unordered_set<std::string> usedLeaves;
        boost::unordered_flat_set<std::string> occupiedNames;
        for (const auto &statement : function->lpFunctionBody->body)
            ScopeAwareRenamer::CollectIdentifierNames(statement, occupiedNames);
        std::vector<std::pair<std::string, std::string>> candidates;
        Usages usages;
        if (m_inferUntyped) {
            for (const auto &[index, argument] : function->argumentsNames)
                if (const auto identifier = argument ? NodeCast<IdentifierExpressionNode>(argument->argumentName) : nullptr;
                    identifier && identifier->identifier && IsGeneratedArgument(identifier->identifier->name))
                    usages.try_emplace(identifier->identifier->name);
            if (!usages.empty())
                for (const auto &statement : function->lpFunctionBody->body)
                    ScanStatement(statement, usages);
        }
        for (const auto &[index, argument] : function->argumentsNames) {
            if (!argument)
                continue;
            const auto identifier = NodeCast<IdentifierExpressionNode>(argument->argumentName);
            if (!identifier || !identifier->identifier || !IsGeneratedArgument(identifier->identifier->name))
                continue;
            std::string type = argument->type ? TypeName(*argument->type) : std::string{};
            if (type.empty() && m_inferUntyped)
                type = TypeOfUsage(usages[identifier->identifier->name]);
            const std::vector<std::string> leaves =
                index == 0 && m_finallyCallbacks.contains(function.get()) ? std::vector<std::string>{"status"} : PreferredNames(type);
            bool chosen = false;
            for (const std::string &leaf : leaves) {
                if (usedLeaves.contains(leaf) || occupiedNames.contains(leaf))
                    continue;
                usedLeaves.insert(leaf);
                candidates.emplace_back(identifier->identifier->name, leaf);
                chosen = true;
                break;
            }
            if (chosen || leaves.empty())
                continue;
            for (size_t suffix = 2; suffix < 1000; ++suffix) {
                const std::string candidate = leaves.front() + std::to_string(suffix);
                if (usedLeaves.contains(candidate) || occupiedNames.contains(candidate))
                    continue;
                usedLeaves.insert(candidate);
                candidates.emplace_back(identifier->identifier->name, candidate);
                break;
            }
        }
        if (candidates.empty())
            return;
        auto *body = &function->lpFunctionBody->body;
        bool occupiedReady = true;
        ScopeAwareRenamer::Run(
            function->lpFunctionBody->body,
            [body, candidates](const std::vector<std::shared_ptr<Statement>> &scope) {
                return &scope == body ? candidates : std::vector<std::pair<std::string, std::string>>{};
            },
            /*includeParams=*/true, function, nullptr, &occupiedNames, &occupiedReady
        );
    }

    void ProcessExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            RenameFunction(function);
            if (function->lpFunctionBody)
                ProcessStatements(function->lpFunctionBody->body);
            return;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression); call && call->arguments.size() >= 2 && IsCoroutineFinally(call->callee))
            if (const auto callback = NodeCast<FunctionDeclarationNode>(call->arguments[1]))
                m_finallyCallbacks.insert(callback.get());
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { ProcessExpression(child); });
    }

    void ProcessStatements(std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                RenameFunction(function);
                if (function->lpFunctionBody)
                    ProcessStatements(function->lpFunctionBody->body);
                continue;
            }
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { ProcessExpression(expression); });
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { ProcessStatements(body); });
        }
    }
};
