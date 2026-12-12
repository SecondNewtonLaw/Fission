//
// Created by Dottik on 25/9/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"

#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

class ExportDeclarationRewriter {
  public:
    static void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        if (statements.empty())
            return;
        const auto ret = NodeCast<ReturnStatementNode>(statements.back());
        if (!ret || ret->returnValues.size() != 1)
            return;
        const auto call = NodeCast<CallExpressionNode>(ret->returnValues.front());
        const auto freeze = call ? NodeCast<MemberExpressionNode>(call->callee) : nullptr;
        if (!call || !freeze || !IsName(freeze->table, "table") || !IsKey(freeze->key, "freeze") || call->arguments.size() != 1)
            return;
        const auto tableId = NodeCast<IdentifierExpressionNode>(call->arguments.front());
        if (!tableId || !tableId->identifier)
            return;
        const std::string tableName = tableId->identifier->name;

        size_t tableIndex = statements.size();
        std::shared_ptr<TableLiteralNode> table;
        for (size_t i = 0; i + 1 < statements.size(); ++i) {
            Fission::CheckDecompileDeadline();
            const auto decl = NodeCast<VariableDeclarationNode>(statements[i]);
            if (decl && IsName(decl->identifier, tableName)) {
                if (tableIndex != statements.size())
                    return;
                tableIndex = i;
                table = AsLiteral<TableLiteralNode>(decl->value);
            }
        }
        if (!table)
            return;

        std::unordered_map<std::string, std::shared_ptr<Expression>> entries;
        std::vector<std::string> entryOrder;
        for (const auto &entry : table->expressions) {
            const auto pair = NodeCast<BinaryExpressionNode>(entry);
            const auto id = pair ? NodeCast<IdentifierExpressionNode>(pair->left) : nullptr;
            if (!pair || pair->op != "=" || !id || !id->identifier || !ValidName(id->identifier->name) || !pair->right ||
                !entries.emplace(id->identifier->name, pair->right).second)
                return;
            entryOrder.push_back(id->identifier->name);
        }

        std::unordered_map<std::string, size_t> functionSources;
        std::unordered_map<std::string, std::string> functionNames;
        std::unordered_set<std::string> keys;
        for (const auto &name : entryOrder)
            keys.insert(name);
        for (size_t i = tableIndex + 1; i + 1 < statements.size(); ++i) {
            if (NodeCast<ClassDeclarationNode>(statements[i]))
                return;
            if (const auto fn = NodeCast<FunctionDeclarationNode>(statements[i]); fn && fn->functionName.starts_with(tableName + ".")) {
                const std::string key = fn->functionName.substr(tableName.size() + 1);
                if (!ValidName(key) || !functionSources.emplace(key, i).second)
                    return;
                keys.insert(key);
            }
            const auto assignment = NodeCast<AssignmentStatementNode>(statements[i]);
            const auto member = assignment ? NodeCast<MemberExpressionNode>(assignment->left) : nullptr;
            if (!member || !IsName(member->table, tableName))
                continue;
            const auto key = AsLiteral<StringLiteralNode>(member->key);
            if (!key || !ValidName(key->value))
                return;
            keys.insert(key->value);
            const auto rhs = NodeCast<IdentifierExpressionNode>(assignment->right);
            if (!rhs || !rhs->identifier || functionSources.contains(key->value))
                continue;
            for (size_t j = 0; j < i; ++j) {
                const auto fn = NodeCast<FunctionDeclarationNode>(statements[j]);
                if (fn && fn->bIsLocalDeclaration && fn->functionName == rhs->identifier->name) {
                    functionSources.emplace(key->value, j);
                    functionNames.emplace(key->value, rhs->identifier->name);
                    break;
                }
            }
        }
        for (const auto &key : entryOrder) {
            const auto rhs = NodeCast<IdentifierExpressionNode>(entries.at(key));
            if (!rhs || !rhs->identifier || functionSources.contains(key))
                continue;
            for (size_t j = 0; j < tableIndex; ++j)
                if (const auto fn = NodeCast<FunctionDeclarationNode>(statements[j]);
                    fn && fn->bIsLocalDeclaration && fn->functionName == rhs->identifier->name) {
                    functionSources.emplace(key, j);
                    functionNames.emplace(key, rhs->identifier->name);
                    break;
                }
        }
        if (keys.empty())
            return;
        for (size_t i = 0; i + 1 < statements.size(); ++i)
            if (i != tableIndex && !WalkStatement(statements[i], tableName, keys, false))
                return;

        // Built before any of the rewrites below mutate names.
        std::unordered_map<std::string, size_t> mentionCount;
        for (size_t j = 0; j + 1 < statements.size(); ++j) {
            if (j == tableIndex)
                continue;
            std::unordered_set<std::string> names;
            ScopeAwareRenamer::CollectIdentifierNames(statements[j], names);
            for (const auto &name : names)
                ++mentionCount[name];
        }

        std::unordered_set<size_t> deadLocals;
        for (size_t i = 0; i < tableIndex; ++i) {
            const auto decl = NodeCast<VariableDeclarationNode>(statements[i]);
            const auto id = decl ? NodeCast<IdentifierExpressionNode>(decl->identifier) : nullptr;
            if (!id || !id->identifier || !entries.contains(id->identifier->name) || functionSources.contains(id->identifier->name) ||
                !(AsLiteral<NumberLiteralNode>(decl->value) || AsLiteral<IntegerLiteralNode>(decl->value) || AsLiteral<StringLiteralNode>(decl->value) ||
                  AsLiteral<BooleanLiteralNode>(decl->value) || AsLiteral<NilLiteralNode>(decl->value)))
                continue;
            std::unordered_set<std::string> ownNames;
            ScopeAwareRenamer::CollectIdentifierNames(statements[i], ownNames);
            const auto mentions = mentionCount.find(id->identifier->name);
            const size_t otherMentions = mentions == mentionCount.end() ? 0 : mentions->second;
            const size_t ownMentions = ownNames.contains(id->identifier->name) ? 1U : 0U;
            if (otherMentions <= ownMentions)
                deadLocals.insert(i);
        }
        // a value computed before its export table reads as a local the entry names
        for (const auto &key : entryOrder) {
            const auto rhs = NodeCast<IdentifierExpressionNode>(entries.at(key));
            if (!rhs || !rhs->identifier || functionSources.contains(key))
                continue;
            for (size_t i = 0; i < tableIndex; ++i) {
                const auto decl = NodeCast<VariableDeclarationNode>(statements[i]);
                if (!decl || !IsName(decl->identifier, rhs->identifier->name))
                    continue;
                const auto mentions = mentionCount.find(rhs->identifier->name);
                if ((AsLiteral<NumberLiteralNode>(decl->value) || AsLiteral<IntegerLiteralNode>(decl->value) || AsLiteral<StringLiteralNode>(decl->value) ||
                     AsLiteral<BooleanLiteralNode>(decl->value)) &&
                    (mentions == mentionCount.end() || mentions->second <= 1)) {
                    entries[key] = decl->value;
                    deadLocals.insert(i);
                }
                break;
            }
        }

        std::unordered_map<std::string, std::shared_ptr<Expression>> foldedInitializers;
        std::unordered_set<size_t> foldedAssignments;
        for (size_t i = tableIndex + 1; i + 1 < statements.size(); ++i) {
            if (NodeCast<CommentNode>(statements[i]))
                continue;
            const auto assignment = NodeCast<AssignmentStatementNode>(statements[i]);
            const auto member = assignment ? NodeCast<MemberExpressionNode>(assignment->left) : nullptr;
            const auto key = member && IsName(member->table, tableName) ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            if (!key || !entries.contains(key->value) || functionSources.contains(key->value) || !AsLiteral<NilLiteralNode>(entries.at(key->value)) ||
                foldedInitializers.contains(key->value))
                break;
            foldedInitializers.emplace(key->value, assignment->right);
            foldedAssignments.insert(i);
        }

        for (const auto &[key, oldName] : functionNames)
            if (oldName != key)
                for (size_t i = functionSources.at(key); i + 1 < statements.size(); ++i)
                    ScopeAwareRenamer::RenameInStatement(statements[i], oldName, key);

        std::vector<std::shared_ptr<Statement>> result;
        result.reserve(statements.size() + entryOrder.size());
        std::unordered_set<std::string> declared;
        for (size_t i = 0; i + 1 < statements.size(); ++i) {
            if (deadLocals.contains(i))
                continue;
            if (foldedAssignments.contains(i))
                continue;
            if (i == tableIndex) {
                for (const auto &key : entryOrder) {
                    if (functionSources.contains(key))
                        continue;
                    auto decl = Fission::MakeShared<VariableDeclarationNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(key)),
                        foldedInitializers.contains(key) ? foldedInitializers.at(key) : entries.at(key)
                    );
                    decl->bExported = true;
                    WalkExpression(decl->value, tableName, keys, true);
                    result.push_back(std::move(decl));
                    declared.insert(key);
                }
                continue;
            }
            auto stmt = statements[i];
            if (auto fn = NodeCast<FunctionDeclarationNode>(stmt)) {
                for (const auto &[key, source] : functionSources)
                    if (source == i) {
                        fn->functionName = key;
                        fn->bExported = true;
                        fn->bIsLocalDeclaration = false;
                        declared.insert(key);
                        break;
                    }
            }
            const auto assignment = NodeCast<AssignmentStatementNode>(stmt);
            const auto member = assignment ? NodeCast<MemberExpressionNode>(assignment->left) : nullptr;
            if (member && IsName(member->table, tableName)) {
                const auto key = AsLiteral<StringLiteralNode>(member->key);
                if (key && functionNames.contains(key->value) && IsName(assignment->right, key->value))
                    continue;
                if (key && !declared.contains(key->value)) {
                    auto decl = Fission::MakeShared<VariableDeclarationNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(key->value)), assignment->right
                    );
                    decl->bExported = true;
                    stmt = std::move(decl);
                    declared.insert(key->value);
                }
            }
            if (auto comment = NodeCast<CommentNode>(stmt);
                comment && comment->bIsInformational && comment->comment.find(tableName) != std::string::npos)
                continue;
            WalkStatement(stmt, tableName, keys, true);
            result.push_back(std::move(stmt));
        }
        statements = std::move(result);
    }

  private:
    static bool IsName(const std::shared_ptr<Expression> &expr, const std::string &name) {
        const auto id = NodeCast<IdentifierExpressionNode>(expr);
        return id && id->identifier && id->identifier->name == name;
    }

    static bool IsKey(const std::shared_ptr<Expression> &expr, const std::string &key) {
        const auto str = AsLiteral<StringLiteralNode>(expr);
        return str && str->value == key;
    }

    static bool ValidName(const std::string &name) {
        static const std::unordered_set<std::string> reserved = {"and",   "break", "do",  "else", "elseif", "end",    "false", "for",  "function", "if",   "in",
                                                                 "local", "nil",   "not", "or",   "repeat", "return", "then",  "true", "until",    "while"};
        return ScopeAwareRenamer::IsBareIdentifier(name) && !reserved.contains(name);
    }

    static bool WalkExpression(std::shared_ptr<Expression> &expr, const std::string &table, const std::unordered_set<std::string> &keys, bool rewrite) {
        if (!expr)
            return true;
        if (auto member = NodeCast<MemberExpressionNode>(expr)) {
            if (IsName(member->table, table)) {
                const auto key = AsLiteral<StringLiteralNode>(member->key);
                if (!key || !keys.contains(key->value))
                    return false;
                if (rewrite)
                    expr = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(key->value));
                return true;
            }
            return WalkExpression(member->table, table, keys, rewrite) && WalkExpression(member->key, table, keys, rewrite);
        }
        if (IsName(expr, table))
            return false;
        if (auto fn = NodeCast<FunctionDeclarationNode>(expr)) {
            for (const auto &[_, arg] : fn->argumentsNames) {
                const auto id = arg ? NodeCast<IdentifierExpressionNode>(arg->argumentName) : nullptr;
                if (id && id->identifier && (id->identifier->name == table || keys.contains(id->identifier->name)))
                    return false;
            }
            return fn->lpFunctionBody && WalkBlock(fn->lpFunctionBody->body, table, keys, rewrite, true);
        }
        if (auto call = NodeCast<CallExpressionNode>(expr)) {
            if (!WalkExpression(call->callee, table, keys, rewrite))
                return false;
            for (auto &arg : call->arguments)
                if (!WalkExpression(arg, table, keys, rewrite))
                    return false;
        } else if (auto call = NodeCast<NameCallExpressionNode>(expr)) {
            if (!WalkExpression(call->calledOn, table, keys, rewrite))
                return false;
            for (auto &arg : call->arguments)
                if (!WalkExpression(arg, table, keys, rewrite))
                    return false;
        } else if (auto binary = NodeCast<BinaryExpressionNode>(expr)) {
            return WalkExpression(binary->left, table, keys, rewrite) && WalkExpression(binary->right, table, keys, rewrite);
        } else if (auto binary = NodeCast<CompoundBinaryExpressionNode>(expr)) {
            return WalkExpression(binary->left, table, keys, rewrite) && WalkExpression(binary->right, table, keys, rewrite);
        } else if (auto index = NodeCast<IndexExpressionNode>(expr)) {
            return WalkExpression(index->left, table, keys, rewrite) && WalkExpression(index->right, table, keys, rewrite);
        } else if (auto conditional = NodeCast<IfExpressionNode>(expr)) {
            return WalkExpression(conditional->condition, table, keys, rewrite) && WalkExpression(conditional->thenExpr, table, keys, rewrite) &&
                   WalkExpression(conditional->elseExpr, table, keys, rewrite);
        } else if (auto unary = NodeCast<UnaryExpressionNode>(expr)) {
            return WalkExpression(unary->operand, table, keys, rewrite);
        } else if (auto literal = AsLiteral<TableLiteralNode>(expr)) {
            for (auto &entry : literal->expressions)
                if (!WalkExpression(entry, table, keys, rewrite))
                    return false;
        }
        return true;
    }

    static bool WalkBlock(
        std::vector<std::shared_ptr<Statement>> &stmts, const std::string &table, const std::unordered_set<std::string> &keys, bool rewrite,
        bool inFunction = false
    ) {
        for (auto &stmt : stmts)
            if (!WalkStatement(stmt, table, keys, rewrite, inFunction))
                return false;
        return true;
    }

    static bool WalkStatement(
        std::shared_ptr<Statement> &stmt, const std::string &table, const std::unordered_set<std::string> &keys, bool rewrite, bool inFunction = false
    ) {
        if (NodeCast<CommentNode>(stmt) || NodeCast<BreakStatementNode>(stmt) ||
            NodeCast<ContinueStatementNode>(stmt))
            return true;
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            const auto id = NodeCast<IdentifierExpressionNode>(decl->identifier);
            return !IsName(decl->identifier, table) && !(inFunction && id && id->identifier && keys.contains(id->identifier->name)) &&
                   WalkExpression(decl->value, table, keys, rewrite);
        }
        if (auto assignment = NodeCast<AssignmentStatementNode>(stmt))
            return WalkExpression(assignment->left, table, keys, rewrite) && WalkExpression(assignment->right, table, keys, rewrite);
        if (auto ret = NodeCast<ReturnStatementNode>(stmt)) {
            for (auto &value : ret->returnValues)
                if (!WalkExpression(value, table, keys, rewrite))
                    return false;
            return true;
        }
        if (auto block = NodeCast<BlockStatementNode>(stmt))
            return WalkBlock(block->body, table, keys, rewrite, inFunction);
        if (auto branch = NodeCast<IfStatementNode>(stmt))
            return WalkExpression(branch->condition, table, keys, rewrite) &&
                   (!branch->thenBranch || WalkBlock(branch->thenBranch->body, table, keys, rewrite, inFunction)) &&
                   (!branch->elseBranch || WalkBlock(branch->elseBranch->body, table, keys, rewrite, inFunction));
        if (auto loop = NodeCast<WhileStatementNode>(stmt))
            return WalkExpression(loop->condition, table, keys, rewrite) && (!loop->body || WalkBlock(loop->body->body, table, keys, rewrite, inFunction));
        if (auto loop = NodeCast<RepeatStatementNode>(stmt))
            return (!loop->body || WalkBlock(loop->body->body, table, keys, rewrite, inFunction)) && WalkExpression(loop->condition, table, keys, rewrite);
        if (auto loop = NodeCast<ForNumericNode>(stmt))
            return WalkExpression(loop->startVariable, table, keys, rewrite) && WalkExpression(loop->maxIncreased, table, keys, rewrite) &&
                   WalkExpression(loop->increaseBy, table, keys, rewrite) &&
                   (!loop->lpLoopBody || WalkBlock(loop->lpLoopBody->body, table, keys, rewrite, inFunction));
        if (auto loop = NodeCast<ForGeneralNode>(stmt))
            return WalkExpression(loop->generator, table, keys, rewrite) && WalkExpression(loop->state, table, keys, rewrite) &&
                   WalkExpression(loop->index, table, keys, rewrite) && (!loop->body || WalkBlock(loop->body->body, table, keys, rewrite, inFunction));
        if (auto expr = NodeCast<ExpressionStatementNode>(stmt))
            return WalkExpression(expr->expression, table, keys, rewrite);
        if (auto expr = NodeCast<Expression>(stmt)) {
            auto copy = expr;
            return WalkExpression(copy, table, keys, rewrite);
        }
        return false;
    }
};
