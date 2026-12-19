// Removes immutable top-level local copies of unmodified function parameters.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

class ParameterAliasEliminator {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ProcessBlocks(statements, {});
        EliminateAliases(statements, {});
    }

  private:
    struct Usage {
        std::unordered_map<std::string, int> declarations;
        std::unordered_set<std::string> writes;
        std::unordered_set<std::string> nestedMentions;
    };

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier || identifier->identifier->bIsGlobal)
            return nullptr;
        return &identifier->identifier->name;
    }

    static void RecordDeclaration(Usage &usage, const std::shared_ptr<Expression> &identifier) {
        if (const auto *name = NameOf(identifier))
            ++usage.declarations[*name];
    }

    static void RecordTarget(Usage &usage, const std::shared_ptr<Expression> &target) {
        if (const auto *name = NameOf(target))
            usage.writes.insert(*name);
    }

    static void ScanExpression(const std::shared_ptr<Expression> &expression, Usage &usage, const bool nestedFunction) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            if (nestedFunction)
                usage.nestedMentions.insert(*name);
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                ScanBlock(function->lpFunctionBody->body, usage, true);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { ScanExpression(child, usage, nestedFunction); });
    }

    static void ScanCallResultNames(const std::shared_ptr<Expression> &expression, Usage &usage, const bool nestedFunction) {
        const auto call = NodeCast<CallExpressionNode>(expression);
        const auto method = NodeCast<NameCallExpressionNode>(expression);
        const auto &rets = call ? call->rets : method ? method->rets : std::vector<std::shared_ptr<Expression>>{};
        const bool local = call ? call->bIsLocalDeclaration : method ? method->bIsLocalDeclaration : false;
        for (const auto &ret : rets) {
            if (local && !nestedFunction)
                RecordDeclaration(usage, ret);
            else
                RecordTarget(usage, ret);
        }
        if (call) {
            ScanExpression(call->callee, usage, nestedFunction);
            for (const auto &argument : call->arguments)
                ScanExpression(argument, usage, nestedFunction);
        } else if (method) {
            ScanExpression(method->calledOn, usage, nestedFunction);
            for (const auto &argument : method->arguments)
                ScanExpression(argument, usage, nestedFunction);
        }
    }

    static void ScanStatement(const std::shared_ptr<Statement> &statement, Usage &usage, const bool nestedFunction) {
        if (!statement)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->bIsLocalDeclaration && !function->functionName.empty())
                RecordTarget(usage, Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(function->functionName)));
            if (nestedFunction) {
                if (!function->functionName.empty())
                    usage.nestedMentions.insert(function->functionName);
                for (const auto &[_, argument] : function->argumentsNames)
                    if (argument)
                        if (const auto *name = NameOf(argument->argumentName))
                            ++usage.declarations[*name];
                if (function->lpFunctionBody)
                    ScanBlock(function->lpFunctionBody->body, usage, true);
            } else if (function->lpFunctionBody) {
                Usage inner;
                ScanBlock(function->lpFunctionBody->body, inner, true);
                for (const auto &captured : function->capturedNames) {
                    usage.nestedMentions.insert(captured);
                    if (inner.writes.contains(captured))
                        usage.writes.insert(captured);
                }
            }
            return;
        }
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            RecordDeclaration(usage, declaration->identifier);
            ScanExpression(declaration->value, usage, nestedFunction);
            for (const auto &extra : declaration->extraIdentifiers)
                RecordDeclaration(usage, extra);
            for (const auto &extra : declaration->extraValues)
                ScanExpression(extra, usage, nestedFunction);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            RecordTarget(usage, assignment->left);
            ScanExpression(assignment->right, usage, nestedFunction);
            for (const auto &extra : assignment->extraLeft)
                RecordTarget(usage, extra);
            for (const auto &extra : assignment->extraRight)
                ScanExpression(extra, usage, nestedFunction);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            RecordTarget(usage, compound->left);
            ScanExpression(compound->right, usage, nestedFunction);
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto wrapped = std::static_pointer_cast<ExpressionStatementNode>(statement);
            ScanCallResultNames(wrapped->expression, usage, nestedFunction);
            if (!NodeCast<CallExpressionNode>(wrapped->expression) && !NodeCast<NameCallExpressionNode>(wrapped->expression))
                ScanExpression(wrapped->expression, usage, nestedFunction);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            RecordDeclaration(usage, loop->loopVariable);
            ScanExpression(loop->startVariable, usage, nestedFunction);
            ScanExpression(loop->maxIncreased, usage, nestedFunction);
            ScanExpression(loop->increaseBy, usage, nestedFunction);
            if (loop->lpLoopBody)
                ScanBlock(loop->lpLoopBody->body, usage, nestedFunction);
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            ScanExpression(loop->generator, usage, nestedFunction);
            for (const auto &variable : loop->loopVariables)
                RecordDeclaration(usage, variable);
            if (loop->body)
                ScanBlock(loop->body->body, usage, nestedFunction);
            return;
        }
        default: {
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { ScanExpression(expression, usage, nestedFunction); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { ScanBlock(body, usage, nestedFunction); });
            return;
        }
        }
    }

    static void ScanBlock(const std::vector<std::shared_ptr<Statement>> &body, Usage &usage, const bool nestedFunction) {
        for (const auto &statement : body)
            ScanStatement(statement, usage, nestedFunction);
    }

    using AliasMap = std::unordered_map<std::string, std::shared_ptr<Expression>>;

    static void ReplaceInExpression(std::shared_ptr<Expression> &expression, const AliasMap &aliases) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            const auto found = aliases.find(*name);
            if (found != aliases.end()) {
                expression = CloneExpression(found->second);
                return;
            }
        }
        if (NodeCast<FunctionDeclarationNode>(expression))
            return;
        if (const auto table = NodeCast<TableLiteralNode>(expression)) {
            for (auto &entry : table->expressions) {
                if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                    if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                        ReplaceInExpression(pair->left, aliases);
                    ReplaceInExpression(pair->right, aliases);
                    continue;
                }
                ReplaceInExpression(entry, aliases);
            }
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            ReplaceInExpression(const_cast<std::shared_ptr<Expression> &>(child), aliases);
        });
    }

    static void ReplaceInStatement(const std::shared_ptr<Statement> &statement, const AliasMap &aliases) {
        if (!statement || NodeCast<FunctionDeclarationNode>(statement))
            return;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            ReplaceInExpression(const_cast<std::shared_ptr<Expression> &>(expression), aliases);
        });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                ReplaceInStatement(inner, aliases);
        });
    }

    static const VariableDeclarationNode *AliasCandidate(const std::shared_ptr<Statement> &statement) {
        const auto *declaration = NodeAs<VariableDeclarationNode>(statement);
        if (!declaration || declaration->bExported || declaration->bRetain || declaration->bDroppedStore || !declaration->extraIdentifiers.empty() ||
            !declaration->extraValues.empty() || !declaration->value)
            return nullptr;
        const auto *alias = NameOf(declaration->identifier);
        const auto *source = NameOf(declaration->value);
        return alias && source && *alias != *source ? declaration : nullptr;
    }

    static void EliminateAliases(std::vector<std::shared_ptr<Statement>> &body, const std::unordered_set<std::string> &parameters) {
        for (int pass = 0; pass < 64; ++pass) {
            // the usage scan walks the whole subtree; a block with no `local a = b` has nothing to ask it
            if (std::ranges::none_of(body, [](const std::shared_ptr<Statement> &statement) { return AliasCandidate(statement) != nullptr; }))
                break;
            std::unordered_map<std::string, size_t> topLevelDeclaration;
            for (size_t index = 0; index < body.size(); ++index) {
                const auto declaration = NodeCast<VariableDeclarationNode>(body[index]);
                if (!declaration || !declaration->extraIdentifiers.empty() || declaration->bExported || declaration->bDroppedStore)
                    continue;
                if (const auto *name = NameOf(declaration->identifier))
                    if (!topLevelDeclaration.contains(*name))
                        topLevelDeclaration.emplace(*name, index);
            }
            Usage usage;
            ScanBlock(body, usage, false);
            AliasMap replacements;
            std::vector<bool> remove(body.size(), false);
            bool removed = false;
            for (size_t index = 0; index < body.size(); ++index) {
                const auto *declaration = AliasCandidate(body[index]);
                if (!declaration)
                    continue;
                const auto *alias = NameOf(declaration->identifier);
                const auto *source = NameOf(declaration->value);
                const bool parameterSource = parameters.contains(*source) && usage.declarations[*source] == 0;
                const auto sourceDecl = topLevelDeclaration.find(*source);
                const bool localSource = sourceDecl != topLevelDeclaration.end() && sourceDecl->second < index &&
                                         usage.declarations[*source] == 1;
                if ((!parameterSource && !localSource) || usage.writes.contains(*source))
                    continue;
                if (usage.declarations[*alias] != 1 || usage.writes.contains(*alias) || usage.nestedMentions.contains(*alias))
                    continue;
                std::shared_ptr<Expression> replacement = declaration->value;
                if (const auto prior = replacements.find(*source); prior != replacements.end())
                    replacement = prior->second;
                replacements.emplace(*alias, replacement);
                remove[index] = true;
                removed = true;
            }
            if (!removed)
                break;
            AliasMap active;
            std::vector<std::shared_ptr<Statement>> kept;
            kept.reserve(body.size() - replacements.size());
            for (size_t index = 0; index < body.size(); ++index) {
                if (remove[index]) {
                    const auto declaration = NodeCast<VariableDeclarationNode>(body[index]);
                    const auto *alias = declaration ? NameOf(declaration->identifier) : nullptr;
                    if (alias) {
                        const auto replacement = replacements.find(*alias);
                        if (replacement != replacements.end()) {
                            active.emplace(*alias, replacement->second);
                            continue;
                        }
                    }
                }
                if (!active.empty())
                    ReplaceInStatement(body[index], active);
                kept.push_back(std::move(body[index]));
            }
            body = std::move(kept);
        }
    }

    static void ProcessFunction(FunctionDeclarationNode &function) {
        if (!function.lpFunctionBody)
            return;
        std::unordered_set<std::string> parameters;
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                if (const auto *name = NameOf(argument->argumentName))
                    parameters.insert(*name);
        ProcessBlocks(function.lpFunctionBody->body, parameters);
        EliminateAliases(function.lpFunctionBody->body, parameters);
    }

    static void ProcessExpression(std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            ProcessFunction(*function);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            ProcessExpression(const_cast<std::shared_ptr<Expression> &>(child));
        });
    }

    static void ProcessBlocks(std::vector<std::shared_ptr<Statement>> &body, const std::unordered_set<std::string> &visible) {
        for (auto &statement : body) {
            if (!statement)
                continue;
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
                ProcessFunction(*function);
                continue;
            }
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                ProcessExpression(const_cast<std::shared_ptr<Expression> &>(expression));
            });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                auto &mutableNested = const_cast<std::vector<std::shared_ptr<Statement>> &>(nested);
                ProcessBlocks(mutableNested, visible);
                if (!NodeCast<RepeatStatementNode>(statement))
                    EliminateAliases(mutableNested, visible);
            });
        }
    }
};
