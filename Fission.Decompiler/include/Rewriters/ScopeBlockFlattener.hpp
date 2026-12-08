// Removes `do ... end` lifetime blocks whose declared names stay confined to the block.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <algorithm>
#include <functional>
#include <optional>
#include <unordered_set>
#include <memory>
#include <string>
#include <vector>

class ScopeBlockFlattener {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements, bool preserveInlinedRegions = true) {
        m_preserveInlinedRegions = preserveInlinedRegions;
        Process(statements, nullptr);
    }

  private:
    bool m_preserveInlinedRegions = true;
    // per statement of the list being flattened: the names it mentions (inner nullopt: any name)
    std::vector<std::optional<std::optional<std::unordered_set<std::string>>>> m_mentioned;
    static std::string DeclaredName(const std::shared_ptr<Statement> &statement) {
        if (const auto declaration = std::dynamic_pointer_cast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(declaration->identifier); identifier && identifier->identifier)
                return identifier->identifier->name;
        }
        return {};
    }

    static void CollectCallDeclarations(const std::shared_ptr<Statement> &statement, std::vector<std::string> &names) {
        const auto expression = std::dynamic_pointer_cast<ExpressionStatementNode>(statement);
        if (!expression)
            return;
        const auto collect = [&](const std::vector<std::shared_ptr<Expression>> &rets) {
            for (const auto &ret : rets)
                if (const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(ret); identifier && identifier->identifier)
                    names.push_back(identifier->identifier->name);
        };
        if (const auto call = std::dynamic_pointer_cast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
            collect(call->rets);
        else if (const auto call = std::dynamic_pointer_cast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
            collect(call->rets);
    }

    static bool OpensSingleLocal(const std::shared_ptr<Statement> &statement) {
        if (std::dynamic_pointer_cast<VariableDeclarationNode>(statement))
            return true;
        const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(statement);
        return function && function->bIsLocalDeclaration;
    }

    static bool OpensNoLocal(const std::shared_ptr<Statement> &statement) {
        if (!statement || OpensSingleLocal(statement) || std::dynamic_pointer_cast<BlockStatementNode>(statement) ||
            std::dynamic_pointer_cast<ForNumericNode>(statement) || std::dynamic_pointer_cast<ForGeneralNode>(statement) ||
            std::dynamic_pointer_cast<WhileStatementNode>(statement) || std::dynamic_pointer_cast<RepeatStatementNode>(statement))
            return false;
        std::vector<std::string> calls;
        CollectCallDeclarations(statement, calls);
        bool none = calls.empty();
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) {
            none = none && std::ranges::all_of(body, [](const std::shared_ptr<Statement> &inner) { return OpensNoLocal(inner) || std::dynamic_pointer_cast<ReturnStatementNode>(inner); });
        });
        return none;
    }

    // `local name = value` whose value does not read the old binding
    static bool Redeclares(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (const auto function = std::dynamic_pointer_cast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration && function->functionName == name;
        const auto declaration = std::dynamic_pointer_cast<VariableDeclarationNode>(statement);
        return declaration && DeclaredName(statement) == name && !(declaration->value && DeclarationHoister::ExpressionMentions(declaration->value, name));
    }

    bool CanFlatten(
        const std::shared_ptr<BlockStatementNode> &block, const std::vector<std::shared_ptr<Statement>> &parent, size_t index,
        const std::shared_ptr<Expression> &tailExpr
    ) {
        if (!block || !block->bEmitAsDoBlock)
            return false;
        for (const auto &statement : block->body) {
            const auto comment = std::dynamic_pointer_cast<CommentNode>(statement);
            if (m_preserveInlinedRegions && comment && comment->comment.find("inlined call") != std::string::npos)
                return false;
        }
        std::vector<std::string> declared;
        for (const auto &statement : block->body) {
            if (statement && statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->bIsLocalDeclaration && !function->functionName.empty())
                    declared.push_back(function->functionName);
                continue;
            }
            const std::string name = DeclaredName(statement);
            if (!name.empty())
                declared.push_back(name);
            CollectCallDeclarations(statement, declared);
        }
        if (declared.empty())
            return true;
        // O1+ hands a dead local's register to the next single `local`, which the block would push a register up; flattened,
        // the block's names only need to stay unread until a redeclaration rebinds them. Several dead locals hand theirs out
        // highest first, so only a lone one keeps its order.
        // statements that open no local of their own leave the freed register for the next one
        size_t next = index + 1;
        while (next < parent.size() && OpensNoLocal(parent[next]))
            ++next;
        const bool reusedNext = declared.size() == 1 && next < parent.size() && OpensSingleLocal(parent[next]);
        std::vector<size_t> rebound(declared.size(), parent.size());
        if (reusedNext)
            for (size_t k = 0; k < declared.size(); ++k)
                for (size_t other = index + 1; other < parent.size(); ++other)
                    if (Redeclares(parent[other], declared[k])) {
                        rebound[k] = other;
                        break;
                    }
        for (size_t other = reusedNext ? index + 1 : 0; other < parent.size(); ++other) {
            if (other == index || !parent[other])
                continue;
            auto &mentioned = m_mentioned[other];
            if (!mentioned)
                mentioned = DeclarationHoister::MentionedNames(parent[other]);
            for (size_t k = 0; k < declared.size(); ++k)
                if (other < rebound[k] && (!*mentioned || (*mentioned)->contains(declared[k])))
                    return false;
        }
        if (tailExpr)
            for (const std::string &name : declared)
                if (DeclarationHoister::ExpressionMentions(tailExpr, name))
                    return false;
        return true;
    }

    void Process(std::vector<std::shared_ptr<Statement>> &statements, const std::shared_ptr<Expression> &tailExpr) {
        std::function<void(const std::shared_ptr<Expression> &)> processExpression;
        processExpression = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression)
                return;
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
                if (function->lpFunctionBody)
                    Process(function->lpFunctionBody->body, nullptr);
                return;
            }
            ForEachSubExpression(expression, processExpression);
        };

        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->lpFunctionBody)
                    Process(function->lpFunctionBody->body, nullptr);
                continue;
            }
            if (statement->nodeKind == ASTNodeKind::RepeatStatement) {
                // The until condition shares the body scope and is not part of this list.
                if (const auto repeat = std::static_pointer_cast<RepeatStatementNode>(statement); repeat->body)
                    Process(repeat->body->body, repeat->condition);
                continue;
            }
            ForEachStatementExpression(statement, processExpression);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { Process(body, nullptr); });
        }

        // flattening a block can expose the `local` that lets the block before it flatten
        // ponytail: bounded passes, a reverse in-place splice if long block chains ever matter
        bool changed = true;
        for (int pass = 0; changed && pass < 8; ++pass) {
            changed = false;
            std::vector<std::shared_ptr<Statement>> flattened;
            flattened.reserve(statements.size());
            m_mentioned.assign(statements.size(), std::nullopt);
            for (size_t index = 0; index < statements.size(); ++index) {
                const auto block = std::dynamic_pointer_cast<BlockStatementNode>(statements[index]);
                if (block && CanFlatten(block, statements, index, tailExpr)) {
                    for (auto &child : block->body)
                        flattened.push_back(std::move(child));
                    changed = true;
                    continue;
                }
                flattened.push_back(std::move(statements[index]));
            }
            statements = std::move(flattened);
        }
    }
};
