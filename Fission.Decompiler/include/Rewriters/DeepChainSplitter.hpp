// Splits an expression whose evaluation-first spine needs more registers than Luau has left below it
// into a local updated chunk by chunk; the spine runs bottom-up, so evaluation order is unchanged.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <memory>
#include <span>
#include <string>
#include <unordered_set>
#include <vector>

class DeepChainSplitter : public ASTRewriter {
  public:
    static constexpr size_t kChunk = 100;
    // Luau's kMaxRegisterCount: a chain one register per level deep plus the locals below it must fit
    static constexpr size_t kRegisters = 255;

    void Run(std::vector<std::shared_ptr<Statement>> &statements) { Walk(statements, 0); }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &) override {}

  private:
    void Walk(std::vector<std::shared_ptr<Statement>> &stmts, size_t visible, std::span<const std::shared_ptr<Expression>> tail = {}) {
        for (size_t i = 0; i < stmts.size(); ++i) {
            const size_t inserted = Split(stmts, i, visible, tail);
            visible += inserted ? 1 : 0;
            i += inserted;
            const auto statement = stmts[i];
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkClosures(expression); });
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
                Walk(function->lpFunctionBody->body, static_cast<size_t>(function->argumentCount));
            size_t loopRegisters = 0;
            if (statement && statement->nodeKind == ASTNodeKind::ForNumeric)
                loopRegisters = 3;
            else if (const auto generic = NodeCast<ForGeneralNode>(statement))
                loopRegisters = 3 + generic->loopVariables.size();
            const auto repeat = NodeCast<RepeatStatementNode>(statement);
            const std::vector<std::shared_ptr<Expression>> until = repeat ? std::vector<std::shared_ptr<Expression>>{repeat->condition} : std::vector<std::shared_ptr<Expression>>{};
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { Walk(body, visible + loopRegisters, until); });
            visible += DeclaredCount(statement);
        }
    }

    void WalkClosures(const std::shared_ptr<Expression> &expression) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                Walk(function->lpFunctionBody->body, static_cast<size_t>(function->argumentCount));
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkClosures(child); });
    }

    static size_t DeclaredCount(const std::shared_ptr<Statement> &statement) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return 1 + declaration->extraIdentifiers.size();
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration ? 1 : 0;
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                return call->rets.size();
            if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                return call->rets.size();
        }
        return 0;
    }

    // hoists the spine of statement `i` when it cannot compile in the registers left; returns the statements inserted
    static size_t Split(std::vector<std::shared_ptr<Statement>> &stmts, size_t i, size_t visible, std::span<const std::shared_ptr<Expression>> tail) {
        std::shared_ptr<Expression> *slot = FirstEvaluated(stmts[i]);
        if (!slot || !*slot)
            return 0;
        std::vector<std::shared_ptr<Expression> *> spine{slot};
        while (auto *child = SpineChild(*spine.back()))
            spine.push_back(child);
        if (spine.size() <= kChunk || spine.size() + visible <= kRegisters)
            return 0;

        // the local lives to the end of the block, so no name read from here on may be captured by it
        std::unordered_set<std::string> names;
        CollectNames(std::span(stmts).subspan(i), tail, names);
        std::string name = "chain";
        for (int suffix = 1; names.contains(name); ++suffix)
            name = "chain" + std::to_string(suffix);
        const auto identifier = Fission::MakeShared<Identifier>(name);

        std::vector<std::shared_ptr<Statement>> prefix;
        for (size_t cut = spine.size() - 1 - kChunk; cut > 0 && cut < spine.size(); cut = cut > kChunk ? cut - kChunk : 0) {
            auto &part = *spine[cut];
            if (prefix.empty())
                prefix.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<IdentifierExpressionNode>(identifier), part));
            else
                prefix.push_back(Fission::MakeShared<AssignmentStatementNode>(Fission::MakeShared<IdentifierExpressionNode>(identifier), part));
            part = Fission::MakeShared<IdentifierExpressionNode>(identifier);
        }
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i), prefix.begin(), prefix.end());
        return prefix.size();
    }

    // the slot a statement evaluates before anything else
    static std::shared_ptr<Expression> *FirstEvaluated(const std::shared_ptr<Statement> &statement) {
        if (const auto ret = NodeCast<ReturnStatementNode>(statement); ret && !ret->returnValues.empty())
            return &ret->returnValues.front();
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return &declaration->value;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement); assignment && NodeCast<IdentifierExpressionNode>(assignment->left))
            return &assignment->right;
        return nullptr;
    }

    // the operand a node evaluates first (left-associative operators, prefix operators, indexed tables)
    static std::shared_ptr<Expression> *SpineChild(std::shared_ptr<Expression> &expression) {
        if (!expression)
            return nullptr;
        if (expression->nodeKind == ASTNodeKind::BinaryExpression) {
            auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            return binary->op == ".." || binary->op == "^" ? nullptr : &binary->left;
        }
        if (expression->nodeKind == ASTNodeKind::UnaryExpression)
            return &static_cast<UnaryExpressionNode *>(expression.get())->operand;
        if (expression->nodeKind == ASTNodeKind::MemberExpression) {
            auto *member = static_cast<MemberExpressionNode *>(expression.get());
            return member->table ? &member->table : nullptr;
        }
        if (expression->nodeKind == ASTNodeKind::IndexExpression)
            return &static_cast<IndexExpressionNode *>(expression.get())->left;
        return nullptr;
    }

    // iterative: the chains this pass exists for are deeper than the native stack allows recursing
    static void CollectNames(std::span<const std::shared_ptr<Statement>> statements, std::span<const std::shared_ptr<Expression>> tail, std::unordered_set<std::string> &names) {
        std::vector<std::shared_ptr<Statement>> statementsLeft(statements.begin(), statements.end());
        std::vector<std::shared_ptr<Expression>> expressionsLeft(tail.begin(), tail.end());
        const auto pushBody = [&](const std::shared_ptr<FunctionDeclarationNode> &function) {
            if (function->lpFunctionBody)
                statementsLeft.insert(statementsLeft.end(), function->lpFunctionBody->body.begin(), function->lpFunctionBody->body.end());
            if (!function->bIsLocalDeclaration || function->functionName.find_first_of(".:") != std::string::npos)
                names.insert(function->functionName.substr(0, function->functionName.find_first_of(".:")));
        };
        while (!statementsLeft.empty() || !expressionsLeft.empty()) {
            if (!expressionsLeft.empty()) {
                const auto expression = std::move(expressionsLeft.back());
                expressionsLeft.pop_back();
                if (!expression)
                    continue;
                if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier)
                    names.insert(identifier->identifier->name);
                else if (const auto function = NodeCast<FunctionDeclarationNode>(expression))
                    pushBody(function);
                ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { expressionsLeft.push_back(child); });
                continue;
            }
            const auto statement = std::move(statementsLeft.back());
            statementsLeft.pop_back();
            if (!statement)
                continue;
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
                pushBody(function);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { expressionsLeft.push_back(expression); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { statementsLeft.insert(statementsLeft.end(), body.begin(), body.end()); });
        }
    }
};
