// Fuses a single-use generated temporary into the adjacent statement that reads it.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

class LocalFusion : public ASTRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // A repeat body shares its scope with the `until` condition; the condition is not part of
        // this statement list, so a body-list usage count can miss reads from it.
        if (m_tailScopeExpr)
            return;
        bool changed = true;
        while (changed) {
            changed = false;
            for (size_t i = 0; i + 1 < stmts.size(); ++i) {
                if (TryFuseAt(stmts, i)) {
                    changed = true;
                    break;
                }
            }
        }
    }

  private:
    struct Usage {
        size_t reads = 0;
        size_t writes = 0;
        bool captured = false;
    };

    static bool IsGeneratedTemp(std::string_view name) {
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        for (const char character : name)
            if (!std::isalnum(static_cast<unsigned char>(character)) && character != '_')
                return false;
        return true;
    }

    static std::string IdentifierName(const std::shared_ptr<Expression> &expression) {
        const auto identifier = std::dynamic_pointer_cast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier)
            return {};
        return identifier->identifier->name;
    }

    // Only effect-free values: moving one one statement later cannot reorder a call, allocation or error.
    static bool IsMovableValue(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            return true;
        case ASTNodeKind::LiteralValue:
            return !AsLiteral<TableLiteralNode>(expression);
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expression);
            return IsMovableValue(member->table) && IsMovableValue(member->key);
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(expression);
            return IsMovableValue(index->left) && IsMovableValue(index->right);
        }
        case ASTNodeKind::UnaryExpression:
            return IsMovableValue(std::static_pointer_cast<UnaryExpressionNode>(expression)->operand);
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
            return binary->op != "and" && binary->op != "or" && IsMovableValue(binary->left) && IsMovableValue(binary->right);
        }
        default:
            return false;
        }
    }

    static void CountExpression(const std::shared_ptr<Expression> &expression, const std::string &name, Usage &usage, bool read) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (IdentifierName(expression) == name) {
                if (read)
                    ++usage.reads;
                else
                    ++usage.writes;
            }
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            if (function->capturedNames.contains(name)) {
                ++usage.reads;
                usage.captured = true;
            }
            return;
        }
        if (expression->nodeKind == ASTNodeKind::CallExpression) {
            const auto call = std::static_pointer_cast<CallExpressionNode>(expression);
            CountExpression(call->callee, name, usage, true);
            for (const auto &argument : call->arguments)
                CountExpression(argument, name, usage, true);
            for (const auto &result : call->rets)
                CountExpression(result, name, usage, false);
            return;
        }
        if (expression->nodeKind == ASTNodeKind::MethodCallExpression) {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(expression);
            CountExpression(call->calledOn, name, usage, true);
            for (const auto &argument : call->arguments)
                CountExpression(argument, name, usage, true);
            for (const auto &result : call->rets)
                CountExpression(result, name, usage, false);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CountExpression(child, name, usage, read); });
    }

    static void CountStatement(const std::shared_ptr<Statement> &statement, const std::string &name, Usage &usage) {
        if (!statement)
            return;
        if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->capturedNames.contains(name)) {
                ++usage.reads;
                usage.captured = true;
            }
            return;
        }
        if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            if (IdentifierName(declaration->identifier) == name)
                ++usage.writes;
            CountExpression(declaration->value, name, usage, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            if (IdentifierName(assignment->left) == name)
                ++usage.writes;
            else
                CountExpression(assignment->left, name, usage, true);
            CountExpression(assignment->right, name, usage, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::CompoundAssignment) {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            if (IdentifierName(compound->left) == name) {
                ++usage.reads;
                ++usage.writes;
            }
            CountExpression(compound->right, name, usage, true);
            return;
        }
        if (statement->nodeKind == ASTNodeKind::ForNumeric) {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            if (IdentifierName(loop->loopVariable) == name)
                ++usage.writes;
            CountExpression(loop->startVariable, name, usage, true);
            CountExpression(loop->increaseBy, name, usage, true);
            CountExpression(loop->maxIncreased, name, usage, true);
        } else if (statement->nodeKind == ASTNodeKind::ForGeneral) {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            for (const auto &binding : loop->loopVariables)
                if (IdentifierName(binding) == name)
                    ++usage.writes;
            CountExpression(loop->generator, name, usage, true);
            CountExpression(loop->state, name, usage, true);
            CountExpression(loop->index, name, usage, true);
        }
        // the loop header expressions were counted above; counting them again would hide single-use reads
        if (statement->nodeKind != ASTNodeKind::ForNumeric && statement->nodeKind != ASTNodeKind::ForGeneral)
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CountExpression(expression, name, usage, true); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                CountStatement(child, name, usage);
        });
    }

    static bool ReplaceReadInExpression(std::shared_ptr<Expression> &slot, const std::string &name, const std::shared_ptr<Expression> &value) {
        if (!slot)
            return false;
        if (slot->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (IdentifierName(slot) != name)
                return false;
            slot = value;
            return true;
        }
        switch (slot->nodeKind) {
        case ASTNodeKind::BinaryExpression:
        case ASTNodeKind::TableBinaryExpression: {
            auto binary = std::static_pointer_cast<BinaryExpressionNode>(slot);
            if (ReplaceReadInExpression(binary->left, name, value))
                return true;
            return ReplaceReadInExpression(binary->right, name, value);
        }
        case ASTNodeKind::UnaryExpression:
            return ReplaceReadInExpression(std::static_pointer_cast<UnaryExpressionNode>(slot)->operand, name, value);
        case ASTNodeKind::IndexExpression: {
            auto index = std::static_pointer_cast<IndexExpressionNode>(slot);
            if (ReplaceReadInExpression(index->left, name, value))
                return true;
            return ReplaceReadInExpression(index->right, name, value);
        }
        case ASTNodeKind::MemberExpression: {
            auto member = std::static_pointer_cast<MemberExpressionNode>(slot);
            if (ReplaceReadInExpression(member->table, name, value))
                return true;
            return ReplaceReadInExpression(member->key, name, value);
        }
        case ASTNodeKind::IfExpression: {
            auto conditional = std::static_pointer_cast<IfExpressionNode>(slot);
            if (ReplaceReadInExpression(conditional->condition, name, value))
                return true;
            if (ReplaceReadInExpression(conditional->thenExpr, name, value))
                return true;
            return ReplaceReadInExpression(conditional->elseExpr, name, value);
        }
        case ASTNodeKind::CallExpression: {
            auto call = std::static_pointer_cast<CallExpressionNode>(slot);
            if (ReplaceReadInExpression(call->callee, name, value))
                return true;
            for (auto &argument : call->arguments)
                if (ReplaceReadInExpression(argument, name, value))
                    return true;
            return false;
        }
        case ASTNodeKind::MethodCallExpression: {
            auto call = std::static_pointer_cast<NameCallExpressionNode>(slot);
            if (ReplaceReadInExpression(call->calledOn, name, value))
                return true;
            for (auto &argument : call->arguments)
                if (ReplaceReadInExpression(argument, name, value))
                    return true;
            return false;
        }
        case ASTNodeKind::LiteralValue: {
            if (auto table = AsLiteral<TableLiteralNode>(slot))
                for (auto &entry : table->expressions)
                    if (ReplaceReadInExpression(entry, name, value))
                        return true;
            return false;
        }
        default:
            return false;
        }
    }

    static bool ReplaceReadInStatement(const std::shared_ptr<Statement> &statement, const std::string &name, const std::shared_ptr<Expression> &value) {
        if (!statement)
            return false;
        if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            return ReplaceReadInExpression(declaration->value, name, value);
        }
        if (statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            return ReplaceReadInExpression(assignment->right, name, value);
        }
        if (statement->nodeKind == ASTNodeKind::ReturnExpression) {
            auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            for (auto &expression : ret->returnValues)
                if (ReplaceReadInExpression(expression, name, value))
                    return true;
            return false;
        }
        if (statement->nodeKind == ASTNodeKind::ExpressionStatement) {
            auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
            return ReplaceReadInExpression(expression->expression, name, value);
        }
        bool found = false;
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
            found = found || ReplaceReadInExpression(const_cast<std::shared_ptr<Expression> &>(expression), name, value);
        });
        return found;
    }

    static bool TryFuseAt(std::vector<std::shared_ptr<Statement>> &stmts, size_t index) {
        const auto declaration = std::dynamic_pointer_cast<VariableDeclarationNode>(stmts[index]);
        if (!declaration || !declaration->value || declaration->type.has_value() || declaration->bExported)
            return false;
        const std::string name = IdentifierName(declaration->identifier);
        if (!IsGeneratedTemp(name) || !IsMovableValue(declaration->value))
            return false;
        if (stmts[index + 1]->nodeKind == ASTNodeKind::CompoundAssignment || stmts[index + 1]->nodeKind == ASTNodeKind::FunctionDeclarationNode ||
            stmts[index + 1]->nodeKind == ASTNodeKind::WhileStatement || stmts[index + 1]->nodeKind == ASTNodeKind::RepeatStatement ||
            stmts[index + 1]->nodeKind == ASTNodeKind::ForNumeric)
            return false;

        Usage nextUsage;
        CountStatement(stmts[index + 1], name, nextUsage);
        if (nextUsage.reads != 1 || nextUsage.writes != 0 || nextUsage.captured)
            return false;

        for (size_t other = 0; other < stmts.size(); ++other) {
            if (other == index || other == index + 1)
                continue;
            Usage usage;
            CountStatement(stmts[other], name, usage);
            if (usage.reads != 0 || usage.writes != 0 || usage.captured)
                return false;
        }

        auto value = declaration->value;
        if (!ReplaceReadInStatement(stmts[index + 1], name, value))
            return false;
        stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index));
        return true;
    }
};
