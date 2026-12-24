//
// Created by Dottik on 1/10/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <vector>

inline std::shared_ptr<Expression> AsExpression(const std::shared_ptr<Statement> &statement) {
    if (!statement)
        return {};
    switch (statement->nodeKind) {
    case ASTNodeKind::LiteralValue:
    case ASTNodeKind::FunctionDeclarationNode:
    case ASTNodeKind::IdentifierExpression:
    case ASTNodeKind::CallExpression:
    case ASTNodeKind::MethodCallExpression:
    case ASTNodeKind::BinaryExpression:
    case ASTNodeKind::IfExpression:
    case ASTNodeKind::UnaryExpression:
    case ASTNodeKind::MemberExpression:
    case ASTNodeKind::IndexExpression:
    case ASTNodeKind::CompoundAssignment:
    case ASTNodeKind::TableBinaryExpression:
    case ASTNodeKind::VarArgExpression:
    case ASTNodeKind::NoExpression:
    case ASTNodeKind::Comment:
        return std::static_pointer_cast<Expression>(statement);
    case ASTNodeKind::FunctionExpression:
    case ASTNodeKind::Unknown:
        return NodeCast<Expression>(statement);
    default:
        return {};
    }
}

// Calls `visit(body)` for each statement block nested directly in `statement`; function bodies are not blocks of the enclosing scope.
template <typename Visit> void ForEachChildBlock(const std::shared_ptr<Statement> &statement, Visit &&visit) {
    if (!statement)
        return;
    switch (statement->nodeKind) {
    case ASTNodeKind::IfStatement: {
        const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
        if (branch->thenBranch)
            visit(branch->thenBranch->body);
        if (branch->elseBranch)
            visit(branch->elseBranch->body);
        break;
    }
    case ASTNodeKind::WhileStatement: {
        const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
        if (loop->body)
            visit(loop->body->body);
        break;
    }
    case ASTNodeKind::RepeatStatement: {
        const auto repeat = std::static_pointer_cast<RepeatStatementNode>(statement);
        if (repeat->body)
            visit(repeat->body->body);
        break;
    }
    case ASTNodeKind::ForNumeric: {
        const auto numeric = std::static_pointer_cast<ForNumericNode>(statement);
        if (numeric->lpLoopBody)
            visit(numeric->lpLoopBody->body);
        break;
    }
    case ASTNodeKind::ForGeneral: {
        const auto generic = std::static_pointer_cast<ForGeneralNode>(statement);
        if (generic->body)
            visit(generic->body->body);
        break;
    }
    case ASTNodeKind::BlockStatement:
        visit(std::static_pointer_cast<BlockStatementNode>(statement)->body);
        break;
    default:
        break;
    }
}

// Calls `visit(expression)` for each non-empty expression slot `statement` owns, nested blocks excluded; a repeat's condition comes last.
template <typename Visit> void ForEachStatementExpression(const std::shared_ptr<Statement> &statement, Visit &&visitSlot) {
    if (!statement)
        return;
    const auto visit = [&](auto &expression) {
        if (expression)
            visitSlot(expression);
    };
    switch (statement->nodeKind) {
    case ASTNodeKind::VariableDeclaration: {
        auto *const declaration = static_cast<VariableDeclarationNode *>(statement.get());
        visit(declaration->identifier);
        for (const auto &identifier : declaration->extraIdentifiers)
            visit(identifier);
        visit(declaration->value);
        for (const auto &value : declaration->extraValues)
            visit(value);
        break;
    }
    case ASTNodeKind::AssignmentStatement: {
        auto *const assignment = static_cast<AssignmentStatementNode *>(statement.get());
        visit(assignment->left);
        for (const auto &target : assignment->extraLeft)
            visit(target);
        visit(assignment->right);
        for (const auto &value : assignment->extraRight)
            visit(value);
        break;
    }
    case ASTNodeKind::CompoundAssignment: {
        auto *const compound = static_cast<CompoundBinaryExpressionNode *>(statement.get());
        visit(compound->left);
        visit(compound->right);
        break;
    }
    case ASTNodeKind::ExpressionStatement:
        visit(static_cast<ExpressionStatementNode *>(statement.get())->expression);
        break;
    case ASTNodeKind::ReturnExpression: {
        auto *const ret = static_cast<ReturnStatementNode *>(statement.get());
        for (auto &value : ret->returnValues)
            visit(value);
        break;
    }
    case ASTNodeKind::IfStatement:
        visit(static_cast<IfStatementNode *>(statement.get())->condition);
        break;
    case ASTNodeKind::WhileStatement:
        visit(static_cast<WhileStatementNode *>(statement.get())->condition);
        break;
    case ASTNodeKind::RepeatStatement:
        visit(static_cast<RepeatStatementNode *>(statement.get())->condition);
        break;
    case ASTNodeKind::ForNumeric: {
        auto *const numeric = static_cast<ForNumericNode *>(statement.get());
        visit(numeric->startVariable);
        visit(numeric->maxIncreased);
        visit(numeric->increaseBy);
        break;
    }
    case ASTNodeKind::ForGeneral: {
        auto *const generic = static_cast<ForGeneralNode *>(statement.get());
        visit(generic->generator);
        visit(generic->state);
        visit(generic->index);
        break;
    }
    case ASTNodeKind::ClassDeclaration: {
        auto *const declaration = static_cast<ClassDeclarationNode *>(statement.get());
        visit(declaration->superclass);
        for (auto &method : declaration->methods) {
            std::shared_ptr<Expression> slot = method;
            visit(slot);
            if (auto replaced = NodeCast<FunctionDeclarationNode>(slot))
                method = std::move(replaced);
        }
        break;
    }
    default:
        break;
    }
}

template <typename Call, typename Visit> void ForEachCallArgumentAndResult(Call &call, Visit &visit) {
    for (auto &argument : call.arguments)
        visit(argument);
    for (auto &ret : call.rets)
        visit(ret);
}

template <typename Visit> void VisitExpressionPair(std::shared_ptr<Expression> &left, std::shared_ptr<Expression> &right, Visit &visit) {
    visit(left);
    visit(right);
}

// Calls `visit(child)` for each operand of `expression`; a closure's body is statements and a method's name is not an operand.
template <typename Visit> void ForEachSubExpression(const std::shared_ptr<Expression> &expression, Visit &&visit) {
    if (!expression)
        return;
    switch (expression->nodeKind) {
    case ASTNodeKind::CallExpression: {
        auto *const call = static_cast<CallExpressionNode *>(expression.get());
        visit(call->callee);
        ForEachCallArgumentAndResult(*call, visit);
        break;
    }
    case ASTNodeKind::MethodCallExpression: {
        auto *const nameCall = static_cast<NameCallExpressionNode *>(expression.get());
        visit(nameCall->calledOn);
        ForEachCallArgumentAndResult(*nameCall, visit);
        break;
    }
    case ASTNodeKind::BinaryExpression:
    case ASTNodeKind::TableBinaryExpression: {
        auto *const binary = static_cast<BinaryExpressionNode *>(expression.get());
        VisitExpressionPair(binary->left, binary->right, visit);
        break;
    }
    case ASTNodeKind::CompoundAssignment: {
        auto *const compound = static_cast<CompoundBinaryExpressionNode *>(expression.get());
        VisitExpressionPair(compound->left, compound->right, visit);
        break;
    }
    case ASTNodeKind::IndexExpression: {
        auto *const index = static_cast<IndexExpressionNode *>(expression.get());
        VisitExpressionPair(index->left, index->right, visit);
        break;
    }
    case ASTNodeKind::MemberExpression: {
        auto *const member = static_cast<MemberExpressionNode *>(expression.get());
        VisitExpressionPair(member->table, member->key, visit);
        break;
    }
    case ASTNodeKind::UnaryExpression:
        visit(static_cast<UnaryExpressionNode *>(expression.get())->operand);
        break;
    case ASTNodeKind::LiteralValue:
        if (static_cast<LiteralNode *>(expression.get())->bIsTableLiteral) {
            auto *const table = static_cast<TableLiteralNode *>(expression.get());
            for (auto &element : table->expressions)
                visit(element);
        }
        break;
    case ASTNodeKind::IfExpression: {
        auto *const conditional = static_cast<IfExpressionNode *>(expression.get());
        visit(conditional->condition);
        visit(conditional->thenExpr);
        visit(conditional->elseExpr);
        break;
    }
    default:
        break;
    }
}

namespace Fission {

    // whether an entry of a table constructor names its key
    inline bool IsKeyedEntry(const std::shared_ptr<Expression> &entry) {
        const auto *field = NodeAs<BinaryExpressionNode>(entry);
        return field && field->op == "=";
    }

    // the string a constructor's entry is stored under, if it is one
    inline std::optional<std::string> FieldName(const std::shared_ptr<Expression> &entry) {
        if (!IsKeyedEntry(entry))
            return std::nullopt;
        const auto &key = static_cast<BinaryExpressionNode *>(entry.get())->left;
        if (const auto text = AsLiteral<StringLiteralNode>(key))
            return text->value;
        const auto *name = entry->nodeKind == ASTNodeKind::BinaryExpression ? NodeAs<IdentifierExpressionNode>(key) : nullptr;
        return name && name->identifier ? std::optional{name->identifier->name} : std::nullopt;
    }

} // namespace Fission

// `made` in the place of `from`: made of the same instructions, on the same line
template <typename Node> std::shared_ptr<Node> StandingFor(const std::shared_ptr<Statement> &from, std::shared_ptr<Node> made) {
    made->originPc = from->originPc;
    made->sourceLine = from->sourceLine;
    made->inlineSource = from->inlineSource;
    return made;
}

inline bool IsLoopStatement(const Statement *statement) {
    return statement && (statement->nodeKind == ASTNodeKind::WhileStatement || statement->nodeKind == ASTNodeKind::RepeatStatement ||
                         statement->nodeKind == ASTNodeKind::ForNumeric || statement->nodeKind == ASTNodeKind::ForGeneral);
}
inline bool IsLoopStatement(const std::shared_ptr<Statement> &statement) { return IsLoopStatement(statement.get()); }

// how many lines after the last code of `body` only close blocks in it; -1 when unknown
inline int32_t ClosingLines(const std::vector<std::shared_ptr<Statement>> &body) {
    if (body.empty())
        return -1;
    const auto &last = body.back();
    const auto within = [](const std::shared_ptr<BlockStatementNode> &block) {
        const int32_t lines = block ? ClosingLines(block->body) : -1;
        return lines < 0 ? -1 : lines + 1;
    };
    switch (last->nodeKind) {
    case ASTNodeKind::IfStatement: {
        const auto *branch = static_cast<const IfStatementNode *>(last.get());
        return within(branch->elseBranch && !branch->elseBranch->body.empty() ? branch->elseBranch : branch->thenBranch);
    }
    case ASTNodeKind::WhileStatement:
        return within(static_cast<const WhileStatementNode *>(last.get())->body);
    case ASTNodeKind::ForNumeric:
        return within(static_cast<const ForNumericNode *>(last.get())->lpLoopBody);
    case ASTNodeKind::ForGeneral:
        return within(static_cast<const ForGeneralNode *>(last.get())->body);
    case ASTNodeKind::FunctionDeclarationNode:
        return -1;
    case ASTNodeKind::ReturnExpression: {
        const auto &values = static_cast<const ReturnStatementNode *>(last.get())->returnValues;
        return std::ranges::any_of(
                   values, [](const auto &value) { return AsLiteral<TableLiteralNode>(value) || value->nodeKind == ASTNodeKind::FunctionExpression; }
               )
                   ? -1
                   : 0;
    }
    default:
        return 0;
    }
}

// lines from the last line of `arm`, the ends of its own blocks counted in, to the code behind it; -1 when unknown
inline int32_t LinesBehindArm(const BlockStatementNode &arm) {
    const int32_t closing = arm.linesBehind < 0 ? -1 : ClosingLines(arm.body);
    return closing < 0 ? -1 : arm.linesBehind - closing;
}
