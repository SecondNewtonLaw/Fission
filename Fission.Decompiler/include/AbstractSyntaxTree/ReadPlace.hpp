//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"

#include <algorithm>
#include <memory>
#include <vector>

namespace Fission {

// Where an expression reads a value, and what the way there says about writing the value in its place.
struct ReadPlace {
    std::shared_ptr<Expression> *slot = nullptr;
    // the call it is an argument of
    const CallExpressionNode *argumentOf = nullptr;
    // the last of a list, which takes every value a call gives
    bool last = false;
    // nothing but operators, plain calls, the test of a choice and the left of an index is around it
    bool plain = true;
};

// False, with `place` as it was, when `expression` does not hold `read` outside a closure.
inline bool FindRead(std::shared_ptr<Expression> &expression, const ASTNode *read, ReadPlace &place) {
    if (!expression)
        return false;
    if (expression.get() == read) {
        place.slot = &expression;
        return true;
    }
    const auto in = [&](std::shared_ptr<Expression> &child, bool plain) {
        if (!FindRead(child, read, place))
            return false;
        place.plain = place.plain && plain;
        return true;
    };
    const auto inList = [&](std::vector<std::shared_ptr<Expression>> &list, bool plain) {
        for (auto &item : list)
            if (in(item, plain)) {
                place.last = place.last || place.slot == &list.back();
                return true;
            }
        return false;
    };
    switch (expression->nodeKind) {
    case ASTNodeKind::CallExpression: {
        auto *call = static_cast<CallExpressionNode *>(expression.get());
        if (in(call->callee, true))
            return true;
        if (!inList(call->arguments, true))
            return false;
        if (std::ranges::any_of(call->arguments, [&](const std::shared_ptr<Expression> &argument) { return &argument == place.slot; }))
            place.argumentOf = call;
        return true;
    }
    case ASTNodeKind::MethodCallExpression: {
        auto *call = static_cast<NameCallExpressionNode *>(expression.get());
        return in(call->calledOn, true) || inList(call->arguments, false);
    }
    case ASTNodeKind::BinaryExpression: {
        auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
        return in(binary->left, true) || in(binary->right, binary->op != "and" && binary->op != "or");
    }
    case ASTNodeKind::TableBinaryExpression: {
        auto *entry = static_cast<TableBinaryExpressionNode *>(expression.get());
        return in(entry->left, false) || in(entry->right, false);
    }
    case ASTNodeKind::UnaryExpression:
        return in(static_cast<UnaryExpressionNode *>(expression.get())->operand, true);
    case ASTNodeKind::MemberExpression: {
        auto *member = static_cast<MemberExpressionNode *>(expression.get());
        return in(member->table, true) || in(member->key, false);
    }
    case ASTNodeKind::IndexExpression: {
        auto *index = static_cast<IndexExpressionNode *>(expression.get());
        return in(index->left, true) || in(index->right, false);
    }
    case ASTNodeKind::IfExpression: {
        auto *choice = static_cast<IfExpressionNode *>(expression.get());
        return in(choice->condition, true) || in(choice->thenExpr, false) || in(choice->elseExpr, false);
    }
    case ASTNodeKind::LiteralValue: {
        const auto table = AsLiteral<TableLiteralNode>(expression);
        return table && inList(table->expressions, false);
    }
    default:
        return false;
    }
}

} // namespace Fission
