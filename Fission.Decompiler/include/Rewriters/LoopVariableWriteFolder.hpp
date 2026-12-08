// Folds `for i = a, b do local x = i; x = ... end` into a write to the loop variable; only that form stops O2 unrolling.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <memory>
#include <string>
#include <vector>

class LoopVariableWriteFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { WalkBlock(statements); }

  private:
    struct Scan {
        const std::string &name;
        size_t mentions = 0;
        bool written = false;
    };

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        if (!expression || expression->nodeKind != ASTNodeKind::IdentifierExpression)
            return nullptr;
        const auto &identifier = std::static_pointer_cast<IdentifierExpressionNode>(expression)->identifier;
        return identifier ? &identifier->name : nullptr;
    }

    static void ScanExpression(const std::shared_ptr<Expression> &expression, Scan &scan) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression); name && *name == scan.name)
            ++scan.mentions;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            if (const auto &body = std::static_pointer_cast<FunctionDeclarationNode>(expression)->lpFunctionBody)
                ScanBlock(body->body, scan);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { ScanExpression(child, scan); });
    }

    static void ScanBlock(const std::vector<std::shared_ptr<Statement>> &body, Scan &scan) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::AssignmentStatement || statement->nodeKind == ASTNodeKind::CompoundAssignment) {
                const auto &left = statement->nodeKind == ASTNodeKind::AssignmentStatement
                                       ? std::static_pointer_cast<AssignmentStatementNode>(statement)->left
                                       : std::static_pointer_cast<CompoundBinaryExpressionNode>(statement)->left;
                if (const auto *name = NameOf(left); name && *name == scan.name)
                    scan.written = true;
            }
            if (statement->nodeKind == ASTNodeKind::ForNumeric)
                ScanExpression(std::static_pointer_cast<ForNumericNode>(statement)->loopVariable, scan);
            if (statement->nodeKind == ASTNodeKind::ForGeneral)
                for (const auto &variable : std::static_pointer_cast<ForGeneralNode>(statement)->loopVariables)
                    ScanExpression(variable, scan);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { ScanExpression(expression, scan); });
            if (const auto expression = AsExpression(statement))
                ScanExpression(expression, scan);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { ScanBlock(nested, scan); });
        }
    }

    static void Fold(ForNumericNode &loop) {
        auto &body = loop.lpLoopBody->body;
        if (body.empty() || !body.front() || body.front()->nodeKind != ASTNodeKind::VariableDeclaration)
            return;
        const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(body.front());
        const auto *loopName = NameOf(loop.loopVariable);
        const auto *copyName = NameOf(declaration->identifier);
        const auto *sourceName = NameOf(declaration->value);
        if (!loopName || !copyName || !sourceName || *sourceName != *loopName || *copyName == *loopName || declaration->bConst || declaration->type)
            return;
        Scan loopUses{*loopName};
        ScanBlock(body, loopUses);
        Scan copyUses{*copyName};
        ScanBlock(body, copyUses);
        // the copy's own value is the loop variable's only mention, and the copy is written: the compiler made this copy
        if (loopUses.mentions != 1 || loopUses.written || !copyUses.written)
            return;
        loop.loopVariable = declaration->identifier;
        body.erase(body.begin());
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &statement : body) {
            Fission::CheckDecompileDeadline();
            if (statement && statement->nodeKind == ASTNodeKind::ForNumeric)
                if (const auto loop = std::static_pointer_cast<ForNumericNode>(statement); loop->lpLoopBody)
                    Fold(*loop);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkExpression(expression); });
            if (const auto expression = AsExpression(statement))
                WalkExpression(expression);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { WalkBlock(nested); });
        }
    }

    void WalkExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            if (const auto &body = std::static_pointer_cast<FunctionDeclarationNode>(expression)->lpFunctionBody)
                WalkBlock(body->body);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }
};
