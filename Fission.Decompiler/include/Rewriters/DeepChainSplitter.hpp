// Splits an expression whose evaluation-first spine is deeper than the Luau compiler's recursion limit
// into a local updated chunk by chunk; the spine runs bottom-up, so evaluation order is unchanged.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

class DeepChainSplitter : public ASTRewriter {
  public:
    static constexpr size_t kChunk = 100;

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        for (size_t i = 0; i < stmts.size(); ++i) {
            std::shared_ptr<Expression> *slot = FirstEvaluated(stmts[i]);
            if (!slot || !*slot)
                continue;
            std::vector<std::shared_ptr<Expression> *> spine{slot};
            while (auto *child = SpineChild(*spine.back()))
                spine.push_back(child);
            if (spine.size() <= kChunk * 2)
                continue;

            std::unordered_set<std::string> names;
            CollectNames(*slot, names);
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
            i += prefix.size();
        }
    }

  private:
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

    static void CollectNames(const std::shared_ptr<Expression> &root, std::unordered_set<std::string> &names) {
        std::vector<std::shared_ptr<Expression>> pending{root};
        while (!pending.empty()) {
            const auto expression = std::move(pending.back());
            pending.pop_back();
            if (!expression)
                continue;
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier)
                names.insert(identifier->identifier->name);
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { pending.push_back(child); });
        }
    }
};
