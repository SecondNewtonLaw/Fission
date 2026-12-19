// Splits very long `and`/`or` conditions into flat short-circuit guards so emitted source stays within the Luau parser's
// recursion limit without changing evaluation order.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <memory>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

class LongConditionSplitter : public ASTRewriter {
  public:
    static constexpr size_t kMaxTerms = 200;

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_root = &statements;
        ASTRewriter::Run(statements);
        m_root = nullptr;
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &statements) override {
        for (size_t index = 0; index < statements.size(); ++index) {
            const auto branch = NodeCast<IfStatementNode>(statements[index]);
            if (!branch || !branch->condition)
                continue;
            std::vector<std::shared_ptr<Expression>> terms;
            if (!CollectLongTerms(branch->condition, terms))
                continue;

            if (!m_namesCollected && m_root) {
                CollectNames(*m_root);
                m_namesCollected = true;
            }
            const std::string name = NextName();
            const auto identifier = [&] { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)); };
            const bool isAnd = NodeCast<BinaryExpressionNode>(branch->condition)->op == "and";

            std::vector<std::shared_ptr<Statement>> replacement;
            replacement.reserve(terms.size() + 1);
            replacement.push_back(Fission::MakeShared<VariableDeclarationNode>(identifier(), terms.front()));
            for (size_t term = 1; term < terms.size(); ++term) {
                auto guard = Fission::MakeShared<IfStatementNode>();
                if (isAnd)
                    guard->condition = identifier();
                else
                    guard->condition = Fission::MakeShared<UnaryExpressionNode>("not ", identifier());
                guard->thenBranch = Fission::MakeShared<BlockStatementNode>();
                guard->thenBranch->body.push_back(Fission::MakeShared<AssignmentStatementNode>(identifier(), terms[term]));
                replacement.push_back(std::move(guard));
            }
            branch->condition = identifier();
            replacement.push_back(branch);

            const size_t inserted = replacement.size() - 1;
            statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(index));
            statements.insert(statements.begin() + static_cast<std::ptrdiff_t>(index), replacement.begin(), replacement.end());
            index += inserted;
        }
    }

  private:
    bool CollectLongTerms(const std::shared_ptr<Expression> &condition, std::vector<std::shared_ptr<Expression>> &terms) const {
        const auto root = NodeCast<BinaryExpressionNode>(condition);
        if (!root || (root->op != "and" && root->op != "or"))
            return false;
        const std::string op = root->op;
        std::vector<std::shared_ptr<Expression>> pending{condition};
        while (!pending.empty()) {
            auto expression = std::move(pending.back());
            pending.pop_back();
            if (!expression)
                continue;
            if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->op == op) {
                if (binary->right)
                    pending.push_back(binary->right);
                if (binary->left)
                    pending.push_back(binary->left);
                continue;
            }
            terms.push_back(std::move(expression));
        }
        return terms.size() > kMaxTerms;
    }

    std::string NextName() {
        if (m_names.insert("__fission_cond").second)
            return "__fission_cond";
        for (int suffix = 2;; ++suffix) {
            std::string candidate = "__fission_cond_" + std::to_string(suffix);
            if (m_names.insert(candidate).second)
                return candidate;
        }
    }

    void CollectNames(const std::vector<std::shared_ptr<Statement>> &root) {
        std::vector<std::shared_ptr<Statement>> statements(root.begin(), root.end());
        std::vector<std::shared_ptr<Expression>> expressions;
        const auto addStatements = [&](const std::vector<std::shared_ptr<Statement>> &body) {
            statements.insert(statements.end(), body.begin(), body.end());
        };
        const auto addExpression = [&](const std::shared_ptr<Expression> &expression) {
            if (expression)
                expressions.push_back(expression);
        };
        while (!statements.empty() || !expressions.empty()) {
            if (!expressions.empty()) {
                auto expression = std::move(expressions.back());
                expressions.pop_back();
                if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier)
                    m_names.insert(identifier->identifier->name);
                else if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
                    if (!function->bIsLocalDeclaration && !function->functionName.empty())
                        m_names.insert(function->functionName.substr(0, function->functionName.find_first_of(".:")));
                    for (const auto &[_, argument] : function->argumentsNames)
                        if (argument)
                            if (const auto name = NodeCast<IdentifierExpressionNode>(argument->argumentName); name && name->identifier)
                                m_names.insert(name->identifier->name);
                    if (function->lpFunctionBody)
                        addStatements(function->lpFunctionBody->body);
                }
                ForEachSubExpression(expression, addExpression);
                continue;
            }
            auto statement = std::move(statements.back());
            statements.pop_back();
            if (!statement)
                continue;
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody) {
                if (function->bIsLocalDeclaration && !function->functionName.empty())
                    m_names.insert(function->functionName.substr(0, function->functionName.find_first_of(".:")));
                addStatements(function->lpFunctionBody->body);
            }
            if (const auto declaration = NodeCast<ClassDeclarationNode>(statement)) {
                m_names.insert(declaration->className);
                for (const auto &method : declaration->methods)
                    if (method)
                        addExpression(method);
            }
            ForEachStatementExpression(statement, addExpression);
            ForEachChildBlock(statement, addStatements);
        }
    }

    const std::vector<std::shared_ptr<Statement>> *m_root = nullptr;
    std::unordered_set<std::string> m_names;
    bool m_namesCollected = false;
};
