//
// Created by Dottik on 25/12/2026.
//

// The compiler folds `x ^ k` of an x it knows with `pow`, where the VM raises to 0.5, 2 and 3 by means that round and sign zeros
// otherwise. Where the two disagree, splits `local x = v` into `local x` and `x = v`: the compiler then knows no value of x. A power
// of a number written out becomes the number the VM makes.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/DeadCodeSupport.hpp"

#include <bit>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

class FoldedPowerGuard {
  public:
    static void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        std::vector<const BinaryExpressionNode *> powers;
        auto collect = [&](std::vector<Stmt> &body) {
            for (const auto &statement : body) {
                ForEachStatementExpression(statement, [&](const Expr &expression) { Collect(expression, powers); });
                if (const auto expression = AsExpression(statement))
                    Collect(expression, powers);
            }
        };
        Fission::VisitEveryBlock(statements, collect);
        if (powers.empty())
            return;

        const Fission::ScopeMap map{statements};
        boost::unordered_flat_set<const Statement *> told;
        for (const auto *power : powers) {
            if (Raised(&map, *power))
                told.insert(Fission::SoleDeclaration(map, map.Of(power->left)));
        }
        if (told.empty())
            return;
        auto split = [&](std::vector<Stmt> &body) {
            for (size_t at = 0; at < body.size(); ++at) {
                if (!told.contains(body[at].get()))
                    continue;
                auto &declaration = *NodeAs<VariableDeclarationNode>(body[at]);
                const auto name = NodeAs<IdentifierExpressionNode>(declaration.identifier)->identifier;
                auto store = Fission::MakeShared<AssignmentStatementNode>(
                    Fission::MakeShared<IdentifierExpressionNode>(name), std::exchange(declaration.value, nullptr)
                );
                declaration.bConst = false;
                body.insert(body.begin() + static_cast<std::ptrdiff_t>(++at), std::move(store));
            }
        };
        Fission::VisitEveryBlock(statements, split);
    }

  private:
    using Expr = std::shared_ptr<Expression>;
    using Stmt = std::shared_ptr<Statement>;

    static void Collect(const Expr &expression, std::vector<const BinaryExpressionNode *> &powers) {
        if (!expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return;
        ForEachSubExpression(expression, [&](const Expr &child) { Collect(child, powers); });
        const auto *binary = NodeAs<BinaryExpressionNode>(expression);
        if (!binary || binary->op != "^" || binary->bRaisedByRegister || !binary->left || !AsLiteral<NumberLiteralNode>(binary->right))
            return;
        if (binary->left->nodeKind == ASTNodeKind::IdentifierExpression)
            powers.push_back(binary);
        else if (const auto raised = Raised(nullptr, *binary))
            const_cast<Expr &>(expression) = Fission::MakeShared<NumberLiteralNode>(*raised);
    }

    // what the VM makes of a power the compiler would fold to something else
    static std::optional<double> Raised(const Fission::ScopeMap *map, const BinaryExpressionNode &power) {
        const auto base = ValueOf(map, power.left);
        if (!base)
            return std::nullopt;
        const double exponent = AsLiteral<NumberLiteralNode>(power.right)->value;
        const double folded = std::pow(*base, exponent), raised = Fission::PowerByConstant(*base, exponent);
        const bool agree = std::bit_cast<uint64_t>(folded) == std::bit_cast<uint64_t>(raised) || (Fission::IsNaNDouble(folded) && Fission::IsNaNDouble(raised));
        return agree ? std::nullopt : std::optional{raised};
    }

    // the number the compiler knows `expression` to be, through locals never given another
    static std::optional<double> ValueOf(const Fission::ScopeMap *map, const Expr &expression, int depth = 0) {
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return literal->value;
        if (!expression || depth > 16)
            return std::nullopt;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression)) {
            const auto value = unary->op == "-" ? ValueOf(map, unary->operand, depth + 1) : std::nullopt;
            return value ? std::optional{-*value} : std::nullopt;
        }
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression)) {
            const auto left = ValueOf(map, binary->left, depth + 1), right = left ? ValueOf(map, binary->right, depth + 1) : std::nullopt;
            if (!right)
                return std::nullopt;
            if (binary->op == "+")
                return *left + *right;
            if (binary->op == "-")
                return *left - *right;
            if (binary->op == "*")
                return *left * *right;
            if (binary->op == "/")
                return *left / *right;
            if (binary->op == "//")
                return std::floor(*left / *right);
            if (binary->op == "%")
                return *left - std::floor(*left / *right) * *right;
            return binary->op == "^" ? std::optional{std::pow(*left, *right)} : std::nullopt;
        }
        const uint32_t binding = map ? map->Of(expression) : Fission::ScopeMap::kNone;
        const auto *declaration = binding != Fission::ScopeMap::kNone && map->IsConstant(binding) ? Fission::SoleDeclaration(*map, binding) : nullptr;
        return declaration ? ValueOf(map, declaration->value, depth + 1) : std::nullopt;
    }
};
