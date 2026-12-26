// Propagates immutable literal locals into their reads and folds literal-only expressions.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/LiteralValues.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "SafetyGuard.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

class ConstLiteralFolder : Fission::LiteralValues {
  public:
    // `all` or only the counter each copy of an unrolled loop's body holds for the closures it makes
    explicit ConstLiteralFolder(const bool all) : m_all(all) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        const Fission::ScopeMap map{statements};
        ConstLocalMarker::Mark(map);
        m_map = &map;
        m_values.assign(map.Bindings().size(), std::nullopt);
        m_counters.assign(map.Bindings().size(), m_all);
        // the copies follow each other in one register
        boost::unordered_flat_map<std::pair<uint32_t, int16_t>, uint32_t> counters;
        for (uint32_t at = 0; at < map.Bindings().size(); ++at) {
            const auto &binding = map.Bindings()[at];
            if (!binding.captured || !binding.declaration || binding.declaration->nodeKind != ASTNodeKind::VariableDeclaration ||
                !AsLiteral<NumberLiteralNode>(binding.value))
                continue;
            const auto declared = static_cast<const VariableDeclarationNode *>(binding.declaration)->declRegister;
            if (const auto [first, fresh] = counters.try_emplace({binding.function, declared}, at); !fresh && declared >= 0)
                m_counters[at] = m_counters[first->second] = true;
        }
        TransformBlock(statements);
        m_map = nullptr;
    }

  private:
    struct Result {
        // what it always gives, when that is known
        std::optional<Constant> value;
        // it named a variable; with counters alone, one of them
        bool names = false;
    };

    const bool m_all;
    const Fission::ScopeMap *m_map = nullptr;
    std::vector<bool> m_counters;
    // per variable never written again, the literal its declaration gives it
    std::vector<std::optional<Constant>> m_values;

    static std::optional<Constant> ValueOf(const std::shared_ptr<Expression> &literal) {
        // past this a double skips integers
        static constexpr int64_t kExact = int64_t{1} << 53;
        if (const auto integer = AsLiteral<IntegerLiteralNode>(literal))
            return integer->value >= -kExact && integer->value <= kExact ? std::optional{Constant{static_cast<double>(integer->value)}} : std::nullopt;
        return ConstantOf(literal);
    }

    static std::optional<Constant> FoldAlike(const std::string &op, const Constant &left, const Constant &right) {
        if (left.index() != right.index() || (op == ".." && !std::holds_alternative<std::string>(left)))
            return std::nullopt;
        return Fold(op, left, right);
    }

    // Spells the value out where the expression named a variable.
    static Result Settle(std::shared_ptr<Expression> &expression, std::optional<Constant> value, const bool names) {
        if (const auto *number = value ? std::get_if<double>(&*value) : nullptr; number && !Fission::IsFiniteDouble(*number))
            value.reset();
        if (names && value && !std::holds_alternative<std::monostate>(*value))
            expression = Literal(*value);
        return {std::move(value), names};
    }

    // an operator reads a bare local only once its other operand has run; what a closure may set by then stays worked out ahead
    void KeepReadAhead(std::shared_ptr<Expression> &left, std::shared_ptr<Expression> before, const std::shared_ptr<Expression> &right) const {
        const uint32_t binding = left == before ? Fission::ScopeMap::kNone : m_map->Of(left);
        if (binding != Fission::ScopeMap::kNone && m_map->Bindings()[binding].writtenInClosure && right &&
            right->nodeKind != ASTNodeKind::IdentifierExpression && right->nodeKind != ASTNodeKind::LiteralValue)
            left = std::move(before);
    }

    // `spreads`: it stands where a call gives all its results.
    Result Transform(std::shared_ptr<Expression> &expression, const bool spreads = false) {
        if (!expression)
            return {};
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue:
            if (const auto table = AsLiteral<TableLiteralNode>(expression))
                return {std::nullopt, TransformEntries(table->expressions)};
            return {ValueOf(expression), false};
        case ASTNodeKind::IdentifierExpression: {
            const uint32_t binding = m_map->Of(expression);
            if (binding == Fission::ScopeMap::kNone || !m_values[binding])
                return {std::nullopt, m_all};
            expression = Literal(*m_values[binding]);
            return {m_values[binding], true};
        }
        case ASTNodeKind::FunctionDeclarationNode:
            TransformFunction(*static_cast<FunctionDeclarationNode *>(expression.get()));
            return {};
        case ASTNodeKind::UnaryExpression: {
            auto *unary = static_cast<UnaryExpressionNode *>(expression.get());
            // the length alone would lose the text
            if (unary->op == "#" && m_map->Of(unary->operand) != Fission::ScopeMap::kNone)
                return {};
            const auto operand = Transform(unary->operand);
            return Settle(expression, operand.value ? Fold(unary->op, *operand.value) : std::nullopt, operand.names);
        }
        case ASTNodeKind::BinaryExpression: {
            auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            const auto before = binary->left;
            const auto left = Transform(binary->left);
            const auto right = Transform(binary->right);
            if (binary->op != "..")
                KeepReadAhead(binary->left, before, binary->right);
            std::optional<Constant> value;
            if (left.value && (binary->op == "and" || binary->op == "or"))
                value = Truthy(*left.value) == (binary->op == "and") ? right.value : left.value;
            else if (left.value && right.value)
                value = FoldAlike(binary->op, *left.value, *right.value);
            return Settle(expression, std::move(value), left.names || right.names);
        }
        case ASTNodeKind::IfExpression: {
            const auto choice = std::static_pointer_cast<IfExpressionNode>(expression);
            const auto condition = Transform(choice->condition);
            const auto first = Transform(choice->thenExpr);
            const auto second = Transform(choice->elseExpr);
            const bool names = condition.names || first.names || second.names;
            if (!condition.value || !(m_all || condition.names))
                return {std::nullopt, names};
            const bool taken = Truthy(*condition.value);
            const auto &arm = taken ? choice->thenExpr : choice->elseExpr;
            expression = spreads ? Fission::AdjustedToOne(arm) : arm;
            return {taken ? first.value : second.value, names};
        }
        case ASTNodeKind::CallExpression: {
            auto *call = static_cast<CallExpressionNode *>(expression.get());
            const bool names = Transform(call->callee).names;
            return {std::nullopt, TransformList(call->arguments) || names};
        }
        case ASTNodeKind::MethodCallExpression: {
            auto *call = static_cast<NameCallExpressionNode *>(expression.get());
            const bool names = Transform(call->calledOn).names;
            return {std::nullopt, TransformList(call->arguments) || names};
        }
        case ASTNodeKind::MemberExpression: {
            auto *member = static_cast<MemberExpressionNode *>(expression.get());
            const bool names = Transform(member->table).names;
            return {std::nullopt, Transform(member->key).names || names};
        }
        case ASTNodeKind::IndexExpression: {
            auto *index = static_cast<IndexExpressionNode *>(expression.get());
            const auto before = index->left;
            const bool names = Transform(index->left).names;
            const bool keyNames = Transform(index->right).names;
            KeepReadAhead(index->left, before, index->right);
            return {std::nullopt, keyNames || names};
        }
        case ASTNodeKind::CompoundAssignment:
            Transform(static_cast<CompoundBinaryExpressionNode *>(expression.get())->right);
            return {};
        default:
            return {};
        }
    }

    // Values the last of which spreads; whether any named a variable.
    bool TransformList(std::vector<std::shared_ptr<Expression>> &values) {
        bool names = false;
        for (auto &value : values)
            names |= Transform(value, &value == &values.back()).names;
        return names;
    }

    bool TransformEntries(std::vector<std::shared_ptr<Expression>> &entries) {
        bool names = false;
        for (auto &entry : entries) {
            auto *pair = NodeAs<BinaryExpressionNode>(entry);
            if (!pair || pair->op != "=") {
                names |= Transform(entry, &entry == &entries.back()).names;
                continue;
            }
            // `name = value` names a field
            if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                names |= Transform(pair->left).names;
            names |= Transform(pair->right).names;
        }
        return names;
    }

    // The values of `targets` places, the last of which spreads when there are fewer; what the first one gives.
    std::optional<Constant> TransformValues(std::shared_ptr<Expression> &first, std::vector<std::shared_ptr<Expression>> &rest, const size_t targets) {
        const bool spreads = targets > rest.size() + 1;
        auto value = Transform(first, spreads && rest.empty()).value;
        for (auto &extra : rest)
            Transform(extra, spreads && &extra == &rest.back());
        return value;
    }

    void TransformFunction(FunctionDeclarationNode &function) {
        if (function.lpFunctionBody)
            TransformBlock(function.lpFunctionBody->body);
    }

    void TransformBlock(std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &statement : body) {
            Fission::CheckDecompileDeadline();
            TransformStatement(statement);
        }
    }

    // Store targets stay as written: with a literal key a few dead stores look like an unrolled loop to the reroller.
    void TransformStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            auto *declaration = static_cast<VariableDeclarationNode *>(statement.get());
            auto value = TransformValues(declaration->value, declaration->extraValues, declaration->extraIdentifiers.size() + 1);
            const uint32_t binding = m_map->Of(declaration->identifier);
            if (binding != Fission::ScopeMap::kNone && m_counters[binding] && declaration->bConst && value && !std::holds_alternative<std::monostate>(*value))
                m_values[binding] = std::move(value);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            auto *assignment = static_cast<AssignmentStatementNode *>(statement.get());
            TransformValues(assignment->right, assignment->extraRight, assignment->extraLeft.size() + 1);
            return;
        }
        case ASTNodeKind::CompoundAssignment:
            Transform(static_cast<CompoundBinaryExpressionNode *>(statement.get())->right);
            return;
        case ASTNodeKind::ExpressionStatement:
            Transform(static_cast<ExpressionStatementNode *>(statement.get())->expression);
            return;
        case ASTNodeKind::ReturnExpression:
            TransformList(static_cast<ReturnStatementNode *>(statement.get())->returnValues);
            return;
        case ASTNodeKind::FunctionDeclarationNode:
            TransformFunction(*static_cast<FunctionDeclarationNode *>(statement.get()));
            return;
        case ASTNodeKind::ClassDeclaration: {
            auto *declaration = static_cast<ClassDeclarationNode *>(statement.get());
            Transform(declaration->superclass);
            for (const auto &method : declaration->methods)
                if (method)
                    TransformFunction(*method);
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            auto *loop = static_cast<RepeatStatementNode *>(statement.get());
            if (loop->body)
                TransformBlock(loop->body->body);
            Transform(loop->condition);
            return;
        }
        case ASTNodeKind::IfStatement:
            Transform(static_cast<IfStatementNode *>(statement.get())->condition);
            break;
        case ASTNodeKind::WhileStatement:
            Transform(static_cast<WhileStatementNode *>(statement.get())->condition);
            break;
        case ASTNodeKind::ForNumeric: {
            auto *loop = static_cast<ForNumericNode *>(statement.get());
            Transform(loop->startVariable);
            Transform(loop->maxIncreased);
            Transform(loop->increaseBy);
            break;
        }
        case ASTNodeKind::ForGeneral: {
            auto *loop = static_cast<ForGeneralNode *>(statement.get());
            Transform(loop->generator, !loop->state && !loop->index);
            Transform(loop->state, !loop->index);
            Transform(loop->index);
            break;
        }
        case ASTNodeKind::CallExpression: {
            auto *call = static_cast<CallExpressionNode *>(statement.get());
            Transform(call->callee);
            TransformList(call->arguments);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            auto *call = static_cast<NameCallExpressionNode *>(statement.get());
            Transform(call->calledOn);
            TransformList(call->arguments);
            return;
        }
        default:
            break;
        }
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &inner) { TransformBlock(inner); });
    }
};
