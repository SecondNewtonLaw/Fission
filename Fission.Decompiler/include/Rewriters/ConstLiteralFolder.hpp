// Propagates immutable literal locals into their reads and folds literal-only expressions.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "SafetyGuard.hpp"

#include <cmath>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>

class ConstLiteralFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ConstLocalMarker{}.Run(statements);
        PushScope();
        TransformBlock(statements);
        PopScope();
    }

  private:
    using Constant = std::variant<std::monostate, bool, double, std::string>;
    struct Binding {
        size_t depth;
        Constant value;
    };
    // innermost binding per name, so a lookup costs one probe however deep the nesting
    std::unordered_map<std::string, std::vector<Binding>> m_bindings;
    std::vector<std::vector<std::vector<Binding> *>> m_scopes;

    void PushScope() { m_scopes.emplace_back(); }

    void PopScope() {
        for (auto *stack : m_scopes.back())
            stack->pop_back();
        m_scopes.pop_back();
    }

    void Bind(const std::string &name, Constant value) {
        auto &stack = m_bindings[name];
        if (!stack.empty() && stack.back().depth == m_scopes.size()) {
            stack.back().value = std::move(value);
            return;
        }
        stack.push_back({m_scopes.size(), std::move(value)});
        m_scopes.back().push_back(&stack);
    }

    static bool Truthy(const Constant &value) {
        if (std::holds_alternative<std::monostate>(value))
            return false;
        if (const auto *boolean = std::get_if<bool>(&value))
            return *boolean;
        return true;
    }

    static std::optional<double> Number(const Constant &value) {
        if (const auto *number = std::get_if<double>(&value))
            return *number;
        return std::nullopt;
    }

    static std::optional<std::string> String(const Constant &value) {
        if (const auto *text = std::get_if<std::string>(&value))
            return *text;
        return std::nullopt;
    }

    static std::string NameOf(const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        if (!identifier || !identifier->identifier || identifier->identifier->bIsGlobal)
            return {};
        return identifier->identifier->name;
    }

    static std::shared_ptr<Expression> Literal(const Constant &value) {
        if (const auto *number = std::get_if<double>(&value))
            return Fission::MakeShared<NumberLiteralNode>(*number);
        if (const auto *boolean = std::get_if<bool>(&value))
            return Fission::MakeShared<BooleanLiteralNode>(*boolean);
        if (const auto *text = std::get_if<std::string>(&value))
            return Fission::MakeShared<StringLiteralNode>(*text);
        return Fission::MakeShared<NilLiteralNode>();
    }

    bool Lookup(const std::string &name, Constant &out) const {
        if (name.empty())
            return false;
        const auto found = m_bindings.find(name);
        if (found == m_bindings.end() || found->second.empty() || std::holds_alternative<std::monostate>(found->second.back().value))
            return false;
        out = found->second.back().value;
        return true;
    }

    void Shadow(const std::string &name) {
        if (!name.empty())
            Bind(name, std::monostate{});
    }

    void ShadowTarget(const std::shared_ptr<Expression> &target) {
        Shadow(NameOf(target));
    }

    static bool Finite(double value) { return Fission::IsFiniteDouble(value); }

    std::optional<Constant> Evaluate(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
            return std::nullopt;
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return Constant{literal->value};
        if (const auto literal = AsLiteral<IntegerLiteralNode>(expression))
            return Constant{static_cast<double>(literal->value)};
        if (const auto literal = AsLiteral<StringLiteralNode>(expression))
            return Constant{literal->value};
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return Constant{literal->value};
        if (AsLiteral<NilLiteralNode>(expression))
            return Constant{std::monostate{}};
        if (const std::string name = NameOf(expression); !name.empty()) {
            Constant value;
            if (Lookup(name, value))
                return value;
            return std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            const auto operand = Evaluate(unary->operand);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return Constant{!Truthy(*operand)};
            if (unary->op == "-") {
                if (const auto number = Number(*operand); number && Finite(*number))
                    return Constant{-*number};
            }
            if (unary->op == "#") {
                if (const auto text = String(*operand))
                    return Constant{static_cast<double>(text->size())};
            }
            return std::nullopt;
        }
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary)
            return std::nullopt;
        const auto left = Evaluate(binary->left);
        if (!left)
            return std::nullopt;
        if (binary->op == "and")
            return Truthy(*left) ? Evaluate(binary->right) : left;
        if (binary->op == "or")
            return Truthy(*left) ? left : Evaluate(binary->right);
        const auto right = Evaluate(binary->right);
        if (!right)
            return std::nullopt;
        const auto ln = Number(*left), rn = Number(*right);
        const auto ls = String(*left), rs = String(*right);
        if (binary->op == "..") {
            if (ls && rs)
                return Constant{*ls + *rs};
            return std::nullopt;
        }
        if (ln && rn) {
            const double a = *ln, b = *rn;
            if (binary->op == "+" && Finite(a + b))
                return Constant{a + b};
            if (binary->op == "-" && Finite(a - b))
                return Constant{a - b};
            if (binary->op == "*" && Finite(a * b))
                return Constant{a * b};
            if (binary->op == "/" && b != 0 && Finite(a / b))
                return Constant{a / b};
            if (binary->op == "//" && b != 0 && Finite(std::floor(a / b)))
                return Constant{std::floor(a / b)};
            if (binary->op == "%" && b != 0 && Finite(a - std::floor(a / b) * b))
                return Constant{a - std::floor(a / b) * b};
            if (binary->op == "^" && Finite(std::pow(a, b)))
                return Constant{std::pow(a, b)};
            if (binary->op == "==")
                return Constant{a == b};
            if (binary->op == "~=")
                return Constant{a != b};
            if (binary->op == "<")
                return Constant{a < b};
            if (binary->op == "<=")
                return Constant{a <= b};
            if (binary->op == ">")
                return Constant{a > b};
            if (binary->op == ">=")
                return Constant{a >= b};
        }
        if (ls && rs) {
            if (binary->op == "==")
                return Constant{*ls == *rs};
            if (binary->op == "~=")
                return Constant{*ls != *rs};
            if (binary->op == "<")
                return Constant{*ls < *rs};
            if (binary->op == "<=")
                return Constant{*ls <= *rs};
            if (binary->op == ">")
                return Constant{*ls > *rs};
            if (binary->op == ">=")
                return Constant{*ls >= *rs};
        }
        if (binary->op == "==" || binary->op == "~=") {
            const bool bothNil = std::holds_alternative<std::monostate>(*left) && std::holds_alternative<std::monostate>(*right);
            const bool sameKind = (std::holds_alternative<bool>(*left) && std::holds_alternative<bool>(*right)) ||
                                  (std::holds_alternative<double>(*left) && std::holds_alternative<double>(*right)) ||
                                  (std::holds_alternative<std::string>(*left) && std::holds_alternative<std::string>(*right));
            if (bothNil || sameKind)
                return Constant{binary->op == "=="};
        }
        return std::nullopt;
    }

    static bool ContainsIdentifier(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return true;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return false;
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || ContainsIdentifier(child); });
        return found;
    }

    void TransformExpr(std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        const bool hadIdentifier = (expression->nodeKind == ASTNodeKind::BinaryExpression || expression->nodeKind == ASTNodeKind::UnaryExpression) &&
                                   ContainsIdentifier(expression);
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            const std::string name = NameOf(expression);
            Constant value;
            if (!name.empty() && Lookup(name, value)) {
                expression = Literal(value);
                return;
            }
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            TransformFunction(*std::static_pointer_cast<FunctionDeclarationNode>(expression));
            return;
        }
        if (expression->nodeKind == ASTNodeKind::LiteralValue) {
            if (const auto table = NodeCast<TableLiteralNode>(expression)) {
                for (auto &entry : table->expressions) {
                    if (const auto pair = NodeCast<BinaryExpressionNode>(entry); pair && pair->op == "=") {
                        if (pair->nodeKind == ASTNodeKind::TableBinaryExpression)
                            TransformExpr(pair->left);
                        TransformExpr(pair->right);
                        continue;
                    }
                    TransformExpr(entry);
                }
            }
            return;
        }
        switch (expression->nodeKind) {
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(expression);
            TransformExpr(binary->left);
            TransformExpr(binary->right);
            break;
        }
        case ASTNodeKind::UnaryExpression: {
            const auto unary = std::static_pointer_cast<UnaryExpressionNode>(expression);
            TransformExpr(unary->operand);
            break;
        }
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(expression);
            TransformExpr(call->callee);
            for (auto &argument : call->arguments)
                TransformExpr(argument);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(expression);
            TransformExpr(call->calledOn);
            for (auto &argument : call->arguments)
                TransformExpr(argument);
            return;
        }
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(expression);
            TransformExpr(member->table);
            TransformExpr(member->key);
            return;
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(expression);
            TransformExpr(index->left);
            TransformExpr(index->right);
            return;
        }
        case ASTNodeKind::IfExpression: {
            const auto conditional = std::static_pointer_cast<IfExpressionNode>(expression);
            TransformExpr(conditional->condition);
            TransformExpr(conditional->thenExpr);
            TransformExpr(conditional->elseExpr);
            if (const auto condition = Evaluate(conditional->condition)) {
                expression = Truthy(*condition) ? conditional->thenExpr : conditional->elseExpr;
                TransformExpr(expression);
                return;
            }
            return;
        }
        default:
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                TransformExpr(const_cast<std::shared_ptr<Expression> &>(child));
            });
            return;
        }
        if (hadIdentifier)
            if (const auto value = Evaluate(expression); value && !std::holds_alternative<std::monostate>(*value))
                if (expression->nodeKind == ASTNodeKind::BinaryExpression || expression->nodeKind == ASTNodeKind::UnaryExpression)
                    expression = Literal(*value);
    }

    // Keep store targets (including index keys) as the source wrote them; folding a constant key lets loop
    // rerolling mistake a few dead table stores for an unrolled numeric loop.
    void TransformTarget(const std::shared_ptr<Expression> &) {}

    void TransformBlock(std::vector<std::shared_ptr<Statement>> &body) {
        for (auto &statement : body) {
            Fission::CheckDecompileDeadline();
            TransformStatement(statement);
        }
    }

    void BindDeclaration(const std::shared_ptr<VariableDeclarationNode> &declaration) {
        const std::string name = NameOf(declaration->identifier);
        if (!name.empty() && declaration->extraIdentifiers.empty() && declaration->bConst && declaration->value) {
            if (const auto value = Evaluate(declaration->value); value && !std::holds_alternative<std::monostate>(*value)) {
                Bind(name, *value);
                return;
            }
        }
        Shadow(name);
        for (const auto &extra : declaration->extraIdentifiers)
            ShadowTarget(extra);
    }

    void BindCallResults(CallExpressionNode &call) {
        if (!call.bIsLocalDeclaration)
            return;
        for (const auto &ret : call.rets)
            ShadowTarget(ret);
    }

    void BindCallResults(NameCallExpressionNode &call) {
        if (!call.bIsLocalDeclaration)
            return;
        for (const auto &ret : call.rets)
            ShadowTarget(ret);
    }

    void TransformFunction(FunctionDeclarationNode &function) {
        PushScope();
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                ShadowTarget(argument->argumentName);
        if (function.lpFunctionBody)
            TransformBlock(function.lpFunctionBody->body);
        PopScope();
    }

    void TransformStatement(std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            TransformExpr(declaration->value);
            for (auto &extra : declaration->extraValues)
                TransformExpr(extra);
            BindDeclaration(declaration);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
            TransformTarget(assignment->left);
            TransformExpr(assignment->right);
            for (auto &extra : assignment->extraLeft)
                TransformTarget(extra);
            for (auto &extra : assignment->extraRight)
                TransformExpr(extra);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
            TransformTarget(compound->left);
            TransformExpr(compound->right);
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement);
            TransformExpr(expression->expression);
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression))
                BindCallResults(*call);
            else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression))
                BindCallResults(*method);
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(statement);
            for (auto &value : ret->returnValues)
                TransformExpr(value);
            return;
        }
        case ASTNodeKind::IfStatement: {
            const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
            TransformExpr(branch->condition);
            if (branch->thenBranch) {
                PushScope();
                TransformBlock(branch->thenBranch->body);
                PopScope();
            }
            if (branch->elseBranch) {
                PushScope();
                TransformBlock(branch->elseBranch->body);
                PopScope();
            }
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto loop = std::static_pointer_cast<WhileStatementNode>(statement);
            TransformExpr(loop->condition);
            if (loop->body) {
                PushScope();
                TransformBlock(loop->body->body);
                PopScope();
            }
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto loop = std::static_pointer_cast<RepeatStatementNode>(statement);
            PushScope();
            if (loop->body)
                TransformBlock(loop->body->body);
            TransformExpr(loop->condition);
            PopScope();
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            TransformExpr(loop->startVariable);
            TransformExpr(loop->maxIncreased);
            TransformExpr(loop->increaseBy);
            PushScope();
            ShadowTarget(loop->loopVariable);
            if (loop->lpLoopBody)
                TransformBlock(loop->lpLoopBody->body);
            PopScope();
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            TransformExpr(loop->generator);
            TransformExpr(loop->state);
            TransformExpr(loop->index);
            PushScope();
            for (const auto &variable : loop->loopVariables)
                ShadowTarget(variable);
            if (loop->body)
                TransformBlock(loop->body->body);
            PopScope();
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (function->bIsLocalDeclaration)
                Shadow(function->functionName);
            TransformFunction(*function);
            return;
        }
        case ASTNodeKind::BlockStatement: {
            const auto block = std::static_pointer_cast<BlockStatementNode>(statement);
            PushScope();
            TransformBlock(block->body);
            PopScope();
            return;
        }
        default:
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) {
                TransformExpr(const_cast<std::shared_ptr<Expression> &>(slot));
            });
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &blockBody) {
                PushScope();
                TransformBlock(blockBody);
                PopScope();
            });
            return;
        }
    }
};
