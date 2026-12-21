//
// Created by Dottik on 21/12/2026.
//

// Joins consecutive `if`s that test one condition, or its negation, into one.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Dropping the second test must drop no effect, so a tested comparison needs an operand
// no metamethod can apply to.
class RepeatedGuardMerger : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements)
            CollectDefinitions(statement);
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { MergeBlock(stmts); }

  private:
    using Block = std::vector<std::shared_ptr<Statement>>;

    struct Definitions {
        std::vector<std::shared_ptr<Expression>> values;
        bool unknown = false;
        int writes = 0;
    };
    std::unordered_map<std::string, Definitions> m_definitions;
    std::unordered_set<std::string> m_captured;
    static constexpr int kStoreDepth = 8;

    static const Identifier *Named(const std::shared_ptr<Expression> &expression) {
        const auto *id = NodeAs<IdentifierExpressionNode>(expression);
        return id ? id->identifier.get() : nullptr;
    }

    void Define(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &value, bool unknown) {
        const auto *id = Named(target);
        if (!id)
            return;
        auto &definitions = m_definitions[id->name];
        ++definitions.writes;
        if (unknown)
            definitions.unknown = true;
        else if (value)
            definitions.values.push_back(value);
    }

    void CollectDefinitions(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            CollectFunction(*function);
            return;
        }
        if (const auto *call = NodeAs<CallExpressionNode>(expression))
            for (const auto &ret : call->rets)
                Define(ret, nullptr, true);
        if (const auto *call = NodeAs<NameCallExpressionNode>(expression))
            for (const auto &ret : call->rets)
                Define(ret, nullptr, true);
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectDefinitions(child); });
    }

    void CollectFunction(const FunctionDeclarationNode &function) {
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                Define(argument->argumentName, nullptr, true);
        m_captured.insert(function.capturedNames.begin(), function.capturedNames.end());
        if (function.lpFunctionBody)
            for (const auto &inner : function.lpFunctionBody->body)
                CollectDefinitions(inner);
    }

    void CollectDefinitions(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        if (const auto *function = NodeAs<FunctionDeclarationNode>(statement)) {
            m_definitions[function->functionName].unknown = true;
            CollectFunction(*function);
            return;
        }
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            Define(declaration->identifier, declaration->value, false);
            for (const auto &extra : declaration->extraIdentifiers)
                Define(extra, nullptr, true);
        } else if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement))
            Define(assignment->left, assignment->right, false);
        else if (const auto *compound = NodeAs<CompoundBinaryExpressionNode>(statement))
            Define(compound->left, nullptr, true);
        ForEachLoopBinding(statement, [&](const std::shared_ptr<Expression> &binding) {
            Define(binding, nullptr, statement->nodeKind != ASTNodeKind::ForNumeric);
        });
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectDefinitions(expression); });
        ForEachChildBlock(statement, [&](const Block &body) {
            for (const auto &inner : body)
                CollectDefinitions(inner);
        });
    }

    template <typename Visit> static void ForEachLoopBinding(const std::shared_ptr<Statement> &statement, Visit &&visit) {
        if (const auto *loop = NodeAs<ForNumericNode>(statement))
            visit(loop->loopVariable);
        else if (const auto *loop = NodeAs<ForGeneralNode>(statement))
            for (const auto &binding : loop->loopVariables)
                visit(binding);
    }

    static bool IsComparison(const std::string &op) { return op == "==" || op == "~=" || op == "<" || op == "<=" || op == ">" || op == ">="; }

    // nil, a boolean, a number or a string: comparing it runs no metamethod. Read just before `block[at]`.
    bool Primitive(const std::shared_ptr<Expression> &expression, const Block &block, size_t at, int depth = 0) {
        if (!expression || AsLiteral<NumberLiteralNode>(expression) || AsLiteral<IntegerLiteralNode>(expression) ||
            AsLiteral<StringLiteralNode>(expression) || AsLiteral<BooleanLiteralNode>(expression) || AsLiteral<NilLiteralNode>(expression))
            return true;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression))
            return unary->op != "-" || Primitive(unary->operand, block, at, depth);
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression))
            return IsComparison(binary->op) || (Primitive(binary->left, block, at, depth) && Primitive(binary->right, block, at, depth));
        const auto *id = Named(expression);
        if (!id || id->bIsGlobal)
            return false;
        if (depth < kStoreDepth && !m_captured.contains(id->name))
            if (const auto store = ReachingStore(block, at, id->name)) {
                const auto *declaration = NodeAs<VariableDeclarationNode>(block[*store]);
                return Primitive(declaration ? declaration->value : NodeAs<AssignmentStatementNode>(block[*store])->right, block, *store, depth + 1);
            }
        const auto definitions = m_definitions.find(id->name);
        return definitions != m_definitions.end() && !definitions->second.unknown && std::ranges::all_of(definitions->second.values, [](const auto &value) {
            return value && (value->nodeKind == ASTNodeKind::LiteralValue ? !AsLiteral<TableLiteralNode>(value) : IsLength(value));
        });
    }

    static bool IsLength(const std::shared_ptr<Expression> &expression) {
        const auto *unary = NodeAs<UnaryExpressionNode>(expression);
        return unary && unary->op != "-";
    }

    // the statement of `block` before `at` that last wrote the name, when it is a plain store
    static std::optional<size_t> ReachingStore(const Block &block, size_t at, const std::string &name) {
        while (at-- > 0) {
            const auto *target = StoreTarget(block[at]);
            if (target && target->name == name)
                return at;
            if (Writes(Block{block[at]}, {name}))
                return std::nullopt;
        }
        return std::nullopt;
    }

    static const Identifier *StoreTarget(const std::shared_ptr<Statement> &statement) {
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement))
            return declaration->extraIdentifiers.empty() ? Named(declaration->identifier) : nullptr;
        const auto *assignment = NodeAs<AssignmentStatementNode>(statement);
        return assignment ? Named(assignment->left) : nullptr;
    }

    std::optional<std::string> OperandKey(const std::shared_ptr<Expression> &expression, std::unordered_set<std::string> &names) {
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return "n" + std::to_string(std::hash<double>{}(literal->value));
        if (const auto literal = AsLiteral<IntegerLiteralNode>(expression))
            return "i" + std::to_string(literal->value);
        if (const auto literal = AsLiteral<StringLiteralNode>(expression))
            return "s" + std::to_string(literal->value.size()) + ":" + literal->value;
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return literal->value ? "true" : "false";
        if (AsLiteral<NilLiteralNode>(expression))
            return "nil";
        const auto *id = Named(expression);
        if (!id || id->bIsGlobal)
            return std::nullopt;
        // a closure may write a captured local from any call
        const auto definitions = m_definitions.find(id->name);
        if (definitions == m_definitions.end() || (m_captured.contains(id->name) && definitions->second.writes > 1))
            return std::nullopt;
        names.insert(id->name);
        return "v" + id->name;
    }

    // one key per truth value and its negation, whatever the spelling
    std::optional<std::pair<std::string, bool>> TestKey(const std::shared_ptr<Expression> &expression, const Block &block, size_t at, std::unordered_set<std::string> &names) {
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression); unary && unary->op == "not ") {
            auto inner = TestKey(unary->operand, block, at, names);
            if (inner)
                inner->second = !inner->second;
            return inner;
        }
        const auto *binary = NodeAs<BinaryExpressionNode>(expression);
        if (!binary) {
            const auto operand = OperandKey(expression, names);
            return operand ? std::optional(std::pair(*operand, false)) : std::nullopt;
        }
        if (binary->op == "and" || binary->op == "or") {
            const bool either = binary->op == "or";
            const auto left = TestKey(binary->left, block, at, names), right = TestKey(binary->right, block, at, names);
            if (!left || !right)
                return std::nullopt;
            const auto term = [&](const std::pair<std::string, bool> &side) { return (side.second != either ? "!" : "") + side.first; };
            return std::pair("(" + term(*left) + "&" + term(*right) + ")", either);
        }
        if (!IsComparison(binary->op) || (!Primitive(binary->left, block, at) && !Primitive(binary->right, block, at)))
            return std::nullopt;
        auto left = OperandKey(binary->left, names), right = OperandKey(binary->right, names);
        if (!left || !right)
            return std::nullopt;
        const bool equality = binary->op == "==" || binary->op == "~=";
        if (equality ? *right < *left : binary->op[0] == '>')
            std::swap(left, right);
        const char *op = equality ? "=" : binary->op.size() == 2 ? "<=" : "<";
        return std::pair("(" + *left + op + *right + ")", binary->op == "~=");
    }

    static bool Writes(const std::shared_ptr<Expression> &expression, const std::unordered_set<std::string> &names) {
        if (!expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return false;
        const auto hit = [&](const std::vector<std::shared_ptr<Expression>> &rets) {
            return std::ranges::any_of(rets, [&](const auto &ret) {
                const auto *id = Named(ret);
                return id && names.contains(id->name);
            });
        };
        if (const auto *call = NodeAs<CallExpressionNode>(expression); call && hit(call->rets))
            return true;
        if (const auto *call = NodeAs<NameCallExpressionNode>(expression); call && hit(call->rets))
            return true;
        bool writes = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { writes = writes || Writes(child, names); });
        return writes;
    }

    // binding one of the names counts: the name no longer means what the first test read
    static bool Writes(const Block &block, const std::unordered_set<std::string> &names) {
        const auto named = [&](const std::shared_ptr<Expression> &target) {
            const auto *id = Named(target);
            return id && names.contains(id->name);
        };
        for (const auto &statement : block) {
            if (!statement)
                continue;
            if (const auto *function = NodeAs<FunctionDeclarationNode>(statement)) {
                if (names.contains(function->functionName))
                    return true;
                continue;
            }
            if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement);
                declaration && (named(declaration->identifier) || std::ranges::any_of(declaration->extraIdentifiers, named)))
                return true;
            if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement); assignment && named(assignment->left))
                return true;
            if (const auto *compound = NodeAs<CompoundBinaryExpressionNode>(statement); compound && named(compound->left))
                return true;
            bool writes = false;
            ForEachLoopBinding(statement, [&](const std::shared_ptr<Expression> &binding) { writes = writes || named(binding); });
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { writes = writes || Writes(expression, names); });
            ForEachChildBlock(statement, [&](const Block &body) { writes = writes || Writes(body, names); });
            if (writes)
                return true;
        }
        return false;
    }

    static bool Ends(const Block &block) {
        const auto last = std::ranges::find_if(block.rbegin(), block.rend(), [](const auto &statement) { return statement != nullptr; });
        return last != block.rend() && ((*last)->nodeKind == ASTNodeKind::ReturnExpression || (*last)->nodeKind == ASTNodeKind::BreakStatement ||
                                        (*last)->nodeKind == ASTNodeKind::ContinueStatement);
    }

    // what a statement binds in its own block
    template <typename Visit> static void ForEachBinding(const std::shared_ptr<Statement> &statement, Visit &&visit) {
        const auto bind = [&](const std::shared_ptr<Expression> &target) {
            if (const auto *id = Named(target))
                visit(id->name);
        };
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            bind(declaration->identifier);
            std::ranges::for_each(declaration->extraIdentifiers, bind);
        } else if (const auto *function = NodeAs<FunctionDeclarationNode>(statement))
            visit(function->functionName);
        else if (const auto *expression = NodeAs<ExpressionStatementNode>(statement))
            std::ranges::for_each(LocalResults(expression->expression), bind);
    }

    static std::vector<std::shared_ptr<Expression>> LocalResults(const std::shared_ptr<Expression> &expression) {
        if (const auto *call = NodeAs<CallExpressionNode>(expression); call && call->bIsLocalDeclaration)
            return call->rets;
        if (const auto *method = NodeAs<NameCallExpressionNode>(expression); method && method->bIsLocalDeclaration)
            return method->rets;
        return {};
    }

    // whether `appended` mentions a name `block` binds other than through its own declaration of it
    static bool Shadows(const Block &block, const Block &appended) {
        std::unordered_set<std::string> bound;
        for (const auto &statement : block)
            ForEachBinding(statement, [&](const std::string &name) { bound.insert(name); });
        for (const auto &statement : appended) {
            if (bound.empty())
                return false;
            std::unordered_set<std::string> mentioned;
            const auto collect = [&](const std::shared_ptr<Expression> &expression) {
                ScopeAwareRenamer::CollectIdentifierNames(Fission::MakeShared<ExpressionStatementNode>(expression), mentioned);
            };
            if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement))
                collect(declaration->value);
            else if (const auto *expression = NodeAs<ExpressionStatementNode>(statement); expression && !LocalResults(expression->expression).empty()) {
                if (const auto *call = NodeAs<CallExpressionNode>(expression->expression)) {
                    collect(call->callee);
                    std::ranges::for_each(call->arguments, collect);
                } else if (const auto *method = NodeAs<NameCallExpressionNode>(expression->expression)) {
                    collect(method->calledOn);
                    std::ranges::for_each(method->arguments, collect);
                }
            } else
                ScopeAwareRenamer::CollectIdentifierNames(statement, mentioned);
            if (std::ranges::any_of(mentioned, [&](const auto &name) { return bound.contains(name); }))
                return true;
            ForEachBinding(statement, [&](const std::string &name) { bound.erase(name); });
        }
        return false;
    }

    // `first` then `second`, as one block; false when joining them would rebind a name
    static bool Append(std::shared_ptr<BlockStatementNode> &first, const std::shared_ptr<BlockStatementNode> &second) {
        if (!second || second->body.empty() || (first && Ends(first->body)))
            return true;
        if (!first || first->body.empty()) {
            first = second;
            return true;
        }
        if (Shadows(first->body, second->body))
            return false;
        auto joined = Fission::MakeShared<BlockStatementNode>(*first);
        joined->body.insert(joined->body.end(), second->body.begin(), second->body.end());
        first = std::move(joined);
        return true;
    }

    bool TryMerge(const Block &block, size_t at) {
        const auto first = NodeCast<IfStatementNode>(block[at]), second = NodeCast<IfStatementNode>(block[at + 1]);
        if (!first || !second)
            return false;
        std::unordered_set<std::string> names;
        const auto firstKey = TestKey(first->condition, block, at, names);
        if (!firstKey)
            return false;
        const auto secondKey = TestKey(second->condition, block, at, names);
        if (!secondKey || firstKey->first != secondKey->first)
            return false;
        if ((first->thenBranch && Writes(first->thenBranch->body, names)) || (first->elseBranch && Writes(first->elseBranch->body, names)))
            return false;
        const bool flipped = firstKey->second != secondKey->second;
        auto thenBranch = first->thenBranch, elseBranch = first->elseBranch;
        if (!Append(thenBranch, flipped ? second->elseBranch : second->thenBranch) || !Append(elseBranch, flipped ? second->thenBranch : second->elseBranch))
            return false;
        // the arm that leaves goes first, as a guard
        if (elseBranch && Ends(elseBranch->body) && !(thenBranch && Ends(thenBranch->body))) {
            std::swap(thenBranch, elseBranch);
            first->condition = Fission::MakeShared<UnaryExpressionNode>("not ", first->condition);
        }
        first->thenBranch = thenBranch ? thenBranch : Fission::MakeShared<BlockStatementNode>();
        first->elseBranch = elseBranch;
        first->bEmptyElse = first->bEmptyElse && !elseBranch;
        first->bEmptyThen = first->bEmptyThen && first->thenBranch->body.empty();
        MergeBlock(first->thenBranch->body);
        if (first->elseBranch)
            MergeBlock(first->elseBranch->body);
        return true;
    }

    void MergeBlock(Block &stmts) {
        for (size_t index = 0; index + 1 < stmts.size();)
            if (TryMerge(stmts, index))
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index) + 1);
            else
                ++index;
    }
};
