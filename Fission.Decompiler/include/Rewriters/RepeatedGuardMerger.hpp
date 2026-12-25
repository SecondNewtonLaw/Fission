//
// Created by Dottik on 21/12/2026.
//

// Joins consecutive `if`s that test one condition, or its negation, into one.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/ScopedRewriter.hpp"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// Dropping the second test must drop no effect, so a tested comparison needs an operand
// no metamethod can apply to.
class RepeatedGuardMerger : public Fission::ScopedRewriter {
  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override { MergeBlock(stmts); }

  private:
    using Block = std::vector<std::shared_ptr<Statement>>;
    using ScopeMap = Fission::ScopeMap;

    struct Test {
        // one per truth value and its negation, whatever the spelling
        std::string key;
        bool negated = false;
    };

    // the map still points into them
    Block m_joined;

    static constexpr uint32_t kFuel = 64;

    std::optional<std::string> OperandKey(const std::shared_ptr<Expression> &expression) const {
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression)) {
            const auto bits = std::bit_cast<uint64_t>(literal->value);
            // 0 and -0 compare alike
            return "n" + std::to_string((bits << 1) == 0 ? 0 : bits);
        }
        if (const auto literal = AsLiteral<IntegerLiteralNode>(expression))
            return "i" + std::to_string(literal->value);
        if (const auto literal = AsLiteral<StringLiteralNode>(expression))
            return "s" + std::to_string(literal->value.size()) + ":" + literal->value;
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return literal->value ? "true" : "false";
        if (AsLiteral<NilLiteralNode>(expression))
            return "nil";
        const uint32_t binding = Scopes().Of(expression);
        if (binding == ScopeMap::kNone || Scopes().Bindings()[binding].uncertain)
            return std::nullopt;
        return "v" + std::to_string(binding);
    }

    std::optional<Test> TestOf(const std::shared_ptr<Expression> &expression) const {
        if (const auto operand = Fission::Conditions::NotOperand(expression)) {
            auto inner = TestOf(operand);
            if (inner)
                inner->negated = !inner->negated;
            return inner;
        }
        const auto *binary = NodeAs<BinaryExpressionNode>(expression);
        if (!binary) {
            auto operand = OperandKey(expression);
            return operand ? std::optional{Test{std::move(*operand)}} : std::nullopt;
        }
        if (binary->op == "and" || binary->op == "or") {
            const bool either = binary->op == "or";
            const auto left = TestOf(binary->left), right = TestOf(binary->right);
            if (!left || !right)
                return std::nullopt;
            const auto term = [&](const Test &side) { return (side.negated != either ? "!" : "") + side.key; };
            return Test{"(" + term(*left) + "&" + term(*right) + ")", either};
        }
        if (!Fission::Conditions::IsComparison(binary->op))
            return std::nullopt;
        auto left = OperandKey(binary->left), right = OperandKey(binary->right);
        if (!left || !right)
            return std::nullopt;
        const bool equality = binary->op == "==" || binary->op == "~=";
        if (equality ? *right < *left : binary->op[0] == '>')
            std::swap(left, right);
        const char *op = equality ? "=" : binary->op.size() == 2 ? "<=" : "<";
        return Test{"(" + *left + op + *right + ")", binary->op == "~="};
    }

    // What a mention of a variable stores in it, null for nil; none where that is not one plain value.
    static std::optional<std::shared_ptr<Expression>> StoredBy(const ScopeMap::Occurrence &mention) {
        if (mention.statement && mention.statement->nodeKind == ASTNodeKind::AssignmentStatement) {
            const auto *store = static_cast<const AssignmentStatementNode *>(mention.statement);
            if (store->left.get() == mention.node && store->extraLeft.empty() && store->extraRight.empty())
                return store->right;
        } else if (mention.statement && mention.statement->nodeKind == ASTNodeKind::VariableDeclaration) {
            const auto *declaration = static_cast<const VariableDeclarationNode *>(mention.statement);
            if (declaration->identifier.get() == mention.node && declaration->extraIdentifiers.empty())
                return declaration->value;
        }
        return std::nullopt;
    }

    // Whether the value is nil, a boolean, a number or a string, which no comparison runs a metamethod for. `block`: the statements
    // that run one after the other up to it.
    bool IsPrimitive(const std::shared_ptr<Expression> &expression, const Block &block, uint32_t &fuel) {
        using Type = Fission::EffectModel::Type;
        if (!expression)
            return true;
        if (fuel == 0)
            return false;
        --fuel;
        const auto type = Model().TypeOf(expression);
        if (type != Type::Unknown)
            return type != Type::Vector && type != Type::Table && type != Type::Function;
        if (const auto *unary = NodeAs<UnaryExpressionNode>(expression))
            return unary->op != "-" || IsPrimitive(unary->operand, block, fuel);
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression))
            return IsPrimitive(binary->left, block, fuel) && IsPrimitive(binary->right, block, fuel);
        const uint32_t binding = Scopes().Of(expression);
        if (binding == ScopeMap::kNone)
            return false;
        const auto &variable = Scopes().Bindings()[binding];
        if (variable.uncertain || variable.kind != ScopeMap::BindingKind::Local)
            return false;
        const auto &occurrences = Scopes().Occurrences();
        const auto stores = [&](const uint32_t index) { return occurrences[index].access != ScopeMap::Access::Read; };
        const uint32_t at = Scopes().Find(expression.get())->at;
        const auto before = std::ranges::partition_point(variable.occurrences, [&](const uint32_t index) { return occurrences[index].at < at; });
        const auto last = std::find_if(std::make_reverse_iterator(before), variable.occurrences.rend(), stores);
        if (last != variable.occurrences.rend() && !variable.writtenInClosure &&
            std::ranges::any_of(block, [&](const std::shared_ptr<Statement> &statement) { return statement.get() == occurrences[*last].statement; })) {
            const auto value = StoredBy(occurrences[*last]);
            return value && IsPrimitive(*value, block, fuel);
        }
        return std::ranges::all_of(variable.occurrences, [&](const uint32_t index) {
            const auto value = stores(index) ? StoredBy(occurrences[index]) : std::optional<std::shared_ptr<Expression>>{nullptr};
            return value && IsPrimitive(*value, {}, fuel);
        });
    }

    // whether a test already run once runs no code of the program when run again
    bool RepeatsQuietly(const std::shared_ptr<Expression> &test, const Block &block) {
        if (const auto operand = Fission::Conditions::NotOperand(test))
            return RepeatsQuietly(operand, block);
        const auto *binary = NodeAs<BinaryExpressionNode>(test);
        if (!binary)
            return true;
        if (binary->op == "and" || binary->op == "or")
            return RepeatsQuietly(binary->left, block) && RepeatsQuietly(binary->right, block);
        uint32_t left = kFuel, right = kFuel;
        return IsPrimitive(binary->left, block, left) || IsPrimitive(binary->right, block, right);
    }

    // whether an arm may change what the test reads
    bool Changes(const IfStatementNode &branch, const std::shared_ptr<Expression> &test) {
        const auto read = Model().OfExpression(test);
        const auto changes = [&](const std::shared_ptr<BlockStatementNode> &arm) {
            if (!arm)
                return false;
            const auto effects = Model().OfStatements(arm->body);
            return effects.writesUnknown || (effects.calls && (read.readsShared || !read.unshared.empty())) ||
                   std::ranges::any_of(read.reads, [&](const uint32_t binding) { return std::ranges::binary_search(effects.writes, binding); });
        };
        return changes(branch.thenBranch) || changes(branch.elseBranch);
    }

    static bool Ends(const Block &block) {
        const auto last = std::ranges::find_if(block.rbegin(), block.rend(), [](const auto &statement) { return statement != nullptr; });
        return last != block.rend() && ((*last)->nodeKind == ASTNodeKind::ReturnExpression || (*last)->nodeKind == ASTNodeKind::BreakStatement ||
                                        (*last)->nodeKind == ASTNodeKind::ContinueStatement);
    }

    // whether `second` run in one block after `first` would read a local of `first` for something else
    bool Shadows(const std::shared_ptr<BlockStatementNode> &first, const std::shared_ptr<BlockStatementNode> &second) const {
        if (!first || !second || Ends(first->body))
            return false;
        std::optional<ScopeMap::Span> code;
        for (const auto &statement : second->body) {
            if (!statement)
                continue;
            const auto span = Scopes().SpanOf(statement.get());
            if (!span)
                return true;
            code = code ? ScopeMap::Span{std::min(code->begin, span->begin), std::max(code->end, span->end)} : *span;
        }
        if (!code)
            return false;
        const auto fromOutside = [&](const ScopeMap::Occurrence &mention) {
            return mention.binding == ScopeMap::kNone || Scopes().Bindings()[mention.binding].begin <= code->begin;
        };
        bool shadows = false;
        for (const auto &statement : first->body)
            Fission::ForEachDeclaredName(statement, [&](const std::string &name) { shadows = shadows || Scopes().AnyNamed(name, *code, fromOutside); });
        return shadows;
    }

    static void Append(std::shared_ptr<BlockStatementNode> &first, const std::shared_ptr<BlockStatementNode> &second) {
        if (!second || second->body.empty())
            return;
        if (!first || first->body.empty())
            first = second;
        else if (!Ends(first->body))
            first->body.insert(first->body.end(), second->body.begin(), second->body.end());
    }

    // Puts what `second` does after what `first` does. False, with nothing changed, when a name would come to mean another variable.
    bool Join(IfStatementNode &first, const IfStatementNode &second, const bool flipped) const {
        const auto &onThen = flipped ? second.elseBranch : second.thenBranch;
        const auto &onElse = flipped ? second.thenBranch : second.elseBranch;
        if (Shadows(first.thenBranch, onThen) || Shadows(first.elseBranch, onElse))
            return false;
        Append(first.thenBranch, onThen);
        Append(first.elseBranch, onElse);
        return true;
    }

    void MergeBlock(Block &stmts) {
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto first = NodeCast<IfStatementNode>(stmts[index]);
            const auto test = first && first->condition ? TestOf(first->condition) : std::nullopt;
            if (!test)
                continue;
            auto latest = first;
            size_t next = index + 1;
            for (; next < stmts.size(); ++next) {
                const auto second = NodeCast<IfStatementNode>(stmts[next]);
                const auto again = second && second->condition ? TestOf(second->condition) : std::nullopt;
                if (!again || again->key != test->key || !RepeatsQuietly(first->condition, stmts) || Changes(*latest, first->condition) ||
                    !Join(*first, *second, again->negated != test->negated))
                    break;
                m_joined.push_back(second);
                latest = second;
            }
            if (latest == first)
                continue;
            stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(index) + 1, stmts.begin() + static_cast<std::ptrdiff_t>(next));
            if (!first->thenBranch)
                first->thenBranch = Fission::MakeShared<BlockStatementNode>();
            // the arm that leaves goes first, as a guard
            if (first->elseBranch && Ends(first->elseBranch->body) && !Ends(first->thenBranch->body)) {
                std::swap(first->thenBranch, first->elseBranch);
                first->condition = Fission::Conditions::Inverted(first->condition);
            }
            first->bEmptyElse = first->bEmptyElse && !first->elseBranch;
            first->bEmptyThen = first->bEmptyThen && first->thenBranch->body.empty();
            MergeBlock(first->thenBranch->body);
            if (first->elseBranch)
                MergeBlock(first->elseBranch->body);
        }
    }
};
