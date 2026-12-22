//
// Created by Dottik on 1/10/2026.
//

// Marks each run of statements the compiler inlined from one function. A run is wrapped in `do ... end` only when nothing after it reads a
// name it declares; otherwise it is only commented, leaving scoping to the hoister and ScopeBlockIntroducer.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "InlineCallRecovery.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <format>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_set>
#include <vector>

class InlineRegionMarker {
  public:
    explicit InlineRegionMarker(std::shared_ptr<const InlineSourceMap> sources) : m_sources(std::move(sources)) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        if (m_sources)
            Mark(statements, -1, nullptr);
    }

    // `statement` runs a call rebuilt from the body the compiler inlined for `source`
    static void MarkRecovered(const std::shared_ptr<Statement> &statement, int32_t source) {
        bool marked = false;
        std::function<void(const std::shared_ptr<Expression> &)> mark = [&](const std::shared_ptr<Expression> &expression) {
            if (marked || !expression || NodeCast<FunctionDeclarationNode>(expression))
                return;
            if (const auto call = NodeCast<CallExpressionNode>(expression))
                call->recoveredFrom = source, marked = true;
            else if (const auto method = NodeCast<NameCallExpressionNode>(expression))
                method->recoveredFrom = source, marked = true;
            else
                ForEachSubExpression(expression, mark);
        };
        mark(AsExpression(statement));
        ForEachStatementExpression(statement, mark);
    }

    // Says which calls were rebuilt, ahead of the statements they ended up in; a note any earlier would keep passes from folding them.
    void NoteRecovered(std::vector<std::shared_ptr<Statement>> &statements, bool chained = false) const {
        std::vector<std::shared_ptr<Statement>> noted;
        noted.reserve(statements.size());
        for (auto &statement : statements) {
            std::vector<int32_t> sources;
            std::function<void(const std::shared_ptr<Expression> &)> collect = [&](const std::shared_ptr<Expression> &expression) {
                if (!expression)
                    return;
                if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
                    if (function->lpFunctionBody)
                        NoteRecovered(function->lpFunctionBody->body);
                    return;
                }
                const auto *call = NodeAs<CallExpressionNode>(expression);
                const auto *method = NodeAs<NameCallExpressionNode>(expression);
                if (const int32_t source = call ? call->recoveredFrom : method ? method->recoveredFrom : -1; source >= 0 && !std::ranges::contains(sources, source))
                    sources.push_back(source);
                ForEachSubExpression(expression, collect);
            };
            if (statement) {
                collect(AsExpression(statement));
                ForEachStatementExpression(statement, collect);
                const auto *branch = NodeAs<IfStatementNode>(statement);
                ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) {
                    // a note ahead of an `elseif` would make it a nested `if`
                    NoteRecovered(body, branch && branch->elseBranch && &body == &branch->elseBranch->body && body.size() == 1 && NodeAs<IfStatementNode>(body.front()));
                });
            }
            if (!chained)
                for (const int32_t source : sources) {
                    const auto &name = m_sources->sources[source].function->debugName;
                    noted.push_back(
                        Fission::MakeShared<CommentNode>(
                            std::format("Fission: INFO: call to {} recovered from its inlined body", name ? std::format("'{}'", *name) : std::string("an anonymous function")),
                            true, true
                        )
                    );
                }
            noted.push_back(std::move(statement));
        }
        statements = std::move(noted);
    }

  private:
    std::shared_ptr<const InlineSourceMap> m_sources;

    using NamesOfStatements = std::vector<std::optional<std::optional<DeclarationHoister::NameSet>>>;
    // what runs once a nested block ends: a repeat's test over its body, then the enclosing block's statements from `from` on
    struct After {
        const std::shared_ptr<Expression> &test;
        const std::vector<std::shared_ptr<Statement>> &statements;
        size_t from;
        NamesOfStatements &mentioned;
        const After *outer;
    };

    static bool Mentions(const std::vector<std::shared_ptr<Statement>> &statements, size_t at, NamesOfStatements &mentioned, const std::string &name) {
        auto &names = mentioned[at];
        if (!names)
            names = DeclarationHoister::MentionedNames(statements[at]);
        return !*names || (*names)->contains(name);
    }

    static bool ReadAfter(const After *after, const std::string &name) {
        for (; after; after = after->outer) {
            if (after->test && DeclarationHoister::ExpressionMentions(after->test, name))
                return true;
            for (size_t later = after->from; later < after->statements.size(); ++later) {
                const auto &statement = after->statements[later];
                if (!statement || !Mentions(after->statements, later, after->mentioned, name))
                    continue;
                // a later `local` of the name that does not read it is another variable
                const auto declaration = NodeCast<VariableDeclarationNode>(statement);
                return !(declaration && declaration->value && std::ranges::contains(DeclaredNames(statement), name) &&
                         !DeclarationHoister::ExpressionMentions(declaration->value, name));
            }
        }
        return false;
    }

    static bool AnyNested(const std::shared_ptr<Statement> &statement, const std::function<bool(const std::shared_ptr<Statement> &)> &predicate) {
        bool found = false;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || predicate(child) || AnyNested(child, predicate);
        });
        return found;
    }

    void MarkFunctions(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            if (function->lpFunctionBody)
                Mark(function->lpFunctionBody->body, -1, nullptr);
            else
                ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { MarkFunctions(child); });
        } else
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { MarkFunctions(child); });
    }

    static std::vector<std::string> DeclaredNames(const std::shared_ptr<Statement> &statement) {
        const auto nameOf = [](const std::shared_ptr<Expression> &target) {
            const auto identifier = NodeCast<IdentifierExpressionNode>(target);
            return identifier && identifier->identifier ? identifier->identifier->name : std::string{};
        };
        std::vector<std::string> names;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            names.push_back(nameOf(declaration->identifier));
        else if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->bIsLocalDeclaration)
            names.push_back(function->functionName);
        else if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                for (const auto &ret : call->rets)
                    names.push_back(nameOf(ret));
            if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                for (const auto &ret : call->rets)
                    names.push_back(nameOf(ret));
        }
        return names;
    }

    void Mark(std::vector<std::shared_ptr<Statement>> &statements, int32_t enclosing, const After *after) {
        constexpr int32_t kCaller = -1;
        std::vector<int32_t> origins(statements.size());
        // statements are only ever moved out behind the one being placed, so a later statement's names stay valid
        NamesOfStatements mentioned(statements.size());
        static const std::shared_ptr<Expression> none;
        for (size_t i = 0; i < statements.size(); ++i) {
            Fission::CheckDecompileDeadline();
            const auto &statement = statements[i];
            if (!statement)
                continue;
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
                Mark(function->lpFunctionBody->body, -1, nullptr);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { MarkFunctions(expression); });
            origins[i] = statement->inlineSource;
            // a test the compiler merged with an inlined return still guards caller code
            if (origins[i] >= 0 && AnyNested(statement, [](const auto &child) { return child && child->inlineSource == kCaller; }))
                origins[i] = kCaller;
            const int32_t inner = origins[i] >= 0 ? origins[i] : enclosing;
            // a repeat's `until` reads the body's locals
            const auto repeat = NodeCast<RepeatStatementNode>(statement);
            const After follows{repeat ? repeat->condition : none, statements, i + 1, mentioned, after};
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { Mark(body, inner, &follows); });
        }

        std::vector<std::shared_ptr<Statement>> rebuilt;
        rebuilt.reserve(statements.size());
        for (size_t i = 0; i < statements.size();) {
            const int32_t origin = origins[i];
            if (origin < 0 || origin == enclosing || static_cast<size_t>(origin) >= m_sources->sources.size()) {
                rebuilt.push_back(std::move(statements[i++]));
                continue;
            }
            const size_t start = i;
            while (i < statements.size() && origins[i] == origin)
                ++i;
            const auto &source = m_sources->sources[origin];
            auto comment = Fission::MakeShared<CommentNode>(
                std::format(
                    "Fission: INFO: inlined call to {} (defined at line {}, bytecode ID {})",
                    source.function->debugName ? std::format("'{}'", *source.function->debugName) : std::string("an anonymous function"), source.firstLine,
                    source.function->bytecodeId
                ),
                true, true
            );
            const auto readLater = [&](const std::string &name) {
                for (size_t later = i; later < statements.size(); ++later)
                    if (statements[later] && Mentions(statements, later, mentioned, name))
                        return true;
                return ReadAfter(after, name);
            };
            // bare `local x` heading the run evaluate nothing and may open before the block
            size_t body = start;
            while (body < i) {
                const auto declaration = NodeCast<VariableDeclarationNode>(statements[body]);
                if (!declaration || declaration->value)
                    break;
                ++body;
            }
            const bool scoped = std::all_of(
                statements.begin() + static_cast<std::ptrdiff_t>(body), statements.begin() + static_cast<std::ptrdiff_t>(i), [&](const auto &statement) {
                    return std::ranges::none_of(DeclaredNames(statement), [&](const std::string &name) { return !name.empty() && readLater(name); });
                }
            );
            if (!scoped || body == i) {
                rebuilt.push_back(comment);
                for (size_t k = start; k < i; ++k)
                    rebuilt.push_back(std::move(statements[k]));
                continue;
            }
            for (size_t k = start; k < body; ++k)
                rebuilt.push_back(std::move(statements[k]));
            auto region = Fission::MakeShared<BlockStatementNode>();
            region->bEmitAsDoBlock = true;
            region->body.push_back(comment);
            for (size_t k = body; k < i; ++k)
                region->body.push_back(std::move(statements[k]));
            rebuilt.push_back(std::move(region));
        }
        statements = std::move(rebuilt);
    }
};
