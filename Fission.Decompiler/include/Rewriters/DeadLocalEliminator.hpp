//
// Created by Dottik on 8/6/2026.
//

// Removes unread local declarations only when their initializer cannot raise or have effects. In note mode it removes
// nothing and marks each unread local kept only because its initializer may invoke a metamethod.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/DeadCodeSupport.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cstddef>
#include <cstdint>
#include <format>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class DeadLocalEliminator {
  public:
    explicit DeadLocalEliminator(bool noteKept = false) : m_noteKept(noteKept) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) const {
        if (m_noteKept)
            Note(statements);
        else
            Elimination{statements}.Run();
    }

  private:
    using Body = std::vector<std::shared_ptr<Statement>>;
    using Map = Fission::ScopeMap;

    bool m_noteKept = false;

    class Elimination {
      public:
        explicit Elimination(Body &statements) : m_statements(statements), m_map(statements), m_model(m_map), m_gone(m_map.Occurrences().size()) {}

        void Run() {
            boost::unordered_flat_set<const Statement *> dead;
            std::vector<VariableDeclarationNode *> overwritten;
            // a value names only variables declared before the one it is for
            for (auto id = static_cast<uint32_t>(m_map.Bindings().size()); id-- > 0;) {
                const auto &variable = m_map.Bindings()[id];
                const auto *declaration = Fission::SoleDeclaration(m_map, id);
                const auto span = declaration ? m_map.SpanOf(declaration) : std::nullopt;
                if (!span || declaration->bExported || variable.uncertain || m_gone[variable.occurrences.front()])
                    continue;
                const bool unnamed = NextLive(id, span->end) == Map::kNone;
                if ((declaration->bRetain && !(unnamed && !declaration->value)) ||
                    (!unnamed && (!declaration->value || !StoredBeforeRead(id, *declaration, *span))))
                    continue;
                if (declaration->value && !(IsLeftover(declaration->value) && m_model.OfExpression(declaration->value).Unnoticed()))
                    continue;
                if (unnamed)
                    dead.insert(declaration);
                else
                    overwritten.push_back(const_cast<VariableDeclarationNode *>(declaration));
                Forget(*span);
            }
            for (auto *declaration : overwritten) {
                declaration->value = nullptr;
                declaration->bDroppedStore = true;
            }
            if (dead.empty())
                return;
            auto erase = [&](Body &body) { std::erase_if(body, [&](const std::shared_ptr<Statement> &statement) { return dead.contains(statement.get()); }); };
            Fission::VisitEveryBlock(m_statements, erase);
        }

      private:
        Body &m_statements;
        const Map m_map;
        const Fission::EffectModel m_model;
        // per occurrence, whether what it stands in goes
        std::vector<bool> m_gone;
        // the list each statement is in, and the statement each list belongs to; none for a function's own
        boost::unordered_flat_map<const Statement *, const Body *> m_bodyOf;
        boost::unordered_flat_map<const Body *, const Statement *> m_ownerOf;

        void Locate() {
            auto visit = [&](const Body &body) {
                for (const auto &statement : body) {
                    m_bodyOf[statement.get()] = &body;
                    ForEachChildBlock(statement, [&](const Body &inner) { m_ownerOf[&inner] = statement.get(); });
                }
            };
            Fission::VisitEveryBlock(m_statements, visit);
        }

        void Forget(const Map::Span &span) {
            const auto &all = m_map.Occurrences();
            const auto first = std::ranges::lower_bound(all, span.begin, {}, &Map::Occurrence::at);
            for (auto index = static_cast<size_t>(first - all.begin()); index < all.size() && all[index].at < span.end; ++index)
                m_gone[index] = true;
        }

        // the first occurrence past a point that stays
        uint32_t NextLive(uint32_t id, uint32_t point) const {
            const auto &all = m_map.Bindings()[id].occurrences;
            auto next = std::ranges::upper_bound(all, point, {}, [&](uint32_t index) { return m_map.Occurrences()[index].at; });
            while (next != all.end() && m_gone[*next])
                ++next;
            return next == all.end() ? Map::kNone : *next;
        }

        // Whether nothing can read what the declaration gives the variable.
        bool StoredBeforeRead(uint32_t id, const VariableDeclarationNode &declaration, const Map::Span &span) {
            if (!Fission::SoleStore(m_map.Occurrences()[NextLive(id, span.end)]))
                return false;
            if (m_bodyOf.empty())
                Locate();
            const auto body = m_bodyOf.find(&declaration);
            if (body == m_bodyOf.end())
                return false;
            // an early `continue` still runs the `until` that sees the variable
            const auto last = m_map.SpanOf(body->second->back().get());
            return last && m_map.Occurrences()[m_map.Bindings()[id].occurrences.back()].at < last->end &&
                   StoresFirst(id, Map::Span{span.end, last->end}, *body->second);
        }

        // Whether each way through the statements of `body` within the span stores the variable before any reads it.
        bool StoresFirst(uint32_t id, const Map::Span &span, const Body &body) const {
            const uint32_t first = NextLive(id, span.begin);
            if (first == Map::kNone || m_map.Occurrences()[first].at > span.end)
                return false;
            const Statement *at = Fission::SoleStore(m_map.Occurrences()[first]);
            while (at) {
                const auto around = m_bodyOf.find(at);
                if (around == m_bodyOf.end() || !m_map.SpanOf(at))
                    return false;
                if (around->second == &body)
                    return true;
                const auto owner = m_ownerOf.find(around->second);
                if (owner == m_ownerOf.end() || owner->second->nodeKind != ASTNodeKind::IfStatement)
                    return false;
                const auto *branch = static_cast<const IfStatementNode *>(owner->second);
                if (!branch->elseBranch || branch->elseBranch->body.empty() || &branch->elseBranch->body == around->second)
                    return false;
                const auto whole = m_map.SpanOf(branch), other = m_map.SpanOf(branch->elseBranch->body.front().get());
                if (!whole || !other || !StoresFirst(id, Map::Span{other->begin, whole->end}, branch->elseBranch->body))
                    return false;
                at = branch;
            }
            return false;
        }

        // the kinds of value compiling or folding leaves behind; a program's own record of named fields stays
        static bool IsLeftover(const std::shared_ptr<Expression> &expression) {
            if (!expression)
                return false;
            switch (expression->nodeKind) {
            case ASTNodeKind::FunctionDeclarationNode:
                return true;
            case ASTNodeKind::IdentifierExpression: {
                const auto &identifier = static_cast<const IdentifierExpressionNode *>(expression.get())->identifier;
                return identifier && !identifier->bIsGlobal;
            }
            case ASTNodeKind::BinaryExpression:
                if (static_cast<const BinaryExpressionNode *>(expression.get())->op == "=")
                    return false;
                break;
            case ASTNodeKind::LiteralValue:
            case ASTNodeKind::UnaryExpression:
            case ASTNodeKind::TableBinaryExpression:
                break;
            default:
                return false;
            }
            bool leftover = true;
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { leftover = leftover && IsLeftover(child); });
            return leftover;
        }
    };

    // the first operator of the value that may run a metamethod, innermost first, or empty
    static std::string MetamethodOperator(const Fission::EffectModel &model, const std::shared_ptr<Expression> &value) {
        const auto *unary = NodeAs<UnaryExpressionNode>(value);
        const auto *binary = NodeAs<BinaryExpressionNode>(value);
        if (!unary && !binary)
            return {};
        std::string found;
        ForEachSubExpression(value, [&](const std::shared_ptr<Expression> &operand) {
            if (found.empty())
                found = MetamethodOperator(model, operand);
        });
        if (!found.empty())
            return found;
        const std::string &op = unary ? unary->op : binary->op;
        if (op == "not " || op == "and" || op == "or" || !model.OfExpression(value).calls)
            return {};
        using Type = Fission::EffectModel::Type;
        if ((op == "==" || op == "~=") && binary && (model.TypeOf(binary->left) != Type::Unknown || model.TypeOf(binary->right) != Type::Unknown))
            return {};
        return op;
    }

    static void Note(Body &statements) {
        const Map map{statements};
        const Fission::EffectModel model{map};
        boost::unordered_flat_map<const Statement *, std::string> notes;
        for (uint32_t id = 0; id < map.Bindings().size(); ++id) {
            const auto &variable = map.Bindings()[id];
            const auto *declaration = Fission::SoleDeclaration(map, id);
            if (!declaration || variable.uncertain || variable.occurrences.size() > 1)
                continue;
            if (const auto op = MetamethodOperator(model, declaration->value); !op.empty())
                notes[declaration] =
                    std::format("Fission: INFO: '{}' is never read, but its '{}' may invoke a metamethod, so it is not optimized away", variable.name, op);
        }
        const auto noteOf = [&](const std::shared_ptr<Statement> &statement) -> std::string {
            if (const auto note = notes.find(statement.get()); note != notes.end())
                return note->second;
            const auto *declaration = NodeAs<VariableDeclarationNode>(statement);
            return declaration && declaration->bDroppedStore
                       ? "Fission: INFO: the local below was first given a value that is overwritten before any read, so that store is optimized away"
                       : "";
        };
        auto insert = [&](Body &body) {
            Body noted;
            noted.reserve(body.size());
            for (auto &statement : body) {
                if (const auto note = noteOf(statement); !note.empty())
                    noted.push_back(Fission::MakeShared<CommentNode>(note, true, true));
                noted.push_back(std::move(statement));
            }
            body = std::move(noted);
        };
        Fission::VisitEveryBlock(statements, insert);
    }
};
