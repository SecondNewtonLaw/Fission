//
// Created by Dottik on 23/12/2026.
//

// Luau lets a function have at most 200 locals in scope at once. Where a program has more, stretches of statements whose locals
// nothing below them names go into `do ... end`, the widest first, until it fits. Where no block can end, as in tests nested in tests,
// a local past the limit takes over the variable of one done with.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

class LocalLimiter {
  public:
    // The map is stale for the changed functions afterwards, but for what it says of globals.
    explicit LocalLimiter(const Fission::ScopeMap &map) : m_map(map) {}

    void Run(std::vector<std::shared_ptr<Statement>> &root) {
        const auto &bindings = m_map.Bindings();
        std::vector<size_t> owned(m_map.Functions().size());
        for (const auto &binding : bindings)
            ++owned[binding.function];
        for (uint32_t function = 0; function < owned.size(); ++function) {
            if (owned[function] <= kLimit)
                continue;
            m_opens.clear();
            m_within.clear();
            size_t parameters = 0;
            for (uint32_t binding = 0; binding < bindings.size(); ++binding)
                if (bindings[binding].function != function)
                    continue;
                else if (const auto *declaration = bindings[binding].declaration)
                    m_opens[declaration].push_back(binding);
                else
                    ++parameters;
            const auto *node = m_map.Functions()[function].node;
            if (auto *body = !node ? &root : node->lpFunctionBody ? &node->lpFunctionBody->body : nullptr)
                Limit(*body, parameters);
        }
        if (m_crowded)
            Reuser{root};
    }

  private:
    using ScopeMap = Fission::ScopeMap;
    using Stmt = std::shared_ptr<Statement>;

    // leaves room for what a later compiler gives a local of its own
    static constexpr size_t kLimit = 190, kAllowed = 199;

    const ScopeMap &m_map;
    // of the function at hand: the bindings each statement makes, and the most locals in scope at once inside one
    boost::unordered_flat_map<const Statement *, std::vector<uint32_t>> m_opens;
    boost::unordered_flat_map<const Statement *, size_t> m_within;
    // no block frees enough somewhere
    bool m_crowded = false;

    // how many locals the statement leaves in scope behind it; a loop's variables stay inside
    size_t Opened(const Stmt &statement) const {
        const auto found = m_opens.find(statement.get());
        return found == m_opens.end() || m_map.Bindings()[found->second.front()].kind == ScopeMap::BindingKind::LoopVariable ? 0 : found->second.size();
    }

    size_t Most(const std::vector<Stmt> &body) {
        size_t most = 0, open = 0;
        for (const auto &statement : body) {
            open += Opened(statement);
            most = std::max(most, open + Within(statement));
        }
        return most;
    }

    size_t Within(const Stmt &statement) {
        if (!statement || statement->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return 0;
        if (const auto known = m_within.find(statement.get()); known != m_within.end())
            return known->second;
        size_t most = 0;
        ForEachChildBlock(statement, [&](std::vector<Stmt> &body) { most = std::max(most, Most(body)); });
        if (const auto made = m_opens.find(statement.get()); made != m_opens.end() && !Opened(statement))
            most += made->second.size();
        m_within[statement.get()] = most;
        return most;
    }

    // An export or a class of the module has to stand in the module's own list.
    static bool StaysInPlace(const Stmt &statement) {
        const auto *variable = NodeAs<VariableDeclarationNode>(statement);
        const auto *function = NodeAs<FunctionDeclarationNode>(statement);
        const auto *type = NodeAs<ClassDeclarationNode>(statement);
        return (variable && variable->bExported) || (function && function->bExported) || (type && (type->bExported || !type->bLocal));
    }

    // Locals done with stand among some still used. Where a block up to `at` starts best that takes the first along while the others
    // are declared ahead of it, and how many more those are than the others.
    std::pair<size_t, size_t> StartAmongLive(
        const std::vector<Stmt> &body, const size_t at, const std::vector<bool> &gone, const std::vector<size_t> &ahead, const std::vector<size_t> &lastUse,
        const std::vector<size_t> &scope
    ) const {
        size_t start = at, later = 0;
        std::ptrdiff_t gain = 0, best = 0;
        for (size_t first = at; first-- > 0;) {
            if (scope[first] + later >= kAllowed)
                break;
            const size_t opened = gone[first] || ahead[first] < body.size() ? 0 : Opened(body[first]);
            if (!opened)
                continue;
            if (lastUse[first] < at) {
                gain += static_cast<std::ptrdiff_t>(opened);
            } else if (NodeAs<ClassDeclarationNode>(body[first]) || StaysInPlace(body[first])) {
                break;
            } else {
                gain -= static_cast<std::ptrdiff_t>(opened);
                later += opened;
            }
            if (gain > best) {
                best = gain;
                start = first;
            }
        }
        return {start, static_cast<size_t>(best)};
    }

    // `local x` goes to `declared`; what is left of the statement sets it, null when it set nothing.
    static Stmt DeclareAhead(const Stmt &statement, std::vector<Stmt> &declared) {
        const auto declare = [&](const std::shared_ptr<Expression> &name, const std::shared_ptr<Expression> &type) {
            auto bare = Fission::MakeShared<VariableDeclarationNode>(name, nullptr);
            if (type)
                bare->type = type;
            declared.push_back(bare);
            return Fission::MakeShared<IdentifierExpressionNode>(NodeAs<IdentifierExpressionNode>(name)->identifier);
        };
        if (const auto *variable = NodeAs<VariableDeclarationNode>(statement)) {
            auto store = Fission::MakeShared<AssignmentStatementNode>(declare(variable->identifier, variable->type.value_or(nullptr)), variable->value);
            for (size_t extra = 0; extra < variable->extraIdentifiers.size(); ++extra)
                store->extraLeft.push_back(declare(variable->extraIdentifiers[extra], extra < variable->extraTypes.size() ? variable->extraTypes[extra] : nullptr));
            store->extraRight = variable->extraValues;
            return variable->value ? store : nullptr;
        }
        if (const auto *function = NodeAs<FunctionDeclarationNode>(statement)) {
            auto named = Fission::MakeShared<FunctionDeclarationNode>(*function);
            declared.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(function->functionName)));
            named->bIsLocalDeclaration = false;
            return named;
        }
        const auto set = [&]<typename Node>(const Node &call) -> Stmt {
            auto copy = Fission::MakeShared<Node>(call);
            for (size_t result = 0; result < copy->rets.size(); ++result)
                copy->rets[result] = declare(copy->rets[result], result < copy->retTypes.size() ? copy->retTypes[result] : nullptr);
            copy->retTypes.clear();
            copy->bIsLocalDeclaration = copy->bConst = false;
            return Fission::MakeShared<ExpressionStatementNode>(copy);
        };
        const auto &expression = static_cast<ExpressionStatementNode *>(statement.get())->expression;
        if (const auto *call = NodeAs<CallExpressionNode>(expression))
            return set(*call);
        return set(*NodeAs<NameCallExpressionNode>(expression));
    }

    void Limit(std::vector<Stmt> &body, const size_t above) {
        const size_t count = body.size();
        if (above + Most(body) <= kLimit)
            return;
        std::vector<uint32_t> ends(count);
        for (size_t at = 0; at < count; ++at) {
            const auto span = m_map.SpanOf(body[at].get());
            if (!span)
                return;
            ends[at] = span->end;
        }
        // the first statement of the longest stretch that ends at each one and holds every use of its locals
        std::vector<size_t> from(count), lastUse(count);
        std::vector<std::pair<size_t, size_t>> live;
        for (size_t at = 0; at < count; ++at) {
            size_t last = StaysInPlace(body[at]) ? count : at;
            if (Opened(body[at]))
                for (const uint32_t binding : m_opens.at(body[at].get())) {
                    const auto &uses = m_map.Bindings()[binding].occurrences;
                    const uint32_t point = m_map.Bindings()[binding].uncertain ? UINT32_MAX : uses.empty() ? 0 : m_map.Occurrences()[uses.back()].at;
                    last = std::max(last, static_cast<size_t>(std::ranges::upper_bound(ends, point) - ends.begin()));
                }
            lastUse[at] = last;
            if (last > at)
                live.emplace_back(at, last);
            while (!live.empty() && live.back().second <= at)
                live.pop_back();
            from[at] = live.empty() ? 0 : live.back().first + 1;
        }

        // the stretches put in blocks, one inside another or apart, and for each statement whether a block that ended took its locals along
        std::vector<std::pair<size_t, size_t>> blocks;
        std::vector<bool> gone;
        // declared ahead of the block that starts at the statement given, and set where it stood
        std::vector<size_t> ahead;
        std::vector<size_t> scope(count);
        size_t open = 0;
        const auto standing = [&](size_t at) { return gone[at] || ahead[at] < count ? 0 : Opened(body[at]); };
        // puts a block from `first`, which no other holds, to `last`
        const auto close = [&](size_t first, size_t last) {
            for (const auto &block : blocks)
                if (block.first <= last)
                    last = std::max(last, block.second);
            blocks.emplace_back(first, last);
            for (size_t at = first; at <= last; ++at) {
                if (gone[at] || !Opened(body[at]) || ahead[at] < first)
                    continue;
                if (lastUse[at] > last) {
                    ahead[at] = first;
                } else {
                    open -= Opened(body[at]);
                    gone[at] = true;
                }
            }
        };
        const auto fit = [&](const bool declaresAhead) {
            blocks.clear();
            gone.assign(count, false);
            ahead.assign(count, count);
            open = above;
            for (size_t at = 0; at < count; ++at) {
                open += Opened(body[at]);
                while (open + Within(body[at]) > kLimit) {
                    std::vector<size_t> held(at + 1);
                    for (size_t before = 0; before < at; ++before)
                        held[before + 1] = held[before] + standing(before);
                    size_t best = 0, freed = 0;
                    for (size_t last = 0; last < at; ++last)
                        if (from[last] <= last && held[last + 1] - held[from[last]] > freed) {
                            freed = held[last + 1] - held[from[last]];
                            best = last;
                        }
                    const auto [among, gain] = declaresAhead ? StartAmongLive(body, at, gone, ahead, lastUse, scope) : std::pair<size_t, size_t>{};
                    if (!freed && !gain) {
                        if (!declaresAhead)
                            return false;
                        m_crowded = true;
                        break;
                    }
                    const bool apart = freed * 2 >= gain;
                    size_t first = apart ? from[best] : among;
                    while (!standing(first))
                        ++first;
                    close(first, apart ? best : at - 1);
                }
                scope[at] = open;
            }
            return true;
        };
        // blocks around locals nothing below names leave every declaration where it is
        if (!fit(false))
            fit(true);

        for (size_t at = 0; at < count; ++at)
            if (body[at] && body[at]->nodeKind != ASTNodeKind::FunctionDeclarationNode) {
                const auto made = m_opens.find(body[at].get());
                const size_t own = made != m_opens.end() && !Opened(body[at]) ? made->second.size() : 0;
                ForEachChildBlock(body[at], [&](std::vector<Stmt> &inner) { Limit(inner, scope[at] + own); });
            }
        if (blocks.empty())
            return;
        std::ranges::sort(blocks);
        std::vector<Stmt> rebuilt;
        std::vector<std::pair<std::shared_ptr<BlockStatementNode>, size_t>> inside;
        std::vector<std::vector<Stmt>> declared(count);
        for (size_t at = 0; at < count; ++at)
            if (ahead[at] < count)
                body[at] = DeclareAhead(body[at], declared[ahead[at]]);
        for (size_t at = 0, next = 0; at < count; ++at) {
            const auto put = [&](Stmt statement) { (inside.empty() ? rebuilt : inside.back().first->body).push_back(std::move(statement)); };
            for (auto &declaration : declared[at])
                put(std::move(declaration));
            for (; next < blocks.size() && blocks[next].first == at; ++next) {
                auto block = Fission::MakeShared<BlockStatementNode>();
                block->bEmitAsDoBlock = true;
                put(block);
                inside.emplace_back(std::move(block), blocks[next].second);
            }
            if (body[at])
                put(std::move(body[at]));
            while (!inside.empty() && inside.back().second == at)
                inside.pop_back();
        }
        body = std::move(rebuilt);
    }

    class Reuser {
      public:
        explicit Reuser(std::vector<Stmt> &root) : m_map(root) {
            for (uint32_t binding = 0; binding < m_map.Bindings().size(); ++binding)
                if (const auto *declaration = m_map.Bindings()[binding].declaration)
                    m_opens[declaration].push_back(binding);
            std::vector<size_t> parameters(m_map.Functions().size());
            for (const auto &binding : m_map.Bindings())
                parameters[binding.function] += !binding.declaration;
            for (uint32_t function = 0; function < parameters.size(); ++function) {
                const auto *node = m_map.Functions()[function].node;
                m_slots.assign(parameters[function], {});
                if (auto *body = !node ? &root : node->lpFunctionBody ? &node->lpFunctionBody->body : nullptr)
                    Walk(*body);
            }
        }

      private:
        // a variable in scope, the statement that declares it where another may take it over, and the last place that names it
        struct Slot {
            uint32_t binding = ScopeMap::kNone;
            Stmt declaration;
            uint32_t last = UINT32_MAX;
        };

        ScopeMap m_map;
        boost::unordered_flat_map<const Statement *, std::vector<uint32_t>> m_opens;
        std::vector<Slot> m_slots;

        void Walk(std::vector<Stmt> &body) {
            const size_t outer = m_slots.size();
            for (auto &statement : body) {
                const auto made = m_opens.find(statement.get());
                const bool stays = made != m_opens.end() && m_map.Bindings()[made->second.front()].kind != ScopeMap::BindingKind::LoopVariable;
                if (stays && m_slots.size() >= kLimit && made->second.size() == 1 && TakeOver(statement, made->second.front()))
                    continue;
                const size_t inside = m_slots.size();
                if (made != m_opens.end())
                    for (const uint32_t binding : made->second)
                        m_slots.push_back(MayChange(binding) && !StaysInPlace(statement) ? Slot{binding, statement, LastUse(binding)} : Slot{});
                if (statement && statement->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                    ForEachChildBlock(statement, [&](std::vector<Stmt> &inner) { Walk(inner); });
                if (!stays)
                    m_slots.resize(inside);
            }
            m_slots.resize(outer);
        }

        bool MayChange(const uint32_t binding) const {
            const auto &variable = m_map.Bindings()[binding];
            return variable.kind == ScopeMap::BindingKind::Local && !variable.captured && !variable.uncertain && !variable.exported;
        }

        uint32_t LastUse(const uint32_t binding) const { return m_map.Occurrences()[m_map.Bindings()[binding].occurrences.back()].at; }

        bool TakeOver(Stmt &statement, const uint32_t binding) {
            if (!MayChange(binding) || StaysInPlace(statement))
                return false;
            const auto &variable = m_map.Bindings()[binding];
            for (size_t at = m_slots.size(); at-- > 0;) {
                auto &slot = m_slots[at];
                // a variable older than the loop may be read again on the next pass
                if (!slot.declaration || slot.last >= variable.begin || m_map.Bindings()[slot.binding].loop != variable.loop)
                    continue;
                const std::string name = m_map.Bindings()[slot.binding].name;
                if (!m_map.Rename(binding, name, true))
                    continue;
                slot.last = LastUse(binding);
                Loosen(slot.declaration);
                std::vector<Stmt> declared;
                statement = DeclareAhead(statement, declared);
                if (!statement)
                    statement = Fission::MakeShared<AssignmentStatementNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)), Fission::MakeShared<NilLiteralNode>()
                    );
                return true;
            }
            return false;
        }

        // the declaration is no longer of one value, nor of one type
        static void Loosen(const Stmt &statement) {
            const auto loosen = [](auto &node) {
                node.bConst = false;
                node.retTypes.clear();
            };
            if (auto *variable = NodeAs<VariableDeclarationNode>(statement)) {
                variable->bConst = false;
                variable->type.reset();
                variable->extraTypes.clear();
            } else if (const auto *expression = NodeAs<ExpressionStatementNode>(statement)) {
                if (auto *call = NodeAs<CallExpressionNode>(expression->expression))
                    loosen(*call);
                else if (auto *method = NodeAs<NameCallExpressionNode>(expression->expression))
                    loosen(*method);
            }
        }
    };
};
