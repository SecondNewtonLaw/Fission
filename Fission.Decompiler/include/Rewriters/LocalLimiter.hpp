//
// Created by Dottik on 23/12/2026.
//

// Luau lets a function have at most 200 locals in scope at once, and 255 registers for them and what a statement works out. Where a
// program has more, stretches of statements whose locals nothing below them names go into `do ... end`, the widest first, until it
// fits. Where no block can end, as in tests nested in tests, a local past the limit takes over the variable of one done with. What is
// still too much at once goes into fields of a table.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cstddef>
#include <cstdint>
#include <iterator>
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
        std::vector<size_t> owned(m_map.Functions().size()), parameters(m_map.Functions().size());
        for (const auto &binding : bindings) {
            ++owned[binding.function];
            parameters[binding.function] += !binding.declaration;
        }
        for (uint32_t binding = 0; binding < bindings.size(); ++binding)
            if (owned[bindings[binding].function] > kRoomy)
                m_loads.Add(binding);
        for (uint32_t function = 0; function < owned.size(); ++function) {
            const auto *node = m_map.Functions()[function].node;
            if (auto *body = !node ? &root : node->lpFunctionBody ? &node->lpFunctionBody->body : nullptr; body && owned[function] > kRoomy)
                Limit(*body, parameters[function], 0);
        }
        if (m_crowded) {
            Reuser{root};
            Spiller{root};
        }
    }

    // The registers above those in use that a statement works in, blocks in it excluded. Never fewer than Luau's compiler takes.
    static size_t Needs(const std::shared_ptr<Statement> &statement) {
        std::vector<std::shared_ptr<Expression>> values;
        size_t apart = 0;
        if (const auto *store = NodeAs<AssignmentStatementNode>(statement)) {
            const auto target = [&](const std::shared_ptr<Expression> &to) {
                if (to && to->nodeKind != ASTNodeKind::IdentifierExpression) {
                    values.push_back(to);
                    apart += 2;
                }
            };
            target(store->left);
            for (const auto &to : store->extraLeft)
                target(to);
            values.push_back(store->right);
            values.insert(values.end(), store->extraRight.begin(), store->extraRight.end());
        } else if (const auto standing = AsExpression(statement))
            values.push_back(standing);
        else
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &value) { values.push_back(value); });
        return apart + InARow(values, 0);
    }

  private:
    using ScopeMap = Fission::ScopeMap;
    using Stmt = std::shared_ptr<Statement>;

    // leaves room for what a later compiler gives a local of its own
    static constexpr size_t kLimit = 190, kAllowed = 199;
    // of 255, some for what the estimate leaves out
    static constexpr size_t kRegisters = 248;
    // a loop's own registers, that no local names
    static constexpr size_t kLoopState = 3;
    // a function with no more locals has room for whatever a statement of its bytecode took
    static constexpr size_t kRoomy = 60;

    // the most locals and the most registers in use at once
    struct Load {
        size_t locals = 0, registers = 0;
        void Meet(const Load &other, size_t above = 0) {
            locals = std::max(locals, above + other.locals);
            registers = std::max(registers, above + other.registers);
        }
    };
    static bool Fits(const size_t open, const size_t hidden, const Load &within) {
        return open + within.locals <= kLimit && open + hidden + within.registers <= kRegisters;
    }

    // what one value after the other takes, the first with `above` in use
    static size_t InARow(const std::vector<std::shared_ptr<Expression>> &values, const size_t above) {
        struct Work {
            std::shared_ptr<Expression> node;
            size_t above;
        };
        size_t most = above;
        std::vector<Work> work;
        const auto row = [&](const std::vector<std::shared_ptr<Expression>> &list, size_t from) {
            for (const auto &value : list)
                if (value)
                    work.push_back({value, from++});
        };
        row(values, above);
        while (!work.empty()) {
            const Work now = std::move(work.back());
            work.pop_back();
            most = std::max(most, now.above + 1);
            switch (now.node->nodeKind) {
            case ASTNodeKind::FunctionDeclarationNode:
                break;
            case ASTNodeKind::CallExpression: {
                const auto &call = static_cast<const CallExpressionNode &>(*now.node);
                row({call.callee}, now.above);
                row(call.arguments, now.above + 1);
                most = std::max(most, now.above + call.rets.size());
                break;
            }
            case ASTNodeKind::MethodCallExpression: {
                const auto &call = static_cast<const NameCallExpressionNode &>(*now.node);
                row({call.calledOn}, now.above);
                row(call.arguments, now.above + 2);
                most = std::max(most, now.above + call.rets.size());
                break;
            }
            case ASTNodeKind::LiteralValue:
                if (const auto *table = NodeAs<TableLiteralNode>(now.node)) {
                    // list items are stored sixteen at a time
                    size_t item = 0;
                    for (const auto &entry : table->expressions)
                        if (const auto *field = NodeAs<BinaryExpressionNode>(entry); field && field->op == "=")
                            row({field->left, field->right}, now.above + 1 + item % 16);
                        else
                            work.push_back({entry, now.above + 1 + item++ % 16});
                }
                break;
            case ASTNodeKind::IfExpression: {
                const auto &choice = static_cast<const IfExpressionNode &>(*now.node);
                row({choice.condition}, now.above + 1);
                row({choice.thenExpr}, now.above);
                row({choice.elseExpr}, now.above);
                break;
            }
            default: {
                // the value being made keeps its own register while its parts are worked out
                size_t at = now.above + 1;
                ForEachSubExpression(now.node, [&](const std::shared_ptr<Expression> &part) {
                    if (part)
                        work.push_back({part, at++});
                });
            }
            }
        }
        return most;
    }

    class Loads {
      public:
        explicit Loads(const ScopeMap &map) : m_map(map) {}

        void Add(const uint32_t binding) {
            if (const auto *declaration = m_map.Bindings()[binding].declaration)
                m_opens[declaration].push_back(binding);
        }

        // the bindings a statement makes; null for none
        [[nodiscard]] const std::vector<uint32_t> *Made(const Stmt &statement) const {
            const auto found = m_opens.find(statement.get());
            return found == m_opens.end() ? nullptr : &found->second;
        }

        // how many locals the statement leaves in scope behind it; a loop's variables stay inside
        [[nodiscard]] size_t Opened(const Stmt &statement) const {
            const auto *made = Made(statement);
            return !made || m_map.Bindings()[made->front()].kind == ScopeMap::BindingKind::LoopVariable ? 0 : made->size();
        }

        Load Most(const std::vector<Stmt> &body) {
            Load most;
            size_t open = 0;
            for (const auto &statement : body) {
                open += Opened(statement);
                most.Meet(Within(statement), open);
            }
            return most;
        }

        Load Within(const Stmt &statement) {
            if (!statement || statement->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                return {0, 1};
            if (const auto known = m_within.find(statement.get()); known != m_within.end())
                return known->second;
            Load most;
            ForEachChildBlock(statement, [&](std::vector<Stmt> &body) { most.Meet(Most(body)); });
            if (const auto *made = Made(statement); made && !Opened(statement)) {
                most.locals += made->size();
                most.registers += made->size() + kLoopState;
            }
            most.registers = std::max(most.registers, Needs(statement));
            m_within[statement.get()] = most;
            return most;
        }

      private:
        const ScopeMap &m_map;
        boost::unordered_flat_map<const Statement *, std::vector<uint32_t>> m_opens;
        boost::unordered_flat_map<const Statement *, Load> m_within;
    };

    const ScopeMap &m_map;
    Loads m_loads{m_map};
    // no block frees enough somewhere
    bool m_crowded = false;

    [[nodiscard]] size_t Opened(const Stmt &statement) const { return m_loads.Opened(statement); }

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

    // `hidden`: registers in use above that are no locals
    void Limit(std::vector<Stmt> &body, const size_t above, const size_t hidden) {
        const size_t count = body.size();
        if (Fits(above, hidden, m_loads.Most(body)))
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
                for (const uint32_t binding : *m_loads.Made(body[at])) {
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
                while (!Fits(open, hidden, m_loads.Within(body[at]))) {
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
                const auto *made = m_loads.Made(body[at]);
                const size_t own = made && !Opened(body[at]) ? made->size() : 0;
                ForEachChildBlock(body[at], [&](std::vector<Stmt> &inner) { Limit(inner, scope[at] + own, hidden + (own ? kLoopState : 0)); });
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
                m_loads.Add(binding);
            std::vector<size_t> parameters(m_map.Functions().size());
            for (const auto &binding : m_map.Bindings())
                parameters[binding.function] += !binding.declaration;
            for (uint32_t function = 0; function < parameters.size(); ++function) {
                const auto *node = m_map.Functions()[function].node;
                m_slots.assign(parameters[function], {});
                if (auto *body = !node ? &root : node->lpFunctionBody ? &node->lpFunctionBody->body : nullptr)
                    Walk(*body, 0);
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
        Loads m_loads{m_map};
        std::vector<Slot> m_slots;

        void Walk(std::vector<Stmt> &body, const size_t hidden) {
            const size_t outer = m_slots.size();
            // the registers some statement from each one on works in
            std::vector<size_t> later(body.size() + 1);
            for (size_t at = body.size(); at-- > 0;)
                later[at] = std::max(later[at + 1], m_loads.Within(body[at]).registers);
            for (size_t at = 0; at < body.size(); ++at) {
                auto &statement = body[at];
                const auto *made = m_loads.Made(statement);
                const bool stays = m_loads.Opened(statement) != 0;
                if (stays && (m_slots.size() >= kLimit || m_slots.size() + hidden + later[at] >= kRegisters) && made->size() == 1 &&
                    TakeOver(statement, made->front()))
                    continue;
                const size_t inside = m_slots.size();
                if (made)
                    for (const uint32_t binding : *made)
                        m_slots.push_back(MayChange(binding) && !StaysInPlace(statement) ? Slot{binding, statement, LastUse(binding)} : Slot{});
                if (statement && statement->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                    ForEachChildBlock(statement, [&](std::vector<Stmt> &inner) { Walk(inner, hidden + (made && !stays ? kLoopState : 0)); });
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

    class Spiller {
      public:
        explicit Spiller(std::vector<Stmt> &root) : m_map(root) {
            std::vector<size_t> owned(m_map.Functions().size()), parameters(m_map.Functions().size());
            for (uint32_t binding = 0; binding < m_map.Bindings().size(); ++binding) {
                m_loads.Add(binding);
                const auto &variable = m_map.Bindings()[binding];
                ++owned[variable.function];
                parameters[variable.function] += !variable.declaration;
            }
            for (uint32_t function = 0; function < owned.size(); ++function) {
                const auto *node = m_map.Functions()[function].node;
                auto *body = !node ? &root : node->lpFunctionBody ? &node->lpFunctionBody->body : nullptr;
                if (!body || owned[function] <= kRoomy)
                    continue;
                m_spilled.clear();
                m_open.assign(parameters[function], ScopeMap::kNone);
                Find(*body, 0);
                if (m_spilled.empty())
                    continue;
                const ScopeMap::Span whole{m_map.Functions()[function].begin, m_map.Functions()[function].end};
                m_table = "spilled";
                for (int number = 2; m_map.Spells(m_table, whole); ++number)
                    m_table = "spilled" + std::to_string(number);
                Respell(*body);
                auto table = Fission::MakeShared<VariableDeclarationNode>(Name(m_table), Fission::MakeShared<TableLiteralNode>());
                table->bConst = true;
                body->insert(body->begin(), std::move(table));
            }
        }

      private:
        ScopeMap m_map;
        Loads m_loads{m_map};
        std::vector<uint32_t> m_open;
        boost::unordered_flat_set<uint32_t> m_spilled;
        std::string m_table;
        // the map knows nodes by address: none it knows may go while others are made
        std::vector<Stmt> m_replaced;

        static std::shared_ptr<Expression> Name(const std::string &name) {
            return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name));
        }

        [[nodiscard]] bool MaySpill(const uint32_t binding) const {
            if (binding == ScopeMap::kNone)
                return false;
            const auto &variable = m_map.Bindings()[binding];
            return variable.kind == ScopeMap::BindingKind::Local && !variable.captured && !variable.uncertain && !variable.exported;
        }

        // what a statement needs and no other place gives is made room for by the variables named least
        void Find(const std::vector<Stmt> &body, const size_t hidden) {
            const size_t outer = m_open.size();
            for (const auto &statement : body) {
                const auto *made = m_loads.Made(statement);
                const bool stays = m_loads.Opened(statement) != 0;
                const size_t inside = m_open.size();
                if (made)
                    m_open.insert(m_open.end(), made->begin(), made->end());
                const size_t state = hidden + (made && !stays ? kLoopState : 0);
                const size_t used = m_open.size() + state + (statement ? Needs(statement) : 0);
                // the table takes one
                const size_t excess = std::max(used > kRegisters - 1 ? used - (kRegisters - 1) : 0, m_open.size() > kLimit ? m_open.size() - kLimit : 0);
                if (excess > 0)
                    MakeRoom(excess);
                if (statement && statement->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                    ForEachChildBlock(statement, [&](const std::vector<Stmt> &inner) { Find(inner, state); });
                if (!stays)
                    m_open.resize(std::min(inside, m_open.size()));
            }
            m_open.resize(std::min(outer, m_open.size()));
        }

        void MakeRoom(const size_t excess) {
            std::vector<uint32_t> may;
            std::ranges::copy_if(m_open, std::back_inserter(may), [&](const uint32_t binding) { return MaySpill(binding) && !m_spilled.contains(binding); });
            std::ranges::stable_sort(may, {}, [&](const uint32_t binding) { return m_map.Bindings()[binding].occurrences.size(); });
            may.resize(std::min(may.size(), excess));
            m_spilled.insert(may.begin(), may.end());
            // a place that is no register any more counts for nothing
            std::erase_if(m_open, [&](const uint32_t binding) { return m_spilled.contains(binding); });
        }

        [[nodiscard]] bool IsSpilled(const std::shared_ptr<Expression> &expression) const {
            const uint32_t binding = m_map.Of(expression);
            return binding != ScopeMap::kNone && m_spilled.contains(binding);
        }

        [[nodiscard]] std::shared_ptr<Expression> Field(const std::shared_ptr<Expression> &variable) const {
            return Fission::MakeShared<MemberExpressionNode>(Name(m_table), static_cast<const IdentifierExpressionNode &>(*variable).identifier->name);
        }

        void Respell(std::vector<Stmt> &body) {
            std::vector<Stmt> rebuilt;
            rebuilt.reserve(body.size());
            for (auto &statement : body) {
                if (const auto *made = m_loads.Made(statement);
                    made && std::ranges::any_of(*made, [&](uint32_t binding) { return m_spilled.contains(binding); })) {
                    std::vector<Stmt> declared;
                    m_replaced.push_back(statement);
                    const auto left = DeclareAhead(statement, declared);
                    for (auto &bare : declared) {
                        const auto &name = static_cast<const VariableDeclarationNode &>(*bare).identifier;
                        if (!IsSpilled(name))
                            rebuilt.push_back(std::move(bare));
                        else if (!left)
                            rebuilt.push_back(Fission::MakeShared<AssignmentStatementNode>(Field(name), Fission::MakeShared<NilLiteralNode>()));
                    }
                    if (!left)
                        continue;
                    // DeclareAhead names the variables anew
                    if (auto *store = NodeAs<AssignmentStatementNode>(left)) {
                        RespellNamed(store->left, *made);
                        for (auto &to : store->extraLeft)
                            RespellNamed(to, *made);
                    } else if (const auto *held = NodeAs<ExpressionStatementNode>(left)) {
                        if (auto *call = NodeAs<CallExpressionNode>(held->expression))
                            for (auto &to : call->rets)
                                RespellNamed(to, *made);
                        else if (auto *method = NodeAs<NameCallExpressionNode>(held->expression))
                            for (auto &to : method->rets)
                                RespellNamed(to, *made);
                    }
                    statement = left;
                }
                ForEachStatementExpression(statement, [&](std::shared_ptr<Expression> &slot) { RespellIn(slot); });
                if (const auto standing = AsExpression(statement))
                    ForEachSubExpression(standing, [&](auto &slot) { RespellIn(slot); });
                if (statement->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                    ForEachChildBlock(statement, [&](std::vector<Stmt> &inner) { Respell(inner); });
                rebuilt.push_back(std::move(statement));
            }
            body = std::move(rebuilt);
        }

        void Replace(std::shared_ptr<Expression> &slot) {
            m_replaced.push_back(slot);
            slot = Field(slot);
        }

        void RespellNamed(std::shared_ptr<Expression> &slot, const std::vector<uint32_t> &made) {
            const auto *name = NodeAs<IdentifierExpressionNode>(slot);
            if (name && std::ranges::any_of(made, [&](const uint32_t binding) {
                    return m_spilled.contains(binding) && m_map.Bindings()[binding].name == name->identifier->name;
                }))
                Replace(slot);
        }

        void RespellIn(std::shared_ptr<Expression> &root) {
            std::vector<std::shared_ptr<Expression> *> work{&root};
            while (!work.empty()) {
                auto &slot = *work.back();
                work.pop_back();
                if (!slot || slot->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                    continue;
                if (IsSpilled(slot))
                    Replace(slot);
                else
                    ForEachSubExpression(slot, [&](auto &part) { work.push_back(&part); });
            }
        }
    };
};
