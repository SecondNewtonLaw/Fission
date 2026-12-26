//
// Created by Dottik on 12/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/ScopedRewriter.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/Generator.hpp"

#include <algorithm>
#include <array>
#include <boost/unordered/unordered_flat_map.hpp>
#include <cmath>
#include <cstdint>
#include <format>
#include <functional>
#include <memory>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Folds the copies O2 leaves of a constant `for` it unrolled (at most 25 trips, loop variable never written, each copy's index folded
// into its constants) back into the loop.
class LoopReroller {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        t_truncated = false;
        m_root = &statements;
        m_counts = &m_functionCounts[&statements];
        CountReferences(statements, *m_counts, true);
        if (!t_truncated)
            WalkBlock(statements);
    }

  private:
    using Expr = std::shared_ptr<Expression>;
    using Stmt = std::shared_ptr<Statement>;
    using Slot = std::function<void(Expr &, bool declares)>;

    // Luau's FInt::LuauCompileLoopUnrollThreshold
    static constexpr size_t kMaxTrips = 25;
    static constexpr size_t kMaxBody = 32;
    static constexpr double kHole = 1.2345678901234567e300;

    // one statement, or a single-use local and the statement reading it, compared as that statement with the value in place
    struct Entry {
        size_t first, last;
        Expr *use = nullptr;
        size_t hash = 0;
        int32_t firstLine = -1, lastLine = -1;
    };

    // reads of each local name per function; a closure's reads count in its own function
    using Counts = std::unordered_map<std::string, size_t>;
    std::unordered_map<const void *, Counts> m_functionCounts;
    Counts *m_counts = nullptr;
    std::vector<Stmt> *m_root = nullptr;
    std::unordered_set<std::string> m_capturedNames;
    boost::unordered_flat_map<const void *, std::pair<std::shared_ptr<void>, size_t>> m_hashes;
    // the `break`s of the loop being folded into; any other leaves a loop around the copies
    std::unordered_set<const Statement *> m_exits;

    static Expr &Mutable(const Expr &slot) { return const_cast<Expr &>(slot); }

    // expressions nested deeper than this are not walked; a run that met one folds nothing
    static constexpr int kMaxDepth = 256;
    static inline thread_local int t_depth = 0;
    static inline thread_local bool t_truncated = false;
    struct Deeper {
        Deeper() { ++t_depth; }
        ~Deeper() { --t_depth; }
    };

    static bool IsNumber(const Expr &expression) {
        if (!expression || expression->nodeKind != ASTNodeKind::LiteralValue)
            return false;
        return !static_cast<LiteralNode *>(expression.get())->bIsTableLiteral && dynamic_cast<NumberLiteralNode *>(expression.get());
    }

    static Identifier *IdentifierOf(const Expr &expression) {
        if (!expression || expression->nodeKind != ASTNodeKind::IdentifierExpression)
            return nullptr;
        return static_cast<IdentifierExpressionNode *>(expression.get())->identifier.get();
    }

    // every expression slot under the statements, in evaluation order, outside closures; `declares` marks a slot that binds a local
    static inline thread_local bool t_intoClosures = false;
    struct IntoClosures {
        const bool outer = std::exchange(t_intoClosures, true);
        ~IntoClosures() { t_intoClosures = outer; }
    };
    static void WalkExpression(const Expr &slot, const Slot &visit) {
        if (!slot)
            return;
        const Deeper deeper;
        if (t_depth > kMaxDepth) {
            t_truncated = true;
            return;
        }
        visit(Mutable(slot), false);
        if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(slot);
            if (!t_intoClosures || !function->lpFunctionBody)
                return;
            for (int32_t index = 0; index <= function->argumentCount; ++index)
                if (const auto argument = function->argumentsNames.find(index);
                    argument != function->argumentsNames.end() && argument->second && argument->second->argumentName)
                    visit(argument->second->argumentName, true);
            for (const auto &statement : function->lpFunctionBody->body)
                WalkStatement(statement, visit);
            return;
        }
        const std::vector<Expr> *results = nullptr;
        if (const auto *call = NodeAs<CallExpressionNode>(slot); call && call->bIsLocalDeclaration)
            results = &call->rets;
        else if (const auto *method = NodeAs<NameCallExpressionNode>(slot); method && method->bIsLocalDeclaration)
            results = &method->rets;
        ForEachSubExpression(slot, [&](const Expr &child) {
            if (results && std::ranges::any_of(*results, [&](const Expr &result) { return &result == &child; }))
                visit(Mutable(child), true);
            else
                WalkExpression(child, visit);
        });
    }

    static void WalkStatement(const Stmt &statement, const Slot &visit) {
        if (!statement)
            return;
        const auto declare = [&](const Expr &slot) {
            if (slot)
                visit(Mutable(slot), true);
        };
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
            WalkExpression(declaration->value, visit);
            for (const auto &value : declaration->extraValues)
                WalkExpression(value, visit);
            declare(declaration->identifier);
            for (const auto &identifier : declaration->extraIdentifiers)
                declare(identifier);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto loop = std::static_pointer_cast<ForNumericNode>(statement);
            WalkExpression(loop->startVariable, visit);
            WalkExpression(loop->maxIncreased, visit);
            WalkExpression(loop->increaseBy, visit);
            declare(loop->loopVariable);
            break;
        }
        case ASTNodeKind::ForGeneral: {
            const auto loop = std::static_pointer_cast<ForGeneralNode>(statement);
            WalkExpression(loop->generator, visit);
            WalkExpression(loop->state, visit);
            WalkExpression(loop->index, visit);
            for (const auto &variable : loop->loopVariables)
                declare(variable);
            break;
        }
        default:
            ForEachStatementExpression(statement, [&](const Expr &expression) { WalkExpression(expression, visit); });
            if (const auto expression = AsExpression(statement); expression && statement->nodeKind != ASTNodeKind::CompoundAssignment)
                WalkExpression(expression, visit);
            break;
        }
        ForEachChildBlock(statement, [&](const std::vector<Stmt> &body) {
            for (const auto &nested : body)
                WalkStatement(nested, visit);
        });
    }

    void CountReferences(const std::vector<Stmt> &statements, Counts &counts, bool descend) {
        for (const auto &statement : statements)
            WalkStatement(statement, [&](Expr &slot, bool declares) {
                if (!declares)
                    if (const auto *identifier = IdentifierOf(slot); identifier && !identifier->bIsGlobal)
                        ++counts[identifier->name];
                if (descend && slot->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                    const auto function = std::static_pointer_cast<FunctionDeclarationNode>(slot);
                    m_capturedNames.insert(function->capturedNames.begin(), function->capturedNames.end());
                    if (function->lpFunctionBody)
                        CountReferences(function->lpFunctionBody->body, m_functionCounts[&function->lpFunctionBody->body], true);
                }
            });
    }

    // `body` with `if c then return x else R end` at its end opened to `if c then return x end R`, where R tests on the same line again; and
    // the first test opened
    static std::pair<std::vector<Stmt>, Stmt> Opened(const std::vector<Stmt> &body) {
        std::vector<Stmt> open;
        Stmt first;
        for (const auto *rest = &body;;) {
            const auto guard = rest->empty() ? nullptr : NodeCast<IfStatementNode>(rest->back());
            const bool opens = guard && guard->sourceLine >= 0 && guard->thenBranch && guard->elseBranch && !guard->thenBranch->body.empty() &&
                               NodeAs<ReturnStatementNode>(guard->thenBranch->body.back()) &&
                               std::ranges::any_of(guard->elseBranch->body, [&](const Stmt &later) {
                                   return NodeAs<IfStatementNode>(later) && later->sourceLine == guard->sourceLine;
                               });
            open.insert(open.end(), rest->begin(), rest->end() - opens);
            if (!opens)
                return {std::move(open), std::move(first)};
            const auto alone = Fission::MakeShared<IfStatementNode>(*guard);
            alone->elseBranch = nullptr;
            open.push_back(alone);
            first = first ? first : alone;
            rest = &guard->elseBranch->body;
        }
    }

    void WalkBlock(std::vector<Stmt> &body) {
        Fission::CheckDecompileDeadline();
        if (auto [open, first] = Opened(body); first) {
            Reroll(open);
            const bool whole = !std::ranges::contains(open, first);
            for (const auto &statement : whole ? std::vector<Stmt>{} : open)
                Count(statement, -1);
            for (const auto &statement : whole ? std::vector<Stmt>{} : body)
                Count(statement, 1);
            if (whole)
                body = std::move(open);
        }
        // a chain is folded whole before its inner suffixes are walked
        for (size_t at = 0; at < body.size(); ++at)
            if (auto loop = RerollGuardChain(body, at)) {
                const auto first = body.begin() + static_cast<std::ptrdiff_t>(loop->first), last = body.begin() + static_cast<std::ptrdiff_t>(at) + 1;
                for (auto copy = first; copy != last; ++copy)
                    Count(*copy, -1);
                *first = std::move(loop->second);
                Count(*first, 1);
                body.erase(first + 1, last);
                at = loop->first;
            }
        for (size_t at = 0; at < body.size(); ++at) {
            const auto statement = body[at];
            // an `elseif` chain behind an arm that leaves that is no chain any more follows the first test
            const auto test = NodeCast<IfStatementNode>(statement);
            const auto links = [&] { return test->elseBranch->body.size() == 1 && NodeAs<IfStatementNode>(test->elseBranch->body.front()); };
            const bool chain = test && test->thenBranch && test->elseBranch && !test->thenBranch->body.empty() && links() &&
                               (NodeAs<ReturnStatementNode>(test->thenBranch->body.back()) || NodeAs<BreakStatementNode>(test->thenBranch->body.back()));
            ForEachChildBlock(statement, [&](std::vector<Stmt> &nested) { WalkBlock(nested); });
            if (chain && !links()) {
                const auto rest = std::exchange(test->elseBranch, nullptr);
                body.insert(body.begin() + static_cast<std::ptrdiff_t>(at) + 1, rest->body.begin(), rest->body.end());
            }
            const Slot closures = [&](Expr &slot, bool) {
                if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                    if (const auto &function = std::static_pointer_cast<FunctionDeclarationNode>(slot)->lpFunctionBody) {
                        const auto saved = std::pair{m_counts, m_root};
                        m_root = &function->body;
                        m_counts = &m_functionCounts[&function->body];
                        WalkBlock(function->body);
                        std::tie(m_counts, m_root) = saved;
                    }
            };
            ForEachStatementExpression(statement, [&](const Expr &expression) { WalkExpression(expression, closures); });
            if (const auto expression = AsExpression(statement); expression && statement->nodeKind != ASTNodeKind::CompoundAssignment)
                WalkExpression(expression, closures);
        }
        if (body.size() >= 2)
            Reroll(body);
    }

    // a structural hash blind to number values and to the names of locals
    size_t HashExpression(const Expr &expression, bool memo) {
        if (!expression)
            return 0x9e37;
        const Deeper deeper;
        if (t_depth > kMaxDepth)
            return 0xdee9;
        if (memo)
            if (const auto found = m_hashes.find(expression.get()); found != m_hashes.end())
                return found->second.second;
        size_t hash = static_cast<size_t>(expression->nodeKind) * 0x100000001b3ULL;
        const auto mix = [&](size_t value) { hash = (hash ^ value) * 0x100000001b3ULL; };
        if (const auto *identifier = IdentifierOf(expression))
            mix(identifier->bIsGlobal ? std::hash<std::string>{}(identifier->name) : 0x10ca1);
        else if (expression->nodeKind == ASTNodeKind::LiteralValue && !IsNumber(expression)) {
            SourceGenerator generator;
            expression->Accept(&generator);
            mix(std::hash<std::string>{}(generator.buffer.str()));
        } else if (const auto binary = NodeCast<BinaryExpressionNode>(expression))
            mix(std::hash<std::string>{}(binary->op));
        else if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            mix(std::hash<std::string>{}(unary->op));
        else if (const auto member = NodeCast<MemberExpressionNode>(expression)) {
            SourceGenerator generator;
            if (member->key)
                member->key->Accept(&generator);
            mix(std::hash<std::string>{}(generator.buffer.str()));
        }
        ForEachSubExpression(expression, [&](const Expr &child) { mix(HashExpression(child, memo)); });
        if (memo)
            m_hashes.emplace(expression.get(), std::pair<std::shared_ptr<void>, size_t>{expression, hash});
        return hash;
    }

    size_t HashStatement(const Stmt &statement, bool memo) {
        if (!statement)
            return 0;
        if (memo)
            if (const auto found = m_hashes.find(statement.get()); found != m_hashes.end())
                return found->second.second;
        // `local x = f()` is a call with a result or a declaration, by the register the call ran in
        const auto *held = NodeAs<ExpressionStatementNode>(statement);
        const auto *call = held ? NodeAs<CallExpressionNode>(held->expression) : nullptr;
        const bool named = call && call->bIsLocalDeclaration && call->rets.size() == 1 && !call->bSpreadsVarArgs;
        size_t hash = static_cast<size_t>(named ? ASTNodeKind::VariableDeclaration : statement->nodeKind) * 0x9e3779b97f4a7c15ULL;
        const auto mix = [&](size_t value) { hash = (hash ^ value) * 0x100000001b3ULL; };
        if (named)
            mix(call->bConst);
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            mix(declaration->extraIdentifiers.size() * 31 + declaration->extraValues.size() * 7 + declaration->bConst);
        if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement))
            mix(std::hash<std::string>{}(compound->op));
        if (named || statement->nodeKind == ASTNodeKind::VariableDeclaration || statement->nodeKind == ASTNodeKind::ForNumeric ||
            statement->nodeKind == ASTNodeKind::ForGeneral) {
            WalkStatement(statement, [&](Expr &slot, bool declares) { mix(declares ? 0xdec1 : (slot->nodeKind == ASTNodeKind::LiteralValue && IsNumber(slot)) ? 0x4e : static_cast<size_t>(slot->nodeKind)); });
        } else {
            ForEachStatementExpression(statement, [&](const Expr &expression) { mix(HashExpression(expression, memo)); });
            if (const auto expression = AsExpression(statement); expression && statement->nodeKind != ASTNodeKind::CompoundAssignment)
                mix(HashExpression(expression, memo));
            ForEachChildBlock(statement, [&](const std::vector<Stmt> &body) {
                mix(body.size());
                for (const auto &nested : body)
                    mix(HashStatement(nested, memo));
            });
        }
        if (memo)
            m_hashes.emplace(statement.get(), std::pair<std::shared_ptr<void>, size_t>{statement, hash});
        return hash;
    }

    // a closure-free value whose only read is in the next statement's own expressions, with nothing but names and imports evaluated
    // ahead of that read: the statement with the value in place evaluates the same
    Expr *SingleUse(const Stmt &declarationStatement, const Stmt &reader) {
        const auto declaration = NodeCast<VariableDeclarationNode>(declarationStatement);
        if (!declaration || !declaration->value || (declaration->type && *declaration->type) || !declaration->extraIdentifiers.empty() ||
            !declaration->extraValues.empty() || declaration->bRetain || !reader) {
            return nullptr;
        }
        const auto *local = IdentifierOf(declaration->identifier);
        if (!local || local->bIsGlobal || m_capturedNames.contains(local->name) || (*m_counts)[local->name] != 1)
            return nullptr;
        Expr *use = nullptr;
        bool effects = false;
        // a global read ahead of the use would move past the value's calls
        bool calls = false;
        const std::function<void(const Expr &)> findCalls = [&](const Expr &slot) {
            if (!slot || calls)
                return;
            calls = slot->nodeKind == ASTNodeKind::CallExpression || slot->nodeKind == ASTNodeKind::MethodCallExpression ||
                    slot->nodeKind == ASTNodeKind::FunctionDeclarationNode;
            ForEachSubExpression(slot, findCalls);
        };
        findCalls(declaration->value);
        const std::function<void(const Expr &)> visit = [&](const Expr &slot) {
            if (!slot || use || effects)
                return;
            if (const auto *read = IdentifierOf(slot); read && !read->bIsGlobal && read->name == local->name) {
                use = &Mutable(slot);
                return;
            }
            switch (slot->nodeKind) {
            case ASTNodeKind::IdentifierExpression:
                if (calls && IdentifierOf(slot) && IdentifierOf(slot)->bIsGlobal)
                    effects = true;
                return;
            case ASTNodeKind::LiteralValue:
                if (static_cast<LiteralNode *>(slot.get())->bIsTableLiteral)
                    effects = true;
                return;
            case ASTNodeKind::MemberExpression: {
                const auto member = std::static_pointer_cast<MemberExpressionNode>(slot);
                const auto *base = IdentifierOf(member->table);
                if (calls || (!(base && base->bIsGlobal) && member->table && member->table->nodeKind != ASTNodeKind::MemberExpression))
                    effects = true;
                visit(member->table);
                return;
            }
            case ASTNodeKind::MethodCallExpression:
                visit(std::static_pointer_cast<NameCallExpressionNode>(slot)->calledOn);
                effects = true;
                return;
            case ASTNodeKind::FunctionDeclarationNode:
                effects = true;
                return;
            case ASTNodeKind::IfExpression:
                visit(std::static_pointer_cast<IfExpressionNode>(slot)->condition);
                effects = true;
                return;
            case ASTNodeKind::BinaryExpression:
                // the right of `and`/`or` runs only on the left's say
                if (const auto binary = std::static_pointer_cast<BinaryExpressionNode>(slot); binary->op == "and" || binary->op == "or") {
                    visit(binary->left);
                    effects = true;
                    return;
                }
                [[fallthrough]];
            default:
                ForEachSubExpression(slot, [&](const Expr &child) { visit(child); });
                if (!use)
                    effects = true;
                return;
            }
        };
        if (const auto reading = NodeCast<VariableDeclarationNode>(reader)) {
            visit(reading->value);
            for (const auto &value : reading->extraValues)
                visit(value);
        } else if (const auto assignment = NodeCast<AssignmentStatementNode>(reader);
            assignment && assignment->extraLeft.empty() && assignment->left && assignment->left->nodeKind != ASTNodeKind::IdentifierExpression) {
            ForEachSubExpression(assignment->left, [&](const Expr &child) { visit(child); });
            visit(assignment->right);
        } else if (reader->nodeKind == ASTNodeKind::ExpressionStatement || reader->nodeKind == ASTNodeKind::ReturnExpression ||
                   reader->nodeKind == ASTNodeKind::AssignmentStatement || reader->nodeKind == ASTNodeKind::CompoundAssignment ||
                   reader->nodeKind == ASTNodeKind::IfStatement) {
            ForEachStatementExpression(reader, [&](const Expr &expression) { visit(expression); });
        } else if (const auto expression = AsExpression(reader)) {
            visit(expression);
        }
        return use;
    }

    static int32_t LineOf(const Stmt &statement) { return statement ? statement->sourceLine : -1; }

    // entries for the statements from `from` on, appended
    void Entries(const std::vector<Stmt> &body, size_t from, std::vector<Entry> &entries) {
        for (size_t at = from; at < body.size(); ++at) {
            if (at + 1 < body.size())
                if (auto *use = SingleUse(body[at], body[at + 1])) {
                    const Expr original = *use;
                    *use = std::static_pointer_cast<VariableDeclarationNode>(body[at])->value;
                    entries.push_back({at, at + 1, use, HashStatement(body[at + 1], false), LineOf(body[at]), LineOf(body[at + 1])});
                    *use = original;
                    ++at;
                    continue;
                }
            entries.push_back({at, at, nullptr, HashStatement(body[at], true), LineOf(body[at]), LineOf(body[at])});
        }
    }

    struct Group {
        std::vector<Stmt> statements;
        std::vector<Expr *> uses;
        std::vector<Expr> values;
    };

    static Group GroupOf(const std::vector<Stmt> &body, const std::vector<Entry> &entries, size_t from, size_t count) {
        Group group;
        for (size_t at = from; at < from + count; ++at) {
            const auto &entry = entries[at];
            if (entry.use) {
                group.uses.push_back(entry.use);
                group.values.push_back(std::static_pointer_cast<VariableDeclarationNode>(body[entry.first])->value);
            }
            group.statements.push_back(body[entry.last]);
        }
        return group;
    }

    // places each folded local's value at its read for the duration of `work`
    template <typename Work> static void WithValuesInPlace(const Group &group, Work &&work) {
        std::vector<Expr> originals;
        for (size_t i = 0; i < group.uses.size(); ++i) {
            originals.push_back(*group.uses[i]);
            *group.uses[i] = group.values[i];
        }
        work();
        for (size_t i = 0; i < group.uses.size(); ++i)
            *group.uses[i] = originals[i];
    }

    struct Facts {
        std::vector<NumberLiteralNode *> numbers;
        std::vector<Identifier *> declared;
        std::vector<Identifier *> referenced;
        // the functions its closures run: copies of one body create the same ones
        std::vector<int64_t> protos;
        // a local read before the copy declares it reads the previous copy's
        bool readsAhead = false;
        bool rejected = false;
    };

    Facts FactsOf(const Group &group) const {
        Facts facts;
        std::unordered_set<std::string> bound, unbound;
        const std::function<void(const Stmt &, int)> scan = [&](const Stmt &statement, int loops) {
            if (!statement)
                return;
            if ((statement->nodeKind == ASTNodeKind::BreakStatement || statement->nodeKind == ASTNodeKind::ContinueStatement) && loops == 0 &&
                !m_exits.contains(statement.get()))
                facts.rejected = true;
            const auto visit = [&](Expr &slot, bool declares) {
                if (slot->nodeKind == ASTNodeKind::FunctionExpression || slot->nodeKind == ASTNodeKind::VarArgExpression)
                    facts.rejected = true;
                if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                    const auto function = std::static_pointer_cast<FunctionDeclarationNode>(slot);
                    facts.rejected |= function->protoId < 0 || function->bIsLocalDeclaration;
                    facts.protos.push_back(function->protoId);
                    const IntoClosures into;
                    WalkExpression(slot, [&](Expr &inner, bool declares) {
                        if (!declares && IsNumber(inner))
                            facts.numbers.push_back(static_cast<NumberLiteralNode *>(inner.get()));
                    });
                }
                if (auto *identifier = IdentifierOf(slot)) {
                    (declares ? facts.declared : facts.referenced).push_back(identifier);
                    if (declares)
                        bound.insert(identifier->name);
                    else if (!identifier->bIsGlobal && !bound.contains(identifier->name))
                        unbound.insert(identifier->name);
                }
                if (!declares && IsNumber(slot))
                    facts.numbers.push_back(static_cast<NumberLiteralNode *>(slot.get()));
            };
            switch (statement->nodeKind) {
            case ASTNodeKind::VariableDeclaration:
            case ASTNodeKind::ForNumeric:
            case ASTNodeKind::ForGeneral: {
                // a loop's own body is scanned below with the loop depth raised
                if (statement->nodeKind == ASTNodeKind::VariableDeclaration) {
                    WalkStatement(statement, visit);
                    return;
                }
                const auto loop = statement->nodeKind == ASTNodeKind::ForNumeric;
                if (loop) {
                    const auto numeric = std::static_pointer_cast<ForNumericNode>(statement);
                    WalkExpression(numeric->startVariable, visit);
                    WalkExpression(numeric->maxIncreased, visit);
                    WalkExpression(numeric->increaseBy, visit);
                    if (numeric->loopVariable)
                        visit(Mutable(numeric->loopVariable), true);
                } else {
                    const auto generic = std::static_pointer_cast<ForGeneralNode>(statement);
                    WalkExpression(generic->generator, visit);
                    WalkExpression(generic->state, visit);
                    WalkExpression(generic->index, visit);
                    for (const auto &variable : generic->loopVariables)
                        if (variable)
                            visit(Mutable(variable), true);
                }
                break;
            }
            default:
                ForEachStatementExpression(statement, [&](const Expr &expression) { WalkExpression(expression, visit); });
                if (const auto expression = AsExpression(statement); expression && statement->nodeKind != ASTNodeKind::CompoundAssignment)
                    WalkExpression(expression, visit);
                break;
            }
            const int depth = loops + (IsLoopStatement(statement) ? 1 : 0);
            ForEachChildBlock(statement, [&](const std::vector<Stmt> &body) {
                for (const auto &nested : body)
                    scan(nested, depth);
            });
        };
        t_truncated = false;
        WithValuesInPlace(group, [&] {
            for (const auto &statement : group.statements)
                scan(statement, 0);
        });
        facts.rejected |= t_truncated;
        for (const auto *identifier : facts.declared)
            facts.readsAhead |= unbound.contains(identifier->name);
        return facts;
    }

    // the group's text with numbers blanked, its own locals numbered in order and every other group's locals marked foreign
    static std::string Shape(const Group &group, const Facts &facts, const std::unordered_set<std::string> &foreign) {
        std::unordered_map<std::string, std::string> names;
        for (const auto *identifier : facts.declared)
            if (!names.contains(identifier->name))
                names.emplace(identifier->name, "\x01L" + std::to_string(names.size()));
        for (const auto &name : foreign)
            names.emplace(name, "\x01X");
        std::vector<std::pair<Identifier *, std::string>> renamed;
        std::unordered_set<Identifier *> seen;
        const auto rename = [&](Identifier *identifier) {
            if (!seen.insert(identifier).second)
                return;
            if (const auto found = names.find(identifier->name); found != names.end()) {
                renamed.emplace_back(identifier, identifier->name);
                identifier->name = found->second;
            }
        };
        for (auto *identifier : facts.declared)
            rename(identifier);
        for (auto *identifier : facts.referenced)
            if (!identifier->bIsGlobal)
                rename(identifier);
        std::vector<double> numbers;
        for (auto *number : facts.numbers) {
            numbers.push_back(number->value);
            number->value = kHole;
        }
        std::string text;
        WithValuesInPlace(group, [&] {
            for (const auto &statement : group.statements) {
                SourceGenerator generator;
                statement->Accept(&generator);
                text += generator.buffer.str();
                text += '\n';
            }
        });
        for (const int64_t proto : facts.protos)
            text += std::format("\x01P{}", proto);
        for (size_t i = facts.numbers.size(); i-- > 0;)
            facts.numbers[i]->value = numbers[i];
        for (auto it = renamed.rbegin(); it != renamed.rend(); ++it)
            it->first->name = it->second;
        return text;
    }

    // value = square * i * i + alpha * i + beta
    struct Term {
        double square, alpha, beta;
        bool operator==(const Term &) const = default;
    };
    struct Fit {
        double from, step;
        std::vector<std::optional<Term>> affine; // per number, or kept
    };

    static bool Integral(double value) { return Fission::IsFiniteDouble(value) && std::floor(value) == value && std::fabs(value) < 2147483648.0; }

    static std::optional<Fit> FitNumbers(const std::vector<std::vector<double>> &values) {
        const size_t trips = values.size(), count = values.front().size();
        std::vector<double> delta(count, 0), curve(count, 0);
        bool varies = false;
        for (size_t slot = 0; slot < count; ++slot) {
            delta[slot] = values[1][slot] - values[0][slot];
            // three copies fit any parabola; a fourth must confirm it
            if (trips >= 4)
                curve[slot] = values[2][slot] - 2 * values[1][slot] + values[0][slot];
            for (size_t trip = 0; trip < trips; ++trip) {
                const double value = values[trip][slot], at = static_cast<double>(trip);
                if (value == 0 && std::signbit(value))
                    return std::nullopt;
                if ((delta[slot] != 0 || curve[slot] != 0) &&
                    (!Integral(value) || value != values[0][slot] + at * delta[slot] + at * (at - 1) / 2 * curve[slot]))
                    return std::nullopt;
                if (delta[slot] == 0 && curve[slot] == 0 && value != values[0][slot])
                    return std::nullopt;
            }
            varies |= delta[slot] != 0 || curve[slot] != 0;
        }
        // the body does not read the loop variable; two copies could as well be two statements on one line
        if (!varies)
            return trips >= 3 ? std::optional{Fit{1, 1, std::vector<std::optional<Term>>(count)}} : std::nullopt;
        std::optional<Fit> best;
        int bestCost = 0;
        std::vector<std::pair<double, double>> counts;
        for (size_t anchor = 0; anchor < count; ++anchor)
            if (const std::pair counted{values[0][anchor], delta[anchor]};
                delta[anchor] != 0 && curve[anchor] == 0 && std::ranges::find(counts, counted) == counts.end())
                counts.push_back(counted);
        const bool counted = !counts.empty();
        if (!counted)
            counts.emplace_back(1, 1);
        for (const auto &[from, step] : counts) {
            Fit fit{from, step, {}};
            int cost = fit.step < 0 ? 1 : 0;
            bool fits = true;
            for (size_t slot = 0; slot < count && fits; ++slot) {
                if (delta[slot] == 0 && curve[slot] == 0) {
                    fit.affine.emplace_back();
                    continue;
                }
                // value(trip) = v0 + d * trip + c * trip (trip - 1) / 2 with trip = (i - from) / step
                const double c = curve[slot] / 2, d = delta[slot] - c, s = fit.step, f = fit.from;
                const double square = c / (s * s), alpha = d / s - 2 * c * f / (s * s), beta = values[0][slot] - d * f / s + c * f * f / (s * s);
                fits = Integral(square) && Integral(alpha) && Integral(beta) && square >= 0 && (counted || (alpha == 0 && beta == 0));
                cost += (square != 0) + (alpha != 1) + (beta != 0);
                fit.affine.emplace_back(Term{square, alpha, beta});
            }
            if (fits && (!best || cost < bestCost)) {
                best = std::move(fit);
                bestCost = cost;
            }
        }
        return best;
    }

    static Expr Number(double value) { return Fission::MakeShared<NumberLiteralNode>(value); }

    static Expr Polynomial(const std::shared_ptr<Identifier> &variable, const Term &term, bool zeroInRange) {
        if (term.square == 0)
            return Affine(variable, term.alpha, term.beta, zeroInRange);
        const auto index = [&] { return Expr(Fission::MakeShared<IdentifierExpressionNode>(variable)); };
        Expr value = Fission::MakeShared<BinaryExpressionNode>("*", index(), index());
        if (term.square != 1)
            value = Fission::MakeShared<BinaryExpressionNode>("*", value, Number(term.square));
        const auto add = [&](double amount, Expr magnitude) {
            if (amount != 0)
                value = Fission::MakeShared<BinaryExpressionNode>(amount > 0 ? "+" : "-", value, std::move(magnitude));
        };
        const double alpha = std::fabs(term.alpha);
        add(term.alpha, alpha == 1 ? index() : Expr(Fission::MakeShared<BinaryExpressionNode>("*", index(), Number(alpha))));
        add(term.beta, Number(std::fabs(term.beta)));
        return value;
    }

    static Expr Affine(const std::shared_ptr<Identifier> &variable, double alpha, double beta, bool zeroInRange) {
        const Expr index = Fission::MakeShared<IdentifierExpressionNode>(variable);
        // `-i` at zero is -0; `b - i` is +0 there like the folded constant
        if (alpha < 0 && (beta != 0 || zeroInRange)) {
            const Expr scaled = alpha == -1 ? index : Expr(Fission::MakeShared<BinaryExpressionNode>("*", index, Number(-alpha)));
            return Fission::MakeShared<BinaryExpressionNode>("-", Number(beta), scaled);
        }
        Expr value = alpha == 1    ? index
                     : alpha == -1 ? Expr(Fission::MakeShared<UnaryExpressionNode>("-", index))
                                   : Expr(Fission::MakeShared<BinaryExpressionNode>("*", index, Number(alpha)));
        if (beta > 0)
            value = Fission::MakeShared<BinaryExpressionNode>("+", value, Number(beta));
        else if (beta < 0)
            value = Fission::MakeShared<BinaryExpressionNode>("-", value, Number(-beta));
        return value;
    }

    static std::string FreshName(const std::vector<Facts> &facts, const std::vector<Stmt> &copy, const bool read = true) {
        std::unordered_set<std::string> taken;
        const IntoClosures into;
        for (const auto &statement : copy)
            WalkStatement(statement, [&](Expr &slot, bool) {
                if (const auto *identifier = IdentifierOf(slot))
                    taken.insert(identifier->name);
            });
        for (const auto &group : facts) {
            for (const auto *identifier : group.declared)
                taken.insert(identifier->name);
            for (const auto *identifier : group.referenced)
                taken.insert(identifier->name);
        }
        for (const char *name : {"_", "i", "j", "k", "index"})
            if (!taken.contains(name) && (!read || std::string_view{name} != "_"))
                return name;
        for (int suffix = 2;; ++suffix)
            if (const auto name = "i" + std::to_string(suffix); !taken.contains(name))
                return name;
    }

    // the copy as written with each number the fit varies replaced by its term in the loop variable
    static std::optional<std::vector<Stmt>> Instantiate(const std::vector<Stmt> &copy, const Facts &facts, const std::vector<std::optional<Term>> &affine,
                                                        const std::shared_ptr<Identifier> &variable, bool zeroInRange) {
        std::vector<NumberLiteralNode *> written;
        const IntoClosures into;
        for (const auto &statement : copy)
            WalkStatement(statement, [&](Expr &slot, bool declares) {
                if (!declares && IsNumber(slot))
                    written.push_back(static_cast<NumberLiteralNode *>(slot.get()));
            });
        std::vector<std::optional<Term>> byWritten(written.size());
        std::vector<bool> placed(written.size(), false);
        for (size_t slot = 0; slot < facts.numbers.size(); ++slot) {
            const auto found = std::ranges::find(written, facts.numbers[slot]);
            if (found == written.end())
                return std::nullopt;
            const auto at = static_cast<size_t>(found - written.begin());
            if (placed[at] && byWritten[at] != affine[slot])
                return std::nullopt;
            placed[at] = true;
            byWritten[at] = affine[slot];
        }
        if (!std::ranges::all_of(placed, [](bool done) { return done; }))
            return std::nullopt;
        std::vector<Stmt> instance;
        std::vector<Expr *> slots;
        for (const auto &statement : copy) {
            auto cloned = CloneStatement(statement);
            WalkStatement(cloned, [&](Expr &slot, bool declares) {
                if (!declares && IsNumber(slot))
                    slots.push_back(&slot);
                if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                    std::static_pointer_cast<FunctionDeclarationNode>(slot)->capturedNames.insert(variable->name);
            });
            instance.push_back(cloned);
        }
        if (slots.size() != written.size())
            return std::nullopt;
        for (size_t at = 0; at < slots.size(); ++at)
            if (byWritten[at])
                *slots[at] = Polynomial(variable, *byWritten[at], zeroInRange);
        return instance;
    }

    // `for i = a, b do if i % 2 == p then X else Y end end` unrolled: single-statement copies of two arms on lines of their own, alternating
    std::optional<std::pair<size_t, Stmt>> TryAlternating(const std::vector<Stmt> &body, const std::vector<Entry> &entries, size_t start) {
        if (start + 4 > entries.size())
            return std::nullopt;
        const auto &head = entries[start], &next = entries[start + 1];
        if (head.firstLine < 0 || next.firstLine < 0 || head.firstLine == next.firstLine || head.firstLine != head.lastLine || next.firstLine != next.lastLine)
            return std::nullopt;
        size_t trips = 2;
        while (start + trips < entries.size() && trips < kMaxTrips && SameCopy(entries[start + trips], entries[start + trips % 2]))
            ++trips;
        if (trips < 4)
            return std::nullopt;
        std::array<std::vector<Group>, 2> groups;
        std::array<std::vector<Facts>, 2> facts;
        std::array<std::vector<std::vector<double>>, 2> values;
        for (size_t trip = 0; trip < trips; ++trip) {
            const size_t arm = trip % 2;
            groups[arm].push_back(GroupOf(body, entries, start + trip, 1));
            facts[arm].push_back(FactsOf(groups[arm].back()));
            const auto &got = facts[arm].back();
            if (got.rejected || got.readsAhead || !got.declared.empty() || got.numbers.size() != facts[arm].front().numbers.size())
                return std::nullopt;
            values[arm].emplace_back();
            for (const auto *number : got.numbers)
                values[arm].back().push_back(number->value);
        }
        std::array<std::optional<Fit>, 2> fits;
        for (size_t arm = 0; arm < 2; ++arm) {
            const auto shape = Shape(groups[arm].front(), facts[arm].front(), {});
            for (size_t at = 1; at < groups[arm].size(); ++at)
                if (Shape(groups[arm][at], facts[arm][at], {}) != shape)
                    return std::nullopt;
            if (!(fits[arm] = FitNumbers(values[arm])))
                return std::nullopt;
        }
        // each arm counts by two of the loop's steps of one
        const double step = fits[0]->step / 2;
        if (std::fabs(step) != 1 || fits[1]->step != fits[0]->step || fits[1]->from != fits[0]->from + step)
            return std::nullopt;
        const double from = fits[0]->from, to = from + static_cast<double>(trips - 1) * step;
        const bool zeroInRange = (from <= 0 && to >= 0) || (from >= 0 && to <= 0);
        std::vector<Stmt> scope;
        for (size_t trip = 0; trip < trips; ++trip)
            scope.insert(scope.end(), body.begin() + static_cast<std::ptrdiff_t>(entries[start + trip].first),
                         body.begin() + static_cast<std::ptrdiff_t>(entries[start + trip].last) + 1);
        std::vector<Facts> all(facts[0]);
        all.insert(all.end(), facts[1].begin(), facts[1].end());
        const auto variable = Fission::MakeShared<Identifier>(FreshName(all, scope));
        std::array<std::vector<Stmt>, 2> arms;
        for (size_t arm = 0; arm < 2; ++arm) {
            const auto &entry = entries[start + arm];
            const std::vector<Stmt> copy(body.begin() + static_cast<std::ptrdiff_t>(entry.first), body.begin() + static_cast<std::ptrdiff_t>(entry.last) + 1);
            auto instance = Instantiate(copy, facts[arm].front(), fits[arm]->affine, variable, zeroInRange);
            if (!instance)
                return std::nullopt;
            arms[arm] = std::move(*instance);
        }
        // the source's `then` arm is the one written first
        const size_t then = head.firstLine < next.firstLine ? 0 : 1;
        const double parity = std::fmod(std::fmod(from + static_cast<double>(then) * step, 2) + 2, 2);
        const auto test = Fission::MakeShared<IfStatementNode>();
        test->condition = Fission::MakeShared<BinaryExpressionNode>(
            "==", Fission::MakeShared<BinaryExpressionNode>("%", Fission::MakeShared<IdentifierExpressionNode>(variable), Number(2)), Number(parity)
        );
        test->thenBranch = Fission::MakeShared<BlockStatementNode>();
        test->thenBranch->body = std::move(arms[then]);
        test->elseBranch = Fission::MakeShared<BlockStatementNode>();
        test->elseBranch->body = std::move(arms[1 - then]);
        auto loopBody = Fission::MakeShared<BlockStatementNode>();
        loopBody->body.push_back(test);
        auto loop = Fission::MakeShared<ForNumericNode>(Fission::MakeShared<IdentifierExpressionNode>(variable), Number(from), Number(step), Number(to), loopBody);
        return std::pair{entries[start + trips - 1].last + 1 - head.first, Stmt(loop)};
    }

    // whether the statements from `from` on read none of the names before they declare it again
    static bool Redeclared(const std::vector<Stmt> &body, size_t from, std::unordered_set<std::string> names) {
        bool read = false;
        for (; from < body.size() && !names.empty() && !read; ++from) {
            WalkStatement(body[from], [&](Expr &slot, bool declares) {
                if (const auto *identifier = IdentifierOf(slot); identifier && !declares && !identifier->bIsGlobal)
                    read = read || names.contains(identifier->name);
            });
            Fission::ForEachDeclaredName(body[from], [&](const std::string &name) { names.erase(name); });
        }
        return !read;
    }

    // folds `trips` copies of `width` entries starting at `start`; returns the statements consumed
    std::optional<std::pair<size_t, Stmt>> TryReroll(const std::vector<Stmt> &body, const std::vector<Entry> &entries, size_t start, size_t width,
                                                     size_t trips) {
        std::vector<Group> groups;
        std::vector<Facts> facts;
        for (size_t trip = 0; trip < trips; ++trip) {
            groups.push_back(GroupOf(body, entries, start + trip * width, width));
            facts.push_back(FactsOf(groups.back()));
            if (facts.back().rejected || facts.back().readsAhead || facts.back().numbers.size() != facts.front().numbers.size())
                return std::nullopt;
        }
        // no local of a copy is read outside it
        std::unordered_set<std::string> declared;
        for (const auto &group : facts)
            for (const auto *identifier : group.declared)
                declared.insert(identifier->name);
        Counts inside;
        for (const auto &group : facts)
            for (const auto *identifier : group.referenced)
                ++inside[identifier->name];
        std::unordered_set<std::string> shared;
        for (const auto &name : declared) {
            if (m_capturedNames.contains(name))
                return std::nullopt;
            if (inside[name] != (*m_counts)[name])
                shared.insert(name);
        }
        if (!Redeclared(body, entries[start + trips * width - 1].last + 1, std::move(shared)))
            return std::nullopt;
        // two copies of a body that only declares locals nothing reads are rather two locals
        if (trips == 2 &&
            std::ranges::all_of(groups.front().statements, [](const auto &statement) { return statement->nodeKind == ASTNodeKind::VariableDeclaration; }))
            return std::nullopt;
        const auto shape = Shape(groups.front(), facts.front(), declared);
        for (size_t trip = 1; trip < trips; ++trip)
            if (Shape(groups[trip], facts[trip], declared) != shape)
                return std::nullopt;

        std::vector<std::vector<double>> values;
        for (const auto &group : facts) {
            values.emplace_back();
            for (const auto *number : group.numbers)
                values.back().push_back(number->value);
        }
        const auto fit = FitNumbers(values);
        // any two numbers make a progression; two copies vouch for a loop only when they count by one and no number needs both a factor and an offset
        if (!fit || (trips == 2 && (std::fabs(fit->step) != 1 ||
                                    std::ranges::any_of(fit->affine, [](const auto &term) { return term && std::fabs(term->alpha) != 1 && term->beta != 0; }))))
            return std::nullopt;

        const size_t first = entries[start].first;
        const std::vector<Stmt> copy(body.begin() + static_cast<std::ptrdiff_t>(first),
                                     body.begin() + static_cast<std::ptrdiff_t>(entries[start + width - 1].last) + 1);
        const bool read = std::ranges::any_of(fit->affine, [](const auto &term) { return term.has_value(); });
        const auto variable = Fission::MakeShared<Identifier>(FreshName(facts, copy, read));
        const double to = fit->from + static_cast<double>(trips - 1) * fit->step;
        const bool zeroInRange = (fit->from <= 0 && to >= 0) || (fit->from >= 0 && to <= 0);
        auto loopBody = Fission::MakeShared<BlockStatementNode>();
        if (auto instance = Instantiate(copy, facts.front(), fit->affine, variable, zeroInRange))
            loopBody->body = std::move(*instance);
        else
            return std::nullopt;
        // an unrolled nest leaves the inner loop's copies inside each outer copy
        if (loopBody->body.size() >= 2)
            Reroll(loopBody->body);

        auto loop = Fission::MakeShared<ForNumericNode>(Fission::MakeShared<IdentifierExpressionNode>(variable), Number(fit->from), Number(fit->step),
                                                        Number(to), loopBody);
        const size_t consumed = entries[start + trips * width - 1].last + 1 - first;
        return std::pair{consumed, Stmt(loop)};
    }

    static Expr Inverted(const Expr &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && (unary->op == "not" || unary->op == "not "))
            return unary->operand;
        if (const auto binary = NodeCast<BinaryExpressionNode>(condition); binary && (binary->op == "==" || binary->op == "~="))
            return Fission::MakeShared<BinaryExpressionNode>(binary->op == "==" ? "~=" : "==", binary->left, binary->right);
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    // The loop that `body[at]`, with the statements ahead of it from the index returned on, is the unrolled copies of. In each copy a test
    // leaves the loop and holds all that runs on: `for i = a, b do P(i); if c(i) then A(i); break end; R(i) end` is
    // `P(a); if c(a) then A(a) else R(a); P(a + 1); if c(a + 1) then ... end end`, with the test turned round where there is no `A`.
    std::optional<std::pair<size_t, Stmt>> RerollGuardChain(const std::vector<Stmt> &body, size_t at) {
        std::vector<std::shared_ptr<IfStatementNode>> guards;
        std::vector<const std::vector<Stmt> *> rests;
        const auto holds = [](const std::shared_ptr<BlockStatementNode> &arm) { return arm && !arm->body.empty(); };
        auto guard = NodeCast<IfStatementNode>(body[at]);
        const bool acts = guard && holds(guard->thenBranch) && holds(guard->elseBranch);
        static const std::vector<Stmt> none;
        while (guard && guard->thenBranch && guards.size() <= kMaxTrips) {
            if (acts ? guard->thenBranch->body.empty() : holds(guard->elseBranch))
                break;
            const auto &rest = !acts ? guard->thenBranch->body : guard->elseBranch ? guard->elseBranch->body : none;
            guards.push_back(guard);
            rests.push_back(&rest);
            guard = rest.empty() ? nullptr : NodeCast<IfStatementNode>(rest.back());
        }
        // without a line only a long run is a loop, and one of `elseif`s none
        if (guards.size() < 2 || guards.size() > kMaxTrips || (LineOf(guards.front()) < 0 && (acts || guards.size() < 3)))
            return std::nullopt;
        // the last test found can stand in the last copy
        for (size_t trips = guards.size(); trips >= 2 && trips + 1 >= guards.size(); --trips) {
            const size_t behind = rests[trips - 1]->size(), between = rests.front()->size() - 1;
            if (between < behind || between - behind > at)
                continue;
            const size_t ahead = between - behind;
            if (!std::all_of(rests.begin(), rests.begin() + static_cast<std::ptrdiff_t>(trips) - 1, [&](const auto *rest) {
                    return rest->size() == between + 1;
                }))
                continue;
            std::vector<Stmt> flat(body.begin() + static_cast<std::ptrdiff_t>(at - ahead), body.begin() + static_cast<std::ptrdiff_t>(at));
            std::unordered_set<const Statement *> exits;
            for (size_t trip = 0; trip < trips; ++trip) {
                const auto exit = Fission::MakeShared<IfStatementNode>();
                exit->condition = acts ? guards[trip]->condition : Inverted(guards[trip]->condition);
                exit->thenBranch = Fission::MakeShared<BlockStatementNode>();
                if (acts)
                    exit->thenBranch->body = guards[trip]->thenBranch->body;
                exit->thenBranch->body.push_back(Fission::MakeShared<BreakStatementNode>());
                exits.insert(exit->thenBranch->body.back().get());
                exit->sourceLine = guards[trip]->sourceLine;
                flat.push_back(exit);
                flat.insert(flat.end(), rests[trip]->begin(), rests[trip]->begin() + static_cast<std::ptrdiff_t>(trip + 1 < trips ? between : behind));
            }
            std::vector<Entry> entries;
            Entries(flat, 0, entries);
            if (flat.size() % trips != 0 || entries.size() % trips != 0)
                continue;
            const size_t width = entries.size() / trips;
            bool alike = true;
            for (size_t entry = width; entry < entries.size() && alike; ++entry)
                alike = SameCopy(entries[entry], entries[entry % width]) &&
                        entries[entry].first == entries[entry % width].first + (entry / width) * (flat.size() / trips);
            if (!alike)
                continue;
            m_exits = std::move(exits);
            const auto rerolled = TryReroll(flat, entries, 0, width, trips);
            m_exits.clear();
            if (rerolled && rerolled->first == flat.size())
                return std::pair{at - ahead, rerolled->second};
        }
        return std::nullopt;
    }

    // copies of one unrolled body share its lines; hand-written repeats sit on lines of their own
    static bool SameCopy(const Entry &copy, const Entry &original) {
        return copy.hash == original.hash && copy.firstLine == original.firstLine && copy.lastLine == original.lastLine;
    }

    void Reroll(std::vector<Stmt> &body) {
        std::vector<Entry> entries;
        Entries(body, 0, entries);
        for (size_t start = 0; start + 1 < entries.size(); ++start) {
            Fission::CheckDecompileDeadline();
            size_t skipTo = start, failed = start;
            bool folded = false;
            for (size_t width = 1; width <= kMaxBody && start + 2 * width <= entries.size(); ++width) {
                size_t trips = 1;
                while (start + (trips + 1) * width <= entries.size()) {
                    bool same = true;
                    for (size_t offset = 0; offset < width && same; ++offset)
                        same = SameCopy(entries[start + trips * width + offset], entries[start + offset]);
                    if (!same)
                        break;
                    ++trips;
                }
                // a longer run is not one loop the compiler unrolled, nor is any part of it
                if (trips > kMaxTrips) {
                    skipTo = start + trips * width - 1;
                    break;
                }
                if (trips < 2)
                    continue;
                // a straight body's statements come in line order; one stepping back is another arm of a branch
                int32_t line = -1;
                const bool ordered = std::ranges::all_of(std::span(entries).subspan(start, width), [&](const Entry &entry) {
                    return (entry.firstLine < 0 || entry.firstLine >= line) && (line = std::max({line, entry.firstLine, entry.lastLine}), true);
                });
                // without a line nothing tells the copies from repeats
                if (!ordered || line < 0)
                    continue;
                // a run of copies no fit folds is one loop's; folding a tail of it would invent another
                failed = std::max(failed, start + trips * width - 1);
                if (const auto rerolled = TryReroll(body, entries, start, width, trips)) {
                    const size_t first = entries[start].first;
                    for (size_t at = first; at < first + rerolled->first; ++at)
                        Count(body[at], -1);
                    body.erase(body.begin() + static_cast<std::ptrdiff_t>(first), body.begin() + static_cast<std::ptrdiff_t>(first + rerolled->first));
                    body.insert(body.begin() + static_cast<std::ptrdiff_t>(first), rerolled->second);
                    Count(rerolled->second, 1);
                    entries.resize(start);
                    Entries(body, first, entries);
                    folded = true;
                    break;
                }
            }
            if (!folded)
                if (const auto rerolled = TryAlternating(body, entries, start)) {
                    const size_t first = entries[start].first;
                    for (size_t at = first; at < first + rerolled->first; ++at)
                        Count(body[at], -1);
                    body.erase(body.begin() + static_cast<std::ptrdiff_t>(first), body.begin() + static_cast<std::ptrdiff_t>(first + rerolled->first));
                    body.insert(body.begin() + static_cast<std::ptrdiff_t>(first), rerolled->second);
                    Count(rerolled->second, 1);
                    entries.resize(start);
                    Entries(body, first, entries);
                    folded = true;
                }
            start = std::max({start, skipTo, folded ? start : failed});
        }
    }

    // adds `sign` for each read of a local in the statement, the function's own reads only
    void Count(const Stmt &statement, int sign) {
        WalkStatement(statement, [&](Expr &slot, bool declares) {
            if (!declares)
                if (const auto *identifier = IdentifierOf(slot); identifier && !identifier->bIsGlobal)
                    (*m_counts)[identifier->name] += static_cast<size_t>(sign);
        });
    }
};
