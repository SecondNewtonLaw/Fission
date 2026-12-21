//
// Created by Dottik on 9/12/2026.
//

// Drops the arms of tests whose outcome is fixed by literals and by locals that hold a literal and are never written
// again. Only operators on numbers, strings, booleans and nil are evaluated: none of them runs a metamethod or reads
// the environment, so calls and globals (which a caller can swap out) never decide a test.

#pragma once
#include "FloatingPointClassify.hpp"
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ConstLocalMarker.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SourceGenerator/Generator.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <bit>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <charconv>
#include <cmath>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>


class DeadArmPruner {
  public:
    // `deep` runs junk out through tables, loops and stores: for a flattened program, whose dead code is the obfuscator's
    // without `decide` no condition is evaluated: arms the compiler kept stay, only the loop and branch shapes are tidied
    explicit DeadArmPruner(const bool deep = true, const bool decide = true) : m_deep(deep), m_decide(decide) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        Pin(statements);
        ConstLocalMarker marker;
        for (bool *flag : marker.UnwrittenFlags(statements))
            m_unwritten.insert(flag);
        for (bool *flag : marker.NumericFlags())
            m_numeric.insert(flag);
        m_captured = marker.CapturedFlags();
        for (bool *flag : marker.SealedFlags())
            m_sealed.insert(flag);
        if (marker.HasClassDeclaration())
            CollectClasses(statements);
        m_scopes.emplace_back();
        WalkBlock(statements);
        PopScope();
    }

  private:
    bool m_deep = true;
    bool m_decide = true;
    // the flag sets key declarations by address: a pruned node's memory must not come back as a fresh copy's
    std::vector<std::shared_ptr<Statement>> m_pinned;
    // statements each function body held before pruning
    std::unordered_map<const FunctionDeclarationNode *, size_t> m_bodySizes;
    // constructors nothing read before pruning: a compiler that folds the reads of a table's constant fields keeps the table
    boost::unordered_flat_set<const Statement *> m_unreadTables;

    void Pin(const std::vector<std::shared_ptr<Statement>> &body) {
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
            if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody) {
                m_bodySizes.emplace(function.get(), std::ranges::count_if(function->lpFunctionBody->body, [](const std::shared_ptr<Statement> &statement) {
                                        return statement && statement->nodeKind != ASTNodeKind::Comment;
                                    }));
                Pin(function->lpFunctionBody->body);
            }
            ForEachSubExpression(expression, visit);
        };
        for (const auto &statement : body) {
            if (!statement)
                continue;
            m_pinned.push_back(statement);
            ForEachStatementExpression(statement, visit);
            if (const auto expression = AsExpression(statement))
                visit(expression);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { Pin(nested); });
        }
        if (std::ranges::none_of(body, [](const std::shared_ptr<Statement> &statement) {
                const auto declaration = NodeCast<VariableDeclarationNode>(statement);
                return declaration && AsLiteral<TableLiteralNode>(declaration->value);
            }))
            return;
        DeclarationHoister::NameSet later;
        for (auto it = body.rbegin(); it != body.rend(); ++it) {
            if (!*it)
                continue;
            const auto declaration = NodeCast<VariableDeclarationNode>(*it);
            if (declaration && AsLiteral<TableLiteralNode>(declaration->value) && NameOf(declaration->identifier) && !later.contains(*NameOf(declaration->identifier)))
                m_unreadTables.insert(it->get());
            const auto names = DeclarationHoister::MentionedNames(*it);
            if (!names)
                return;
            later.insert(names->begin(), names->end());
        }
    }

    static bool ReadsVarArgs(const std::shared_ptr<Expression> &expression) {
        bool found = expression && expression->nodeKind == ASTNodeKind::VarArgExpression;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || ReadsVarArgs(child); });
        return found;
    }

    // a constant, or a constructor of constants: building it runs nothing
    bool Inert(const std::shared_ptr<Expression> &expression) const {
        if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
            bool inert = true;
            ForEachSubExpression(table, [&](const std::shared_ptr<Expression> &entry) {
                const auto pair = NodeCast<BinaryExpressionNode>(entry);
                if (!pair || pair->op != "=") {
                    inert = inert && Inert(entry);
                    return;
                }
                const auto member = NodeCast<MemberExpressionNode>(pair->left);
                const bool key = (entry->nodeKind == ASTNodeKind::BinaryExpression && NameOf(pair->left)) || (member && !member->table && Inert(member->key)) ||
                                 Inert(pair->left);
                inert = inert && key && Inert(pair->right);
            });
            return inert;
        }
        return Evaluate(expression).has_value();
    }

    // `(function(...) return e end)()` whose pruned body has only dead constants left: the call evaluates `e` right there
    std::shared_ptr<Expression> Outlined(const std::shared_ptr<Expression> &expression, const bool bound) const {
        const auto call = NodeCast<CallExpressionNode>(expression);
        if (!m_deep || !call || call->nodeKind != ASTNodeKind::CallExpression || !call->arguments.empty() || call->rets.empty() != !bound)
            return nullptr;
        const auto function = NodeCast<FunctionDeclarationNode>(call->callee);
        if (!function || function->nodeKind != ASTNodeKind::FunctionDeclarationNode || function->argumentCount != 0 || !function->lpFunctionBody)
            return nullptr;
        // locals the body builds and fills with constants, which nothing returned reads
        std::vector<std::string> junk;
        std::shared_ptr<ReturnStatementNode> ret;
        for (const auto &statement : function->lpFunctionBody->body) {
            if (!statement || statement->nodeKind == ASTNodeKind::Comment)
                continue;
            if (ret)
                return nullptr;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                const auto *name = NameOf(declaration->identifier);
                if (!name || (declaration->value && !Inert(declaration->value)))
                    return nullptr;
                junk.push_back(*name);
                continue;
            }
            if (const auto store = NodeCast<AssignmentStatementNode>(statement)) {
                std::shared_ptr<Expression> base, key;
                if (!Access(store->left, base, key) || !NameOf(base) || !std::ranges::contains(junk, *NameOf(base)) || !Inert(key) || !Inert(store->right))
                    return nullptr;
                continue;
            }
            if (!(ret = NodeCast<ReturnStatementNode>(statement)))
                return nullptr;
        }
        // a closure that was only ever `return { ... }` is a bundled module, not the obfuscator's wrapper
        const auto before = m_bodySizes.find(function.get());
        if ((junk.empty() && before != m_bodySizes.end() && before->second <= 1 && ret && ret->returnValues.size() == 1 &&
             NodeCast<TableLiteralNode>(ret->returnValues.front())) ||
            !ret || ret->returnValues.size() != 1 || Multiple(ret->returnValues.front()) || ReadsVarArgs(ret->returnValues.front()) ||
            std::ranges::any_of(junk, [&](const std::string &name) { return DeclarationHoister::Mentions(ret, name); }))
            return nullptr;
        return ret->returnValues.front();
    }

    using Constant = std::variant<std::monostate, bool, double, std::string>;
    struct Binding {
        // the literal it holds, when it is a known constant
        std::optional<Constant> value;
        // nothing writes it after its declaration
        bool fixed = false;
        // what a test inside a guarded arm already established about it
        std::optional<bool> truthy;
        // every value it ever holds is a number
        bool number = false;
        // a local no nested function mentions: only the statements of its own function write it
        bool open = false;
        // the constructor it holds, when only field reads ever touch it
        std::shared_ptr<TableLiteralNode> table = nullptr;
        // the range a numeric `for`'s control local stays within, when its body never writes it
        std::optional<double> low = std::nullopt, high = std::nullopt;
        // the local class it names, when that class is declared once and its name never written
        const ClassDeclarationNode *cls = nullptr;
    };
    std::vector<std::unordered_map<std::string, Binding>> m_scopes;
    // the scopes binding each name, innermost last: a lookup stays flat however deep the nesting
    std::unordered_map<std::string, std::vector<size_t>> m_depths;

    Binding &Declare(const std::string &name, Binding binding) {
        auto [it, inserted] = m_scopes.back().insert_or_assign(name, std::move(binding));
        if (inserted)
            m_depths[name].push_back(m_scopes.size() - 1);
        return it->second;
    }

    void PopScope() {
        for (const auto &[name, _] : m_scopes.back())
            if (const auto depths = m_depths.find(name); depths != m_depths.end() && !depths->second.empty())
                depths->second.pop_back();
        m_scopes.pop_back();
    }
    boost::unordered_flat_set<const bool *> m_unwritten;
    boost::unordered_flat_set<const bool *> m_numeric;
    boost::unordered_flat_set<bool *> m_captured;
    boost::unordered_flat_set<bool *> m_sealed;

    // a field of a constructor no store reaches: a fresh table has no metatable, so a key it lacks reads nil
    std::optional<Constant> Field(const TableLiteralNode &table, const Constant &key) const {
        // the entries were evaluated where the table was built
        const auto *straight = std::exchange(m_straight, nullptr);
        auto *env = std::exchange(m_env, nullptr);
        std::optional<Constant> found = Constant{std::monostate{}};
        double position = 0;
        int matches = 0;
        for (const auto &entry : table.expressions) {
            if (!entry) {
                found.reset();
                break;
            }
            std::optional<Constant> entryKey;
            std::shared_ptr<Expression> value;
            const auto pair = entry->nodeKind == ASTNodeKind::BinaryExpression || entry->nodeKind == ASTNodeKind::TableBinaryExpression
                                  ? std::static_pointer_cast<BinaryExpressionNode>(entry)
                                  : nullptr;
            if (pair && pair->op == "=") {
                value = pair->right;
                if (const auto id = pair->left && pair->left->nodeKind == ASTNodeKind::IdentifierExpression
                                        ? std::static_pointer_cast<IdentifierExpressionNode>(pair->left)
                                        : nullptr;
                    id && id->identifier && entry->nodeKind == ASTNodeKind::BinaryExpression)
                    entryKey = Constant{id->identifier->name};
                else if (const auto member = NodeCast<MemberExpressionNode>(pair->left); member && !member->table)
                    entryKey = Evaluate(member->key);
                else
                    entryKey = Evaluate(pair->left);
            } else {
                if (Multiple(entry)) {
                    found.reset();
                    break;
                }
                entryKey = Constant{++position};
                value = entry;
            }
            if (!entryKey) {
                found.reset();
                break;
            }
            // a key given twice depends on which store the constructor makes last
            if (*entryKey == key && ++matches > 1) {
                found.reset();
                break;
            }
            if (*entryKey == key)
                found = Evaluate(value);
        }
        m_straight = straight;
        m_env = env;
        return found;
    }
    // the statements already run in the block a test sits in, while that test is decided
    using Statements = std::span<const std::shared_ptr<Statement>>;
    mutable const Statements *m_straight = nullptr;
    // an arm entered without running code, and the statements its enclosing block ran before the test; a loop's body
    // sees them only for a local the loop never writes
    struct Enclosing {
        const std::vector<std::shared_ptr<Statement>> *arm;
        Statements straight;
        const std::vector<std::shared_ptr<Statement>> *body;
        std::shared_ptr<const boost::unordered_flat_set<std::string>> loopWrites = nullptr;
    };
    mutable std::vector<Enclosing> m_enclosing;
    mutable const std::vector<std::shared_ptr<Statement>> *m_walking = nullptr;
    // locals written by the loop whose condition is being tested: a loop test sees their value change between passes
    mutable const boost::unordered_flat_set<std::string> *m_testWrites = nullptr;
    // locals an enclosing loop writes, which have no constant value across the outer scan's combined statements
    mutable const boost::unordered_flat_set<std::string> *m_carriedWrites = nullptr;
    struct ScopedTestWrites {
        const boost::unordered_flat_set<std::string> *&slot;
        const boost::unordered_flat_set<std::string> *saved;
        ScopedTestWrites(const boost::unordered_flat_set<std::string> *&slot, const boost::unordered_flat_set<std::string> *writes) : slot(slot), saved(slot) {
            slot = writes;
        }
        ~ScopedTestWrites() { slot = saved; }
    };
    struct EnterArm {
        std::vector<Enclosing> &enclosing;
        EnterArm(std::vector<Enclosing> &stack, Enclosing entry) : enclosing(stack) { enclosing.push_back(entry); }
        ~EnterArm() { enclosing.pop_back(); }
    };

    // a local declared in this block holds what its last plain write stored, while no closure could write it since
    std::optional<Constant> Current(const std::string &name) const {
        if (auto forward = Forward(*m_straight, name))
            return forward;
        if (m_deep && m_walking && !m_enclosing.empty() && m_enclosing.back().arm == m_walking &&
            !(m_testWrites && m_testWrites->contains(name))) {
            const auto enclosing = m_enclosing.back();
            bool writes = false;
            for (auto it = m_straight->rbegin(); it != m_straight->rend() && !writes; ++it) {
                const auto declaration = NodeCast<VariableDeclarationNode>(*it);
                const auto write = NodeCast<AssignmentStatementNode>(*it);
                writes = (declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name) ||
                         (write && NameOf(write->left) && *NameOf(write->left) == name);
            }
            if (writes || !enclosing.loopWrites || !enclosing.loopWrites->contains(name)) {
                std::vector<std::shared_ptr<Statement>> combined(enclosing.straight.begin(), enclosing.straight.end());
                combined.insert(combined.end(), m_straight->begin(), m_straight->end());
                m_enclosing.pop_back();
                const auto *walking = std::exchange(m_walking, enclosing.body);
                boost::unordered_flat_set<std::string> mergedCarried;
                const auto *carried = m_carriedWrites;
                if (enclosing.loopWrites) {
                    if (!carried)
                        carried = enclosing.loopWrites.get();
                    else if (carried != enclosing.loopWrites.get()) {
                        mergedCarried = *carried;
                        mergedCarried.insert(enclosing.loopWrites->begin(), enclosing.loopWrites->end());
                        carried = &mergedCarried;
                    }
                }
                const auto *outerCarried = std::exchange(m_carriedWrites, carried);
                const auto forwardOuter = Forward(Statements(combined), name);
                m_carriedWrites = outerCarried;
                m_walking = walking;
                m_enclosing.push_back(enclosing);
                if (forwardOuter)
                    return forwardOuter;
            }
        }
        // a stored value is read where it was stored, not here
        const auto *straight = std::exchange(m_straight, nullptr);
        const auto restore = [&](std::optional<Constant> value) {
            m_straight = straight;
            return value;
        };
        const auto evaluateBefore = [&](const auto it, const std::shared_ptr<Expression> &value) {
            const Statements before = straight->first(static_cast<size_t>(straight->rend() - it) - 1);
            m_straight = &before;
            auto result = Evaluate(value);
            m_straight = nullptr;
            return result;
        };
        std::optional<Constant> stored;
        const auto lastBefore = [](const std::vector<uint32_t> &positions, size_t end) -> std::optional<size_t> {
            const auto found = std::ranges::lower_bound(positions, end);
            return found == positions.begin() ? std::nullopt : std::optional<size_t>{*std::prev(found)};
        };
        for (auto it = straight->rbegin(); it != straight->rend(); ++it) {
            // a deep run reads past all but the statements that declare the local, may write it or build a closure
            if (const auto *indexed = m_deep ? WriterIndex(*straight) : nullptr) {
                const auto end = static_cast<size_t>(straight->rend() - it);
                const auto writers = indexed->writers.find(name);
                const auto writer = writers == indexed->writers.end() ? std::nullopt : lastBefore(writers->second, end);
                const auto closure = lastBefore(indexed->closures, end);
                if (!writer && !closure)
                    break;
                const auto next = (std::max)(writer.value_or(0), closure.value_or(0));
                it = straight->rbegin() + static_cast<std::ptrdiff_t>(straight->size() - 1 - next);
            }
            const auto &statement = *it;
            if (!statement || !m_walked.Mentions(statement, name))
                continue;
            const auto &facts = FactsOf(statement);
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const bool declares = declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name;
            // a deep run reads past a statement that only reads the local, or builds closures that never store into it
            const bool reads = m_deep && !declares && !std::ranges::contains(facts.writes, name) && !(facts.closure && ClosureWrites(statement, name));
            if (facts.closure && !reads)
                return restore(std::nullopt);
            const Past past{m_past};
            if (declares) {
                if (!stored)
                    stored = declaration->value ? evaluateBefore(it, declaration->value) : std::optional<Constant>{std::monostate{}};
                return restore(stored);
            }
            if (stored || reads)
                continue;
            const auto write = NodeCast<AssignmentStatementNode>(statement);
            if (!write || !NameOf(write->left) || *NameOf(write->left) != name || !(stored = evaluateBefore(it, write->right)))
                return restore(std::nullopt);
        }
        // the arm's own statements left the local alone: it holds what it held where the arm's test was reached
        if (!stored && m_deep && !m_enclosing.empty() && m_enclosing.back().arm == m_walking &&
            (!m_enclosing.back().loopWrites || !m_enclosing.back().loopWrites->contains(name))) {
            const auto enclosing = m_enclosing.back();
            m_enclosing.pop_back();
            const auto *walking = std::exchange(m_walking, enclosing.body);
            m_straight = &enclosing.straight;
            auto value = Current(name);
            m_walking = walking;
            m_enclosing.push_back(enclosing);
            return restore(value);
        }
        // declared further out: the last write here still holds when no closure can write it behind this block's back
        const auto *binding = stored ? Find(name) : nullptr;
        return restore(binding && binding->open ? stored : std::nullopt);
    }

    // the locals a forward run over a block's statements tracks; an empty value is one the run lost track of
    using Env = boost::unordered_flat_map<std::string, std::optional<Constant>>;
    mutable Env *m_env = nullptr;
    // during a forward run, the constructor each tracked local holds while no store or escape has touched it
    using Tables = boost::unordered_flat_map<std::string, std::shared_ptr<TableLiteralNode>>;
    mutable Tables *m_tables = nullptr;
    // the uncaptured local whose plain store starts the current run
    mutable const std::string *m_anchor = nullptr;
    // locals from before a run that the run stored into but cannot follow
    mutable boost::unordered_flat_set<std::string> *m_lost = nullptr;
    mutable int m_forwardDepth = 0;
    // tables whose dead field stores were swept: no compiler folds a table it writes
    mutable boost::unordered_flat_set<std::string> m_fieldWritten;
    // closures a forward run built: what they capture may change behind the run's back
    struct RunClosures {
        std::vector<std::shared_ptr<Statement>> statements;
        // per statement, what the functions it builds mention; nullopt when they may mention any name
        std::vector<std::optional<DeclarationHoister::NameSet>> names;
        boost::unordered_flat_set<const Statement *> seen;
    };
    mutable RunClosures *m_runClosures = nullptr;
    // the mentions of the outermost simulation in progress; a simulation never rewrites a statement it reads
    mutable DeclarationHoister::MentionCache *m_mentions = nullptr;
    // what finished statements mention, for the whole run; a statement is forgotten when the walk reaches it
    mutable DeclarationHoister::MentionCache m_walked;
    // what statements past the walked block mention: a statement changes only once the walk reaches it, and is forgotten then
    mutable DeclarationHoister::MentionCache m_ahead;
    // per finished statement (what `m_straight` holds): whether it builds a closure and the locals it may write; forgotten
    // where `m_walked` is
    struct StatementFacts {
        std::shared_ptr<Statement> pin;
        bool closure = false;
        std::vector<std::string> writes;
        // the walked block whose writer index counts these facts
        mutable const std::vector<std::shared_ptr<Statement>> *indexedIn = nullptr;
    };
    mutable boost::unordered_node_map<const Statement *, StatementFacts> m_facts;
    const StatementFacts &FactsOf(const std::shared_ptr<Statement> &statement) const {
        auto [it, fresh] = m_facts.try_emplace(statement.get());
        if (fresh) {
            it->second.pin = statement;
            it->second.closure = HasNestedClosure(statement);
            Writes(statement, it->second.writes);
        }
        return it->second;
    }
    static constexpr int kForwardDepth = 3;
    std::shared_ptr<TableLiteralNode> RunTable(const std::string &name) const {
        if (!m_tables)
            return nullptr;
        const auto it = m_tables->find(name);
        return it == m_tables->end() ? nullptr : it->second;
    }
    // cleared when the run meets a statement or value it cannot account for, which may then have effects
    mutable bool m_exact = true;
    // per enclosing block up to the function, the statements still to run after the one being walked; a repeat adds its test
    std::vector<std::span<const std::shared_ptr<Statement>>> m_continuation;
    // per entry of m_continuation, the statement whose block is being walked; null for a repeat's test
    std::vector<const std::shared_ptr<Statement> *> m_containers;
    // the test of the repeat whose body the next WalkBlock walks: the only code past a block that sees its own locals
    std::span<const std::shared_ptr<Statement>> m_bodyTest;

    // every name `statement` may store into, closures it builds included; taken before a walk empties its blocks
    static void AllWrites(const std::shared_ptr<Statement> &statement, boost::unordered_flat_set<std::string> &names) {
        if (!statement)
            return;
        std::vector<std::string> direct;
        Writes(statement, direct);
        names.insert(direct.begin(), direct.end());
        const std::function<void(const std::shared_ptr<Statement> &)> visitStatement = [&](const std::shared_ptr<Statement> &inner) {
            const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
                if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody)
                    for (const auto &nested : function->lpFunctionBody->body)
                        AllWrites(nested, names);
                ForEachSubExpression(expression, visit);
            };
            if (!inner)
                return;
            ForEachStatementExpression(inner, visit);
            if (const auto expression = AsExpression(inner))
                visit(expression);
            ForEachChildBlock(inner, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
                for (const auto &child : nested)
                    visitStatement(child);
            });
        };
        visitStatement(statement);
    }

    // every local a statement may write through plain stores, compound stores or call results, nested blocks included
    static void Writes(const std::shared_ptr<Statement> &statement, std::vector<std::string> &names) {
        if (!statement)
            return;
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
        const auto targets = [&](const std::shared_ptr<Expression> &target) {
            if (const auto *name = NameOf(target))
                names.push_back(*name);
            else if (const auto member = NodeCast<MemberExpressionNode>(target); member && NameOf(member->table))
                names.push_back(*NameOf(member->table));
            else if (const auto index = NodeCast<IndexExpressionNode>(target); index && NameOf(index->left))
                names.push_back(*NameOf(index->left));
            else if (target && target->nodeKind != ASTNodeKind::MemberExpression && target->nodeKind != ASTNodeKind::IndexExpression)
                ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) {
                    if (const auto *name = NameOf(child))
                        names.push_back(*name);
                });
        };
        switch (subject->nodeKind) {
        case ASTNodeKind::AssignmentStatement:
            targets(std::static_pointer_cast<AssignmentStatementNode>(subject)->left);
            return;
        case ASTNodeKind::CompoundAssignment:
            targets(std::static_pointer_cast<CompoundBinaryExpressionNode>(subject)->left);
            return;
        case ASTNodeKind::CallExpression:
            for (const auto &ret : std::static_pointer_cast<CallExpressionNode>(subject)->rets)
                targets(ret);
            return;
        case ASTNodeKind::MethodCallExpression:
            for (const auto &ret : std::static_pointer_cast<NameCallExpressionNode>(subject)->rets)
                targets(ret);
            return;
        default:
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &inner : body)
                    Writes(inner, names);
            });
            return;
        }
    }

    void Forget(const std::shared_ptr<Statement> &statement, Env &env) const {
        std::vector<std::string> written;
        if (!m_forwardDepth)
            Writes(statement, written);
        for (const auto &name : m_forwardDepth ? FactsOf(statement).writes : written)
            if (const auto it = Slot(name, env); it != env.end())
                it->second.reset();
    }

    // whether a run can follow its stores to a local from before it: no closure holding it may store behind the run's back
    bool Trusted(const std::string &name) const {
        if (m_anchor && *m_anchor == name)
            return true;
        return m_straight && Uncaptured(*m_straight, m_straight->size(), name) &&
               (!m_runClosures || std::ranges::none_of(m_runClosures->names, [&](const auto &names) { return !names || names->contains(name); }));
    }

    // whether the local a store to `name` at `straight[at]` reaches is one no closure holds
    bool Uncaptured(const Statements straight, const size_t at, const std::string &name) const {
        if (!Redeclared(name)) {
            const auto *binding = Find(name);
            return binding && binding->open;
        }
        // the block declares it: only a declaration ahead of the store makes it the block's own
        const auto ahead = std::span(straight).first(std::min(at, straight.size()));
        if (std::ranges::none_of(straight, [&](const std::shared_ptr<Statement> &statement) { return ClosureMentions(statement, name); }) &&
            std::ranges::any_of(ahead, [&](const auto &statement) { return DeclaresName(statement, name); }))
            return true;
        // declared only further down: the store reaches the local from outside the block, once the block's own is in scope
        const auto depths = m_depths.find(name);
        if (straight.data() != m_block->data() || depths == m_depths.end() || depths->second.size() < 2 || depths->second.back() != m_scopes.size() - 1 ||
            std::ranges::any_of(ahead, [&](const auto &statement) { return DeclaresName(statement, name); }))
            return false;
        return m_scopes[depths->second[depths->second.size() - 2]].at(name).open;
    }

    // where a run keeps what a store to `name` leaves, or nowhere when the run cannot follow that local any more
    Env::iterator Slot(const std::string &name, Env &env) const {
        if (const auto it = env.find(name); it != env.end())
            return it;
        if (!IsLocal(name) || !m_lost)
            return env.end();
        if (Trusted(name))
            return env.emplace(name, std::nullopt).first;
        m_lost->insert(name);
        return env.end();
    }

    // runs `statements` forward over `env`, running out numeric loops whose range is known; false when control may leave
    // the run (a return, a break, a value-dependent loop exit) or the budget runs out. A scoped run drops its own locals.
    // a run for one local's value ends once that local is unknown and no statement left may write it
    struct Settle {
        const std::string *name;
        size_t lastWriter;
    };
    bool Simulate(std::span<const std::shared_ptr<Statement>> statements, Env &env, int &budget, const bool scoped = true, Settle *settle = nullptr) const {
        const Past past{m_past};
        DeclarationHoister::MentionCache ownMentions;
        auto *const outerMentions = m_mentions;
        if (!m_mentions)
            m_mentions = &ownMentions;
        Tables ownTables;
        auto *const outerTables = m_tables;
        if (!m_tables) {
            SeedTables(ownTables);
            m_tables = &ownTables;
        }
        auto &tables = *m_tables;
        boost::unordered_flat_set<std::string> ownLost;
        auto *const outerLost = m_lost;
        if (!m_lost)
            m_lost = &ownLost;
        std::vector<std::pair<std::string, std::optional<std::optional<Constant>>>> shadowed;
        std::vector<std::pair<std::string, std::shared_ptr<TableLiteralNode>>> shadowedTables;
        const auto declare = [&](const std::string &name, std::optional<Constant> value, std::shared_ptr<TableLiteralNode> table = nullptr) {
            if (scoped && std::ranges::none_of(shadowed, [&](const auto &entry) { return entry.first == name; })) {
                const auto it = env.find(name);
                shadowed.emplace_back(name, it == env.end() ? std::nullopt : std::optional{it->second});
                shadowedTables.emplace_back(name, RunTable(name));
            }
            env[name] = std::move(value);
            if (table)
                tables[name] = std::move(table);
            else
                tables.erase(name);
        };
        // a statement that hands a tracked table anywhere may change it
        const auto release = [&](const std::shared_ptr<Statement> &statement) {
            boost::unordered::erase_if(tables, [&](const auto &entry) { return m_mentions->Mentions(statement, entry.first); });
        };
        // only reads of its length and fields leave a tracked table as it was
        const auto releaseEscapes = [&](const std::shared_ptr<Expression> &expression) {
            boost::unordered::erase_if(tables, [&](const auto &entry) { return Escapes(expression, entry.first); });
        };
        const auto known = [&](std::optional<Constant> value) {
            m_exact = m_exact && value.has_value();
            return value;
        };
        // building a constructor runs nothing only when every entry is a known value
        const auto exactEntries = [&](const std::shared_ptr<TableLiteralNode> &constructor) {
            if (constructor)
                for (const auto &entry : constructor->expressions) {
                    const auto pair = NodeCast<BinaryExpressionNode>(entry);
                    const bool named = pair && pair->op == "=" && NodeCast<IdentifierExpressionNode>(pair->left);
                    const auto member = pair && pair->op == "=" ? NodeCast<MemberExpressionNode>(pair->left) : nullptr;
                    if (entry && (entry->nodeKind == ASTNodeKind::TableBinaryExpression || (member && !member->table))) {
                        const auto keyed = std::static_pointer_cast<BinaryExpressionNode>(entry);
                        const auto key = keyed->op == "=" ? Evaluate(member && !member->table ? member->key : keyed->left) : std::nullopt;
                        const auto *number = key ? std::get_if<double>(&*key) : nullptr;
                        m_exact = m_exact && key && !std::holds_alternative<std::monostate>(*key) && !(number && Fission::IsNaNDouble(*number)) &&
                                  Evaluate(keyed->right).has_value();
                        continue;
                    }
                    m_exact = m_exact && entry && Evaluate(named ? pair->right : entry).has_value();
                }
        };
        bool ok = true;
        for (const auto &raw : statements) {
            if (settle && static_cast<size_t>(&raw - statements.data()) > settle->lastWriter && !tables.contains(*settle->name)) {
                if (const auto held = env.find(*settle->name); held == env.end() || !held->second) {
                    ok = false;
                    break;
                }
            }
            if (!raw)
                continue;
            const bool closure = m_forwardDepth ? FactsOf(raw).closure : HasNestedClosure(raw);
            if (--budget < 0 || (closure && std::ranges::any_of(env, [&](const auto &entry) {
                                     return m_mentions->Mentions(raw, entry.first) && (!m_deep || ClosureWrites(raw, entry.first));
                                 }))) {
                ok = false;
                break;
            }
            if (m_runClosures && closure && m_runClosures->seen.insert(raw.get()).second) {
                m_runClosures->statements.push_back(raw);
                m_runClosures->names.push_back(ClosureNames(raw));
            }
            const auto wrapped = NodeCast<ExpressionStatementNode>(raw);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : raw;
            switch (subject->nodeKind) {
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(subject);
                const auto *name = NameOf(declaration->identifier);
                if (!name) {
                    ok = false;
                    break;
                }
                const auto constructor = AsLiteral<TableLiteralNode>(declaration->value);
                exactEntries(constructor);
                auto value = declaration->value ? (constructor ? std::nullopt : known(Evaluate(declaration->value))) : std::optional<Constant>{std::monostate{}};
                releaseEscapes(declaration->value);
                declare(*name, std::move(value), constructor);
                continue;
            }
            case ASTNodeKind::AssignmentStatement: {
                const auto write = std::static_pointer_cast<AssignmentStatementNode>(subject);
                if (const auto *name = NameOf(write->left)) {
                    const auto constructor = AsLiteral<TableLiteralNode>(write->right);
                    exactEntries(constructor);
                    auto value = constructor ? std::nullopt : known(Evaluate(write->right));
                    releaseEscapes(write->right);
                    tables.erase(*name);
                    if (const auto it = Slot(*name, env); it != env.end()) {
                        it->second = std::move(value);
                        if (constructor)
                            tables[*name] = constructor;
                    }
                    continue;
                }
                // a constant stored into a tracked table changes only that table
                if (std::shared_ptr<Expression> base, index; m_deep && Access(write->left, base, index) && NameOf(base))
                    if (const auto it = tables.find(*NameOf(base)); it != tables.end()) {
                        const auto key = Evaluate(index);
                        const auto value = key ? Evaluate(write->right) : std::nullopt;
                        if (auto stored = value ? Store(*it->second, *key, *value) : nullptr) {
                            it->second = std::move(stored);
                            continue;
                        }
                    }
                m_exact = false;
                release(raw);
                Forget(raw, env);
                continue;
            }
            case ASTNodeKind::CompoundAssignment: {
                const auto update = std::static_pointer_cast<CompoundBinaryExpressionNode>(subject);
                const auto *name = NameOf(update->left);
                const bool fresh = name && !env.contains(*name);
                auto before = fresh ? Evaluate(update->left) : std::nullopt;
                const auto it = name ? Slot(*name, env) : env.end();
                if (fresh && it != env.end())
                    it->second = std::move(before);
                if (it == env.end()) {
                    m_exact = false;
                    release(raw);
                    Forget(raw, env);
                    continue;
                }
                const auto combined = Fission::MakeShared<BinaryExpressionNode>(update->op, update->left, update->right);
                it->second = known(Evaluate(combined));
                releaseEscapes(update->right);
                tables.erase(*name);
                continue;
            }
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(subject);
                const auto start = Evaluate(loop->startVariable), limit = Evaluate(loop->maxIncreased);
                const auto step = loop->increaseBy ? Evaluate(loop->increaseBy) : std::optional<Constant>{1.0};
                const auto *a = start ? std::get_if<double>(&*start) : nullptr;
                const auto *b = limit ? std::get_if<double>(&*limit) : nullptr;
                const auto *c = step ? std::get_if<double>(&*step) : nullptr;
                const auto *variable = NameOf(loop->loopVariable);
                if (!a || !b || !c || !variable || !loop->lpLoopBody || !Fission::IsFiniteDouble(*a) || !Fission::IsFiniteDouble(*b) || !Fission::IsFiniteDouble(*c) || *c == 0 ||
                    LeavesLoop(loop->lpLoopBody->body) || (*b - *a) / *c > budget) {
                    m_exact = false;
                    release(raw);
                    Forget(raw, env);
                    continue;
                }
                for (double at = *a; ok && (*c > 0 ? at <= *b : at >= *b); at += *c) {
                    const auto before = env.find(*variable);
                    const std::optional<std::optional<Constant>> outer = before == env.end() ? std::nullopt : std::optional{before->second};
                    env[*variable] = Constant{at};
                    ok = Simulate(loop->lpLoopBody->body, env, budget);
                    if (outer)
                        env[*variable] = *outer;
                    else
                        env.erase(*variable);
                }
                if (!ok)
                    break;
                continue;
            }
            case ASTNodeKind::WhileStatement: {
                // runs out while each test is known; a test it loses track of drops whatever the loop writes
                const auto loop = std::static_pointer_cast<WhileStatementNode>(subject);
                bool tracked = m_deep && loop->body && !LeavesLoop(loop->body->body);
                while (tracked && ok) {
                    const auto condition = Evaluate(loop->condition);
                    if (!condition)
                        tracked = false;
                    else if (!Truthy(*condition))
                        break;
                    else
                        ok = --budget >= 0 && Simulate(loop->body->body, env, budget);
                }
                if (!ok)
                    break;
                if (tracked)
                    continue;
                m_exact = false;
                release(raw);
                Forget(raw, env);
                continue;
            }
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(subject);
                const auto condition = known(Evaluate(branch->condition));
                if (!condition) {
                    release(raw);
                    Forget(raw, env);
                    continue;
                }
                const auto chosen = Truthy(*condition) ? branch->thenBranch : branch->elseBranch;
                if (chosen && !Simulate(chosen->body, env, budget)) {
                    ok = false;
                    break;
                }
                continue;
            }
            case ASTNodeKind::BlockStatement:
                if (!Simulate(std::static_pointer_cast<BlockStatementNode>(subject)->body, env, budget)) {
                    ok = false;
                    break;
                }
                continue;
            case ASTNodeKind::ReturnExpression:
            case ASTNodeKind::BreakStatement:
            case ASTNodeKind::ContinueStatement:
                ok = false;
                break;
            case ASTNodeKind::Comment:
                continue;
            case ASTNodeKind::CallExpression:
            case ASTNodeKind::MethodCallExpression: {
                m_exact = false;
                const auto call = NodeCast<CallExpressionNode>(subject);
                const auto method = NodeCast<NameCallExpressionNode>(subject);
                const auto &rets = call ? call->rets : method->rets;
                if (call ? call->bIsLocalDeclaration : method->bIsLocalDeclaration)
                    for (const auto &ret : rets)
                        if (const auto *name = NameOf(ret))
                            declare(*name, std::nullopt);
                release(raw);
                Forget(raw, env);
                continue;
            }
            default:
                // a loop whose trip count depends on values: what it writes is lost, and it may never end
                m_exact = false;
                release(raw);
                Forget(raw, env);
                continue;
            }
            break;
        }
        for (auto it = shadowed.rbegin(); it != shadowed.rend(); ++it)
            if (it->second)
                env[it->first] = *it->second;
            else
                env.erase(it->first);
        for (auto it = shadowedTables.rbegin(); it != shadowedTables.rend(); ++it)
            if (it->second)
                tables[it->first] = it->second;
            else
                tables.erase(it->first);
        m_tables = outerTables;
        m_lost = outerLost;
        m_mentions = outerMentions;
        return ok;
    }

    // the constructor a local's last write in this block stored, when nothing since mentions it and no closure can reach it
    std::shared_ptr<TableLiteralNode> StraightTable(const std::string &name) const {
        if (!m_straight)
            return nullptr;
        for (auto it = m_straight->rbegin(); it != m_straight->rend(); ++it)
            if (*it && (!MentionedBy(*it) || MentionedBy(*it)->contains(name)))
                return StoredTable(*it, name);
        return nullptr;
    }

    // what a statement ahead of a run mentions: walked statements are settled, and the entry holds the node so its address
    // cannot come back as another's
    mutable boost::unordered_node_map<const Statement *, std::pair<std::shared_ptr<Statement>, std::optional<DeclarationHoister::NameSet>>> m_mentionedBy;
    const std::optional<DeclarationHoister::NameSet> &MentionedBy(const std::shared_ptr<Statement> &statement) const {
        if (const auto known = m_mentionedBy.find(statement.get()); known != m_mentionedBy.end())
            return known->second.second;
        return m_mentionedBy.emplace(statement.get(), std::pair{statement, DeclarationHoister::MentionedNames(statement)}).first->second.second;
    }

    // the constructor `statement`, the last to mention `name`, leaves in it
    std::shared_ptr<TableLiteralNode> StoredTable(const std::shared_ptr<Statement> &statement, const std::string &name) const {
        if (HasNestedClosure(statement))
            return nullptr;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name)
            return AsLiteral<TableLiteralNode>(declaration->value);
        const auto write = NodeCast<AssignmentStatementNode>(statement);
        if (!write || !NameOf(write->left) || *NameOf(write->left) != name)
            return nullptr;
        if (const auto *binding = Find(name); !(binding && binding->open) && !(m_deep && m_straight && Uncaptured(*m_straight, m_straight->size(), name)))
            return nullptr;
        return AsLiteral<TableLiteralNode>(write->right);
    }

    // the constructor `name` holds here: a run's own tracking is authoritative, since the statements ahead of it predate
    // its stores
    std::shared_ptr<TableLiteralNode> TableOf(const std::string &name, const Binding *binding) const {
        if (m_carriedWrites && m_carriedWrites->contains(name))
            return nullptr;
        if (m_tables)
            if (auto table = RunTable(name))
                return table;
        if (binding && binding->table)
            return binding->table;
        if (!m_straight)
            return nullptr;
        if (auto table = StraightTable(name))
            return table;
        std::shared_ptr<TableLiteralNode> table;
        if (m_deep)
            Forward(*m_straight, name, &table);
        if (!table && m_deep && m_walking && !m_enclosing.empty() && m_enclosing.back().arm == m_walking &&
            !(m_testWrites && m_testWrites->contains(name))) {
            const auto enclosing = m_enclosing.back();
            if (!enclosing.loopWrites || !enclosing.loopWrites->contains(name)) {
                std::vector<std::shared_ptr<Statement>> combined(enclosing.straight.begin(), enclosing.straight.end());
                combined.insert(combined.end(), m_straight->begin(), m_straight->end());
                m_enclosing.pop_back();
                const auto *walking = std::exchange(m_walking, enclosing.body);
                boost::unordered_flat_set<std::string> mergedCarried;
                const auto *carried = m_carriedWrites;
                if (enclosing.loopWrites) {
                    if (!carried)
                        carried = enclosing.loopWrites.get();
                    else if (carried != enclosing.loopWrites.get()) {
                        mergedCarried = *carried;
                        mergedCarried.insert(enclosing.loopWrites->begin(), enclosing.loopWrites->end());
                        carried = &mergedCarried;
                    }
                }
                const auto *outerCarried = std::exchange(m_carriedWrites, carried);
                Forward(Statements(combined), name, &table);
                m_carriedWrites = outerCarried;
                m_walking = walking;
                m_enclosing.push_back(enclosing);
            }
        }
        return table;
    }

    // `#` of a constructor whose positive integer keys holding values are exactly 1..n: n is then its only border
    std::optional<double> Border(const TableLiteralNode &table) const {
        boost::unordered_flat_set<double> seen, held;
        double position = 0;
        for (const auto &entry : table.expressions) {
            if (!entry || Multiple(entry))
                return std::nullopt;
            const auto pair = entry->nodeKind == ASTNodeKind::BinaryExpression || entry->nodeKind == ASTNodeKind::TableBinaryExpression
                                  ? std::static_pointer_cast<BinaryExpressionNode>(entry)
                                  : nullptr;
            const bool keyed = pair && pair->op == "=";
            if (keyed && !m_deep)
                return std::nullopt;
            if (keyed && entry->nodeKind == ASTNodeKind::BinaryExpression && NodeCast<IdentifierExpressionNode>(pair->left))
                continue;
            const auto member = keyed ? NodeCast<MemberExpressionNode>(pair->left) : nullptr;
            const auto key = keyed ? Evaluate(member && !member->table ? member->key : pair->left) : std::optional<Constant>{Constant{++position}};
            const auto value = Evaluate(keyed ? pair->right : entry);
            if (!key || !value)
                return std::nullopt;
            const auto *number = std::get_if<double>(&*key);
            if (!number || *number < 1 || *number != std::floor(*number))
                continue;
            // which of two stores to one key lands last is up to the constructor
            if (!seen.insert(*number).second)
                return std::nullopt;
            if (!std::holds_alternative<std::monostate>(*value))
                held.insert(*number);
        }
        for (size_t at = 1; at <= held.size(); ++at)
            if (!held.contains(static_cast<double>(at)))
                return std::nullopt;
        return static_cast<double>(held.size());
    }

    // a run starts out tracking every constructor the statements ahead of it left untouched
    void SeedTables(Tables &tables) const {
        if (!m_straight)
            return;
        // StraightTable for every stored name in one backward pass: a name settles at its last mention
        boost::unordered_flat_set<std::string> settled;
        for (auto it = m_straight->rbegin(); it != m_straight->rend(); ++it) {
            const auto &statement = *it;
            if (!statement)
                continue;
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const auto write = NodeCast<AssignmentStatementNode>(statement);
            const auto *stored = declaration ? NameOf(declaration->identifier) : write ? NameOf(write->left) : nullptr;
            const auto &names = MentionedBy(statement);
            if (stored && (!names || names->contains(*stored)) && settled.insert(*stored).second && !tables.contains(*stored))
                if (auto table = StoredTable(statement, *stored))
                    tables.emplace(*stored, std::move(table));
            if (!names)
                return;
            settled.insert(names->begin(), names->end());
        }
    }

    // SeedTables over `block[0, from)`, answered from one pass over the block: a name is seeded only by a constructor store
    // that is its last mention, so only names some statement stores a constructor into need looking up
    struct SeedIndex {
        std::vector<size_t> unknownAt;
        boost::unordered_flat_map<std::string, std::vector<size_t>> mentionsAt;
    };
    static const std::string *StoredName(const std::shared_ptr<Statement> &statement) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return NameOf(declaration->identifier);
        if (const auto write = NodeCast<AssignmentStatementNode>(statement))
            return NameOf(write->left);
        return nullptr;
    }
    SeedIndex IndexSeeds(const std::vector<std::shared_ptr<Statement>> &block) const {
        SeedIndex index;
        for (const auto &statement : block) {
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const auto write = NodeCast<AssignmentStatementNode>(statement);
            if (const auto *stored = StoredName(statement);
                stored && AsLiteral<TableLiteralNode>(declaration ? declaration->value : write->right))
                index.mentionsAt.try_emplace(*stored);
        }
        if (index.mentionsAt.empty())
            return index;
        for (size_t at = 0; at < block.size(); ++at) {
            if (!block[at])
                continue;
            const auto &names = MentionedBy(block[at]);
            if (!names) {
                index.unknownAt.push_back(at);
                continue;
            }
            for (const auto &name : *names)
                if (const auto found = index.mentionsAt.find(name); found != index.mentionsAt.end())
                    found->second.push_back(at);
        }
        return index;
    }
    void SeedTablesBefore(const std::vector<std::shared_ptr<Statement>> &block, const size_t from, const SeedIndex &index, Tables &tables) const {
        const auto before = [&](const std::vector<size_t> &positions) -> std::optional<size_t> {
            const auto it = std::ranges::lower_bound(positions, from);
            return it == positions.begin() ? std::nullopt : std::optional{*std::prev(it)};
        };
        const auto stop = before(index.unknownAt);
        for (const auto &[name, positions] : index.mentionsAt) {
            auto last = before(positions);
            if (!last || (stop && *last < *stop))
                last = stop;
            if (!last)
                continue;
            const auto *stored = StoredName(block[*last]);
            if (stored && *stored == name)
                if (auto table = StoredTable(block[*last], name))
                    tables.emplace(name, std::move(table));
        }
    }

    // `table` after `table[key] = value`, or nothing when its entries cannot be told apart
    std::shared_ptr<TableLiteralNode> Store(const TableLiteralNode &table, const Constant &key, const Constant &value) const {
        const auto *number = std::get_if<double>(&key);
        if (std::holds_alternative<std::monostate>(key) || (number && Fission::IsNaNDouble(*number)))
            return nullptr;
        const bool nil = std::holds_alternative<std::monostate>(value);
        auto stored = Fission::MakeShared<TableLiteralNode>(table.expressions);
        const auto *straight = std::exchange(m_straight, nullptr);
        auto *env = std::exchange(m_env, nullptr);
        double position = 0;
        bool keyed = false, replaced = false;
        for (auto &entry : stored->expressions) {
            if (!entry || Multiple(entry)) {
                stored = nullptr;
                break;
            }
            const auto pair = entry->nodeKind == ASTNodeKind::BinaryExpression || entry->nodeKind == ASTNodeKind::TableBinaryExpression
                                  ? std::static_pointer_cast<BinaryExpressionNode>(entry)
                                  : nullptr;
            std::optional<Constant> entryKey;
            if (pair && pair->op == "=") {
                keyed = true;
                const auto id = entry->nodeKind == ASTNodeKind::BinaryExpression ? NodeCast<IdentifierExpressionNode>(pair->left) : nullptr;
                const auto member = NodeCast<MemberExpressionNode>(pair->left);
                entryKey = id && id->identifier ? std::optional{Constant{id->identifier->name}}
                                                : Evaluate(member && !member->table ? member->key : pair->left);
            } else {
                entryKey = Constant{++position};
            }
            if (!entryKey) {
                stored = nullptr;
                break;
            }
            if (*entryKey != key)
                continue;
            // a positional entry set to nil moves the border
            if (replaced || (!pair && nil)) {
                stored = nullptr;
                break;
            }
            entry = pair ? std::static_pointer_cast<Expression>(Fission::MakeShared<TableBinaryExpressionNode>("=", Literal(key), Literal(value))) : Literal(value);
            replaced = true;
        }
        m_straight = straight;
        m_env = env;
        if (!stored || replaced || nil)
            return stored;
        if (!keyed && number && *number == position + 1)
            stored->expressions.push_back(Literal(value));
        else
            stored->expressions.push_back(Fission::MakeShared<TableBinaryExpressionNode>("=", Literal(key), Literal(value)));
        return stored;
    }

    // `name`'s value after the block's statements so far, run forward from its declaration in the block; `table` receives
    // the constructor it then holds, when the run kept track of one
    std::optional<Constant> Forward(const Statements straight, const std::string &name,
                                    std::shared_ptr<TableLiteralNode> *table = nullptr) const {
        const auto *indexed = WriterIndex(straight);
        const std::vector<uint32_t> *starts = nullptr, *writers = nullptr;
        if (indexed) {
            if (const auto it = indexed->starts.find(name); it != indexed->starts.end())
                starts = &it->second;
            if (const auto it = indexed->writers.find(name); it != indexed->writers.end())
                writers = &it->second;
        }
        const size_t candidates =
            !indexed ? straight.size() : starts ? static_cast<size_t>(std::ranges::lower_bound(*starts, straight.size()) - starts->begin()) : 0;
        for (size_t candidate = candidates; candidate-- > 0;) {
            const size_t index = indexed ? (*starts)[candidate] : candidate;
            const auto declaration = NodeCast<VariableDeclarationNode>(straight[index]);
            const auto write = NodeCast<AssignmentStatementNode>(straight[index]);
            // a plain store to a local no closure holds starts the run as well as its declaration
            if (!(declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name) &&
                !(m_deep && write && NameOf(write->left) && *NameOf(write->left) == name && Uncaptured(straight, index, name)))
                continue;
            const Past past{m_past};
            // constructors stored ahead of the run that nothing has touched since enter it tracked
            Tables seeded;
            const Statements prefix = straight.first(index);
            const auto *outerStraight = std::exchange(m_straight, &prefix);
            auto *outerTables = std::exchange(m_tables, nullptr);
            if (m_deep)
                SeedTables(seeded);
            // locals the run reads but did not store resolve against the statements ahead of it, a few runs deep
            if (!m_deep || m_forwardDepth >= kForwardDepth)
                m_straight = nullptr;
            ++m_forwardDepth;
            Env env;
            int budget = 4096;
            auto *outerEnv = std::exchange(m_env, &env);
            m_tables = &seeded;
            const bool outerExact = std::exchange(m_exact, true);
            RunClosures closures;
            auto *outerClosures = std::exchange(m_runClosures, &closures);
            auto *outerLost = std::exchange(m_lost, nullptr);
            const auto *outerAnchor = std::exchange(m_anchor, write ? &name : nullptr);
            const auto run = std::span(straight).subspan(index);
            Settle settle{&name, 0};
            if (!indexed) {
                for (size_t at = run.size(); at-- > 0;)
                    if (run[at] && (DeclaresName(run[at], name) || std::ranges::contains(FactsOf(run[at]).writes, name))) {
                        settle.lastWriter = at;
                        break;
                    }
            } else if (writers) {
                if (const auto last = std::ranges::lower_bound(*writers, straight.size()); last != writers->begin() && *(last - 1) >= index)
                    settle.lastWriter = *(last - 1) - index;
            }
            const bool ok = Simulate(run, env, budget, false, &settle);
            m_anchor = outerAnchor;
            m_lost = outerLost;
            m_runClosures = outerClosures;
            --m_forwardDepth;
            m_env = outerEnv;
            m_tables = outerTables;
            m_straight = outerStraight;
            m_exact = outerExact;
            if (const auto tracked = seeded.find(name); table && ok && tracked != seeded.end())
                *table = tracked->second;
            const auto it = env.find(name);
            return ok && it != env.end() ? it->second : std::nullopt;
        }
        return std::nullopt;
    }

    // the blocks around the one walked run nothing that reads the value `name` holds when it ends, up to the function's end;
    // a loop around it may come round to a read
    bool DeadPast(const std::string &name, DeclarationHoister::MentionCache &pending) const {
        for (size_t level = m_continuation.size(); level-- > 0;) {
            const auto *container = m_containers[level];
            if (!container || !*container)
                return false;
            const auto kind = (*container)->nodeKind;
            // a loop around the block comes round to its own reads
            if ((kind == ASTNodeKind::WhileStatement || kind == ASTNodeKind::RepeatStatement || kind == ASTNodeKind::ForNumeric || kind == ASTNodeKind::ForGeneral) &&
                LoopReads(level, name))
                return false;
            for (const auto &statement : m_continuation[level]) {
                if (!statement)
                    continue;
                if (pending.Mentions(statement, name)) {
                    if (!FreeOf(statement, name)) {
                        if (DeclaresName(statement, name))
                            return true;
                        continue;
                    }
                    if (Overwrites(statement, name))
                        return true;
                    const auto [exposed, killed] = Exposure(std::span(&statement, 1), name);
                    if (exposed)
                        return false;
                    if (killed)
                        return true;
                    continue;
                }
                if (LeavesLoop(std::span(&statement, 1)))
                    return false;
            }
        }
        return true;
    }

    // `Free({statement}, name)` for every statement under the one asked about, each walked once however deep the asks go
    struct FreeMemo {
        const std::string &name;
        boost::unordered_flat_map<const Statement *, bool> known{};
        boost::unordered_flat_map<const Statement *, bool> reads{};

        // `ReadsIn({statement}, name)`
        bool Reads(const std::shared_ptr<Statement> &statement) {
            if (const auto it = reads.find(statement.get()); it != reads.end())
                return it->second;
            bool result = Of(statement) && !Overwrites(statement, name);
            if (result)
                switch (statement->nodeKind) {
                case ASTNodeKind::IfStatement:
                case ASTNodeKind::WhileStatement:
                case ASTNodeKind::RepeatStatement:
                case ASTNodeKind::ForNumeric:
                case ASTNodeKind::ForGeneral:
                case ASTNodeKind::BlockStatement:
                    result = false;
                    ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { result = result || FreeIn(slot, name); });
                    ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &inner) { result = result || ReadsIn(inner, *this); });
                    break;
                default:
                    break;
                }
            reads.emplace(statement.get(), result);
            return result;
        }

        bool Body(const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &statement : body) {
                if (!statement)
                    continue;
                if (Of(statement))
                    return true;
                if (DeclaresName(statement, name))
                    return false;
            }
            return false;
        }

        bool Of(const std::shared_ptr<Statement> &statement) {
            if (const auto it = known.find(statement.get()); it != known.end())
                return it->second;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            bool free = false;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(subject)) {
                free = FreeIn(declaration->value, name);
            } else if (const auto function = NodeCast<FunctionDeclarationNode>(subject); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                free = (!function->bIsLocalDeclaration && function->functionName == name) || FreeInFunction(*function, name);
            } else if (const auto call = NodeCast<CallExpressionNode>(subject); call && call->nodeKind == ASTNodeKind::CallExpression && call->bIsLocalDeclaration) {
                free = FreeIn(call->callee, name) || std::ranges::any_of(call->arguments, [&](const auto &argument) { return FreeIn(argument, name); });
            } else if (const auto method = NodeCast<NameCallExpressionNode>(subject); method && method->nodeKind == ASTNodeKind::MethodCallExpression && method->bIsLocalDeclaration) {
                free = FreeIn(method->calledOn, name) || std::ranges::any_of(method->arguments, [&](const auto &argument) { return FreeIn(argument, name); });
            } else {
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { free = free || FreeIn(slot, name); });
                if (const auto expression = AsExpression(statement))
                    free = free || FreeIn(expression, name);
                const auto numeric = NodeCast<ForNumericNode>(statement);
                const auto generic = NodeCast<ForGeneralNode>(statement);
                const bool shadowed = (numeric && NameOf(numeric->loopVariable) && *NameOf(numeric->loopVariable) == name) ||
                                      (generic && std::ranges::any_of(generic->loopVariables, [&](const auto &variable) { return NameOf(variable) && *NameOf(variable) == name; }));
                if (!shadowed)
                    ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { free = free || Body(nested); });
            }
            known.emplace(statement.get(), free);
            return free;
        }
    };

    // some statement of `body` may read `name`: a mention other than as the target of a plain store
    static bool ReadsIn(const std::span<const std::shared_ptr<Statement>> body, const std::string &name) {
        FreeMemo memo{name};
        return ReadsIn(body, memo);
    }

    static bool ReadsIn(const std::span<const std::shared_ptr<Statement>> body, FreeMemo &memo) {
        return std::ranges::any_of(body, [&](const std::shared_ptr<Statement> &statement) { return statement && memo.Reads(statement); });
    }

    // what `Free` and `ReadsIn` answered per name for a statement beside the walk's spine; forgotten where m_ahead is
    struct LastingReads {
        std::shared_ptr<Statement> pin;
        boost::unordered_flat_map<std::string, std::pair<std::optional<bool>, std::optional<bool>>> names;
    };
    mutable boost::unordered_flat_map<const Statement *, LastingReads> m_lastingReads;

    // `ReadsIn({*m_containers[level]}, name)`, the statements in the spine's blocks answered from earlier asks
    bool LoopReads(const size_t level, const std::string &name) const {
        boost::unordered_flat_set<const Statement *> spine;
        for (const auto *container : m_containers)
            if (container && *container)
                spine.insert(container->get());
        std::vector<const std::shared_ptr<Statement> *> beside;
        for (size_t at = level; at < m_containers.size() && m_containers[at] && *m_containers[at]; ++at)
            ForEachChildBlock(*m_containers[at], [&](const std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &child : body)
                    if (child && !spine.contains(child.get()))
                        beside.push_back(&child);
            });
        FreeMemo memo{name};
        for (const auto *child : beside) {
            if (!FreeOf(*child, name)) {
                memo.known.emplace(child->get(), false);
                memo.reads.emplace(child->get(), false);
                continue;
            }
            if (const auto it = m_lastingReads.find(child->get()); it != m_lastingReads.end() && it->second.pin == *child)
                if (const auto known = it->second.names.find(name); known != it->second.names.end()) {
                    if (known->second.first)
                        memo.known.emplace(child->get(), *known->second.first);
                    if (known->second.second)
                        memo.reads.emplace(child->get(), *known->second.second);
                }
        }
        const bool reads = ReadsIn(std::span(m_containers[level], 1), memo);
        for (const auto *child : beside) {
            const auto free = memo.known.find(child->get());
            const auto read = memo.reads.find(child->get());
            if (free == memo.known.end() && read == memo.reads.end())
                continue;
            auto &lasting = m_lastingReads[child->get()];
            if (lasting.pin != *child)
                lasting = LastingReads{*child, {}};
            auto &facts = lasting.names[name];
            if (free != memo.known.end())
                facts.first = free->second;
            if (read != memo.reads.end())
                facts.second = read->second;
        }
        return reads;
    }

    // whether `body` may read the value `name` held before it, and whether every way through it stores over that value
    std::pair<bool, bool> Exposure(const std::span<const std::shared_ptr<Statement>> body, const std::string &name) const {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            const bool free = FreeOf(statement, name);
            if (statement->nodeKind == ASTNodeKind::ReturnExpression && !free)
                return {false, true};
            if (!free) {
                if (DeclaresName(statement, name))
                    return {false, false};
                continue;
            }
            if (Overwrites(statement, name))
                return {false, true};
            if (const auto block = NodeCast<BlockStatementNode>(statement)) {
                const auto [exposed, killed] = Exposure(block->body, name);
                if (exposed || killed)
                    return {exposed, killed};
                continue;
            }
            const auto loop = NodeCast<WhileStatementNode>(statement);
            const auto literal = loop ? AsLiteral<BooleanLiteralNode>(loop->condition) : nullptr;
            const bool forever = literal && literal->value;
            const auto repeat = NodeCast<RepeatStatementNode>(statement);
            if (const auto &inner = forever ? loop->body : repeat ? repeat->body : nullptr) {
                const auto [exposed, killed] = Exposure(inner->body, name);
                if (exposed)
                    return {true, false};
                if (LeavesLoop(inner->body, false, true)) {
                    if (repeat && FreeIn(repeat->condition, name))
                        return {true, false};
                    continue;
                }
                if (killed || forever)
                    return {false, true};
                if (FreeIn(repeat->condition, name))
                    return {true, false};
                continue;
            }
            const auto branch = NodeCast<IfStatementNode>(statement);
            if (!branch || FreeIn(branch->condition, name))
                return {true, false};
            const auto [thenExposed, thenKilled] = branch->thenBranch ? Exposure(branch->thenBranch->body, name) : std::pair{false, false};
            const auto [elseExposed, elseKilled] = branch->elseBranch ? Exposure(branch->elseBranch->body, name) : std::pair{false, false};
            if (thenExposed || elseExposed)
                return {true, false};
            if (thenKilled && elseKilled)
                return {false, true};
        }
        return {false, false};
    }

    // `statement` gives `name` a value without reading the one it held
    static bool Overwrites(const std::shared_ptr<Statement> &statement, const std::string &name) {
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
        if (const auto write = NodeCast<AssignmentStatementNode>(subject); write && NameOf(write->left) && *NameOf(write->left) == name)
            return !DeclarationHoister::Mentions(write->right, name);
        if (const auto declaration = NodeCast<VariableDeclarationNode>(subject); declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name)
            return !declaration->value || !DeclarationHoister::Mentions(declaration->value, name);
        return false;
    }

    // a local of this block that every later mention only stores into, each time a value that runs nothing: no store is ever seen
    void DropWriteOnlyLocals(std::vector<std::shared_ptr<Statement>> &kept, const std::span<const std::shared_ptr<Statement>> ownTest) const {
        for (size_t index = kept.size(); index-- > 0;) {
            const auto declaration = NodeCast<VariableDeclarationNode>(kept[index]);
            const auto *name = declaration ? NameOf(declaration->identifier) : nullptr;
            if (!name || !declaration->extraIdentifiers.empty() || declaration->bExported || declaration->bRetain || declaration->type ||
                (declaration->value && !Inert(declaration->value)) ||
                std::ranges::any_of(ownTest, [&](const std::shared_ptr<Statement> &statement) { return DeclarationHoister::Mentions(statement, *name); }))
                continue;
            std::vector<std::pair<std::vector<std::shared_ptr<Statement>> *, const Statement *>> stores;
            // the statements enclosing a store: each changes when the store goes
            std::vector<const Statement *> path, owners;
            const std::function<bool(std::vector<std::shared_ptr<Statement>> &, size_t)> onlyStores = [&](std::vector<std::shared_ptr<Statement>> &body,
                                                                                                         const size_t from) {
                for (size_t at = from; at < body.size(); ++at) {
                    const auto &statement = body[at];
                    if (!statement || !m_walked.Mentions(statement, *name))
                        continue;
                    if (!FreeOf(statement, *name)) {
                        if (DeclaresName(statement, *name))
                            return true;
                        continue;
                    }
                    if (const auto store = NodeCast<AssignmentStatementNode>(statement);
                        store && store->extraLeft.empty() && store->extraRight.empty() && NameOf(store->left) && *NameOf(store->left) == *name) {
                        if (DeclarationHoister::Mentions(store->right, *name) || (store->right && !Inert(store->right)))
                            return false;
                        stores.emplace_back(&body, statement.get());
                        owners.insert(owners.end(), path.begin(), path.end());
                        continue;
                    }
                    const auto kind = statement->nodeKind;
                    if (kind != ASTNodeKind::IfStatement && kind != ASTNodeKind::WhileStatement && kind != ASTNodeKind::RepeatStatement &&
                        kind != ASTNodeKind::ForNumeric && kind != ASTNodeKind::ForGeneral && kind != ASTNodeKind::BlockStatement)
                        return false;
                    bool clean = true;
                    ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { clean = clean && !DeclarationHoister::Mentions(slot, *name); });
                    path.push_back(statement.get());
                    ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &inner) { clean = clean && onlyStores(inner, 0); });
                    path.pop_back();
                    if (!clean)
                        return false;
                }
                return true;
            };
            if (!onlyStores(kept, index + 1) || (stores.empty() && AsLiteral<TableLiteralNode>(declaration->value) && m_unreadTables.contains(declaration.get()) && !m_fieldWritten.contains(*name)))
                continue;
            for (const auto &[body, store] : stores)
                std::erase_if(*body, [&](const std::shared_ptr<Statement> &statement) { return statement.get() == store; });
            for (const auto *owner : owners) {
                m_walked.Forget(owner);
                m_ahead.Forget(owner);
                m_lastingReads.erase(owner);
                m_freeNames.Forget(owner);
                ForgetFacts(owner);
            }
            m_walked.Forget(kept[index].get());
            m_lastingReads.erase(kept[index].get());
            m_freeNames.Forget(kept[index].get());
            ForgetFacts(kept[index].get());
            kept.erase(kept.begin() + static_cast<std::ptrdiff_t>(index));
        }
    }

    // junk an obfuscator leaves behind: a local, or a loop over this block's locals, whose run has no effect but on
    // locals nothing reads afterwards
    void DropDeadJunk(std::vector<std::shared_ptr<Statement>> &kept, const std::span<const std::shared_ptr<Statement>> ownTest) const {
        auto &pending = m_ahead;
        std::optional<SeedIndex> seeds;
        boost::unordered_flat_set<std::string> dropped;
        const auto *outerDropped = std::exchange(m_dropped, &dropped);
        // the walk erases only at its own index, so positions below it never move: each name's declarations and
        // plain stores are indexed once instead of rescanned for every statement
        boost::unordered_flat_map<std::string, std::vector<size_t>> declarationsOf, storesOf;
        bool positionsIndexed = false;
        // the statements past the walk, each joined once in walk order: a higher stamp sits earlier in the block
        using Joined = std::vector<std::pair<uint32_t, std::shared_ptr<Statement>>>;
        boost::unordered_flat_map<std::string, Joined> laterReaders;
        Joined laterReadAll, laterLeaving;
        uint32_t joinStamp = 0;
        // kept[joinedFrom..] are joined; only a statement that may be dead asks, so the rest are joined when one does
        size_t joinedFrom = kept.size();
        const auto lastBefore = [](const boost::unordered_flat_map<std::string, std::vector<size_t>> &positions, const std::string &name, size_t before) {
            const auto found = positions.find(name);
            if (found == positions.end())
                return static_cast<size_t>(-1);
            const auto at = std::ranges::lower_bound(found->second, before);
            return at == found->second.begin() ? static_cast<size_t>(-1) : *std::prev(at);
        };
        for (size_t index = kept.size(); index-- > 0;) {
            const auto declaration = NodeCast<VariableDeclarationNode>(kept[index]);
            const auto loop = NodeCast<ForNumericNode>(kept[index]);
            const auto whileLoop = m_deep ? NodeCast<WhileStatementNode>(kept[index]) : nullptr;
            const auto store = NodeCast<AssignmentStatementNode>(kept[index]);
            const auto wrapped = NodeCast<ExpressionStatementNode>(kept[index]);
            const auto compound = !m_deep ? nullptr : NodeCast<CompoundBinaryExpressionNode>(wrapped ? wrapped->expression : kept[index]);
            std::vector<std::string> written;
            std::shared_ptr<Expression> base, key;
            // an unread table is source the compiler kept after folding the reads of its constant fields, unless the
            // table was written into, which no folded table is
            if (declaration && NameOf(declaration->identifier) && !declaration->bExported && !declaration->bRetain && !declaration->type &&
                (!AsLiteral<TableLiteralNode>(declaration->value) || !m_unreadTables.contains(declaration.get()) || m_fieldWritten.contains(*NameOf(declaration->identifier))))
                written.push_back(*NameOf(declaration->identifier));
            else if (loop || whileLoop) {
                Writes(kept[index], written);
                // a local the loop body declares for itself is gone when the loop is
                if (m_deep) {
                    const auto free = FreeNames({kept[index]});
                    std::erase_if(written, [&](const std::string &name) { return !free.contains(name); });
                }
            }
            else if (m_deep && store && NameOf(store->left) && IsLocal(*NameOf(store->left)))
                written.push_back(*NameOf(store->left));
            else if (compound && NameOf(compound->left) && IsLocal(*NameOf(compound->left)))
                written.push_back(*NameOf(compound->left));
            else if (!(m_deep && store && Access(store->left, base, key) && NameOf(base) && IsLocal(*NameOf(base))))
                continue;
            for (; joinedFrom > index + 1; --joinedFrom) {
                const auto &joined = kept[joinedFrom - 1];
                ++joinStamp;
                if (const auto &names = m_walked.Of(joined)) {
                    for (const auto id : *names)
                        laterReaders[m_walked.Name(id)].emplace_back(joinStamp, joined);
                } else
                    laterReadAll.emplace_back(joinStamp, joined);
                if (LeavesLoop(std::span(&joined, 1)))
                    laterLeaving.emplace_back(joinStamp, joined);
            }
            const auto later = std::span(kept).subspan(index + 1);
            const auto indexPositions = [&] {
                if (std::exchange(positionsIndexed, true))
                    return;
                for (size_t at = 0; at <= index; ++at)
                    if (const auto earlier = NodeCast<VariableDeclarationNode>(kept[at]); earlier && NameOf(earlier->identifier))
                        declarationsOf[*NameOf(earlier->identifier)].push_back(at);
                    else if (const auto write = NodeCast<AssignmentStatementNode>(kept[at]); write && NameOf(write->left))
                        storesOf[*NameOf(write->left)].push_back(at);
            };
            const auto declaredAt = [&](const std::string &name) {
                indexPositions();
                return lastBefore(declarationsOf, name, index);
            };
            // where a local last took its value in this block ahead of the statement, and that value: a plain store starts a table over
            const auto valuedAt = [&](const std::string &name) -> std::pair<size_t, std::shared_ptr<Expression>> {
                constexpr size_t none = static_cast<size_t>(-1);
                const size_t at = declaredAt(name);
                if (const size_t back = m_deep ? lastBefore(storesOf, name, index) : none; back != none && (at == none || back > at)) {
                    const auto write = NodeCast<AssignmentStatementNode>(kept[back]);
                    return {back, DeclarationHoister::Mentions(write->right, name) ? nullptr : write->right};
                }
                if (at == none)
                    return {at, nullptr};
                const auto declared = NodeCast<VariableDeclarationNode>(kept[at]);
                return {at, declared ? declared->value : nullptr};
            };
            const auto read = [this](const std::string &name) {
                return [&name, this](const std::shared_ptr<Statement> &statement) { return statement && m_walked.Mentions(statement, name); };
            };
            const auto readPending = [&pending](const std::string &name) {
                return [&name, &pending](const std::shared_ptr<Statement> &statement) { return statement && pending.Mentions(statement, name); };
            };
            // a store is dead once a plain store that does not read it comes first; a declaration must go unmentioned, or
            // only lose its value to such a store
            bool clearsValue = false;
            const auto dead = [&](const std::string &name, const bool own) {
                const bool countsLeaving = !declaration && (!own || std::ranges::any_of(ownTest, readPending(name)));
                // only readers of the name, and loop exits where they count, decide anything; the rest pass untouched
                static const Joined none;
                const auto readers = laterReaders.find(name);
                const std::array<const Joined *, 3> lists{readers == laterReaders.end() ? &none : &readers->second, &laterReadAll,
                                                          countsLeaving ? &laterLeaving : &none};
                std::array<size_t, 3> cursor{lists[0]->size(), lists[1]->size(), lists[2]->size()};
                const auto advance = [&]() -> const std::shared_ptr<Statement> * {
                    uint32_t stamp = 0;
                    for (size_t list = 0; list < lists.size(); ++list)
                        if (cursor[list] > 0)
                            stamp = (std::max)(stamp, (*lists[list])[cursor[list] - 1].first);
                    const std::shared_ptr<Statement> *next = nullptr;
                    for (size_t list = 0; stamp != 0 && list < lists.size(); ++list)
                        if (cursor[list] > 0 && (*lists[list])[cursor[list] - 1].first == stamp)
                            next = &(*lists[list])[--cursor[list]].second;
                    return next;
                };
                while (const auto *next = advance()) {
                    const auto &statement = *next;
                    // names here are still per register: a local of the same name declared further in is another variable
                    if (m_deep && read(name)(statement) && !FreeOf(statement, name)) {
                        if (DeclaresName(statement, name))
                            break;
                        continue;
                    }
                    if (read(name)(statement)) {
                        if (!declaration) {
                            if (m_deep && Overwrites(statement, name))
                                return true;
                            // the block's own local, which every way through the statement stores over before reading
                            if (!m_deep || !own || std::ranges::any_of(ownTest, readPending(name)))
                                return false;
                            const auto [exposed, killed] = Exposure(std::span(&statement, 1), name);
                            if (exposed)
                                return false;
                            if (killed)
                                return true;
                            continue;
                        }
                        clearsValue = m_deep && declaration->value && Overwrites(statement, name) && std::ranges::none_of(ownTest, readPending(name));
                        return clearsValue;
                    }
                    // a `break` or `continue` ahead of the store reaches code that may read it, unless the local ends with this block
                    if (!declaration && (!own || std::ranges::any_of(ownTest, readPending(name))) && LeavesLoop(std::span(&statement, 1)))
                        return false;
                }
                if (!own && !declaration && m_deep)
                    return DeadPast(name, pending);
                return own && std::ranges::none_of(ownTest, readPending(name));
            };
            // the run starts at the first declaration of a local the statement stores into; one from further out must be
            // one no closure holds, its value ended by a later store in this block
            size_t from = index;
            bool live = false;
            {
                const auto *outerBlock = m_block;
                Decides(&kept);
                const Past past{m_past};
                for (const auto &name : written) {
                    if (loop && NameOf(loop->loopVariable) && name == *NameOf(loop->loopVariable))
                        continue;
                    const size_t at = declaration ? index : declaredAt(name);
                    const bool own = at != static_cast<size_t>(-1);
                    // a closure holding the local reads what the store leaves whenever it is called
                    if (!dead(name, own) || (!own && !m_deep) || (!declaration && !Uncaptured(kept, index, name))) {
                        live = true;
                        break;
                    }
                    if (own)
                        from = std::min(from, at);
                }
                // a field store into this block's own table, which nothing after it reaches but further field stores
                if (base) {
                    const std::string &table = *NameOf(base);
                    const auto [at, origin] = valuedAt(table);
                    const auto storesInto = [&](const std::shared_ptr<Statement> &statement) {
                        const auto write = NodeCast<AssignmentStatementNode>(statement);
                        std::shared_ptr<Expression> into, field;
                        return write && Access(write->left, into, field) && NameOf(into) && *NameOf(into) == table && !DeclarationHoister::Mentions(field, table) &&
                               !DeclarationHoister::Mentions(write->right, table);
                    };
                    const auto onlyStored = [&](const auto &statement) { return !read(table)(statement) || storesInto(statement); };
                    live = !origin || !AsLiteral<TableLiteralNode>(origin) || !storesInto(kept[index]) || !Uncaptured(kept, index, table) ||
                           !std::ranges::all_of(std::span(kept).subspan(at + 1, index - at - 1), onlyStored) || !std::ranges::all_of(later, onlyStored) ||
                           std::ranges::any_of(ownTest, readPending(table)) || (declaredAt(table) == static_cast<size_t>(-1) && !DeadPast(table, pending));
                    from = at;
                }
                Decides(outerBlock);
            }
            if (live)
                continue;
            // a table of this block the statement reads is followed from its constructor, so what it holds is known
            if (const auto &names = MentionedBy(kept[index]))
                for (const auto &name : *names)
                    if (const auto [at, origin] = valuedAt(name); at < from && AsLiteral<TableLiteralNode>(origin))
                        from = at;
            const Statements prefix = Statements(kept).first(from);
            Env env;
            int budget = 4096;
            const auto *outerBlock = m_block;
            Decides(&kept);
            const Past past{m_past};
            auto *outerEnv = std::exchange(m_env, &env);
            const auto *outerStraight = std::exchange(m_straight, &prefix);
            const bool outerExact = std::exchange(m_exact, true);
            Tables tables;
            if (!seeds)
                seeds = IndexSeeds(kept);
            SeedTablesBefore(kept, from, *seeds, tables);
            auto *outerTables = std::exchange(m_tables, &tables);
            boost::unordered_flat_set<std::string> lost;
            auto *outerLost = std::exchange(m_lost, &lost);
            bool ok = Simulate(std::span(kept).subspan(from, index - from), env, budget, false);
            m_exact = true;
            if (base) {
                // only stores ever reached the fresh table, so it has no metatable: the store runs nothing for a valid key and a
                // value that runs nothing; a run cut short knows no local's value past where it stopped
                const auto field = ok || key->nodeKind == ASTNodeKind::LiteralValue ? Evaluate(key) : std::nullopt;
                const auto *number = field ? std::get_if<double>(&*field) : nullptr;
                ok = field && !std::holds_alternative<std::monostate>(*field) && !(number && Fission::IsNaNDouble(*number)) &&
                     (Pure(store->right) || Evaluate(store->right));
            } else {
                ok = ok && Simulate(std::span(kept).subspan(index, 1), env, budget, false);
                ok = ok && m_exact;
            }
            m_lost = outerLost;
            m_tables = outerTables;
            m_env = outerEnv;
            m_straight = outerStraight;
            m_exact = outerExact;
            Decides(outerBlock);
            if (ok && clearsValue) {
                m_walked.Forget(kept[index].get());
                m_lastingReads.erase(kept[index].get());
                m_freeNames.Forget(kept[index].get());
                ForgetFacts(kept[index].get());
                declaration->value = nullptr;
            } else if (ok) {
                if (base)
                    m_fieldWritten.insert(*NameOf(base));
                m_walked.Forget(kept[index].get());
                m_lastingReads.erase(kept[index].get());
                m_freeNames.Forget(kept[index].get());
                ForgetFacts(kept[index].get());
                if (declaration && NameOf(declaration->identifier))
                    dropped.insert(*NameOf(declaration->identifier));
                kept.erase(kept.begin() + static_cast<std::ptrdiff_t>(index));
                --joinedFrom;
            }
        }
        m_dropped = outerDropped;
    }

    static bool Truthy(const Constant &value) {
        if (std::holds_alternative<std::monostate>(value))
            return false;
        if (const auto *boolean = std::get_if<bool>(&value))
            return *boolean;
        return true;
    }

    // `tostring` of a number as the VM prints it: shortest round-trip digits, fixed point while the dot sits in -5..21
    static std::string NumberText(const double number) {
        if (Fission::IsNaNDouble(number))
            return "nan";
        if (!Fission::IsFiniteDouble(number))
            return number < 0 ? "-inf" : "inf";
        const std::string sign = std::signbit(number) ? "-" : "";
        if (number == 0)
            return sign + "0";
        char raw[64];
        const auto printed = std::to_chars(raw, raw + sizeof(raw), std::fabs(number), std::chars_format::scientific).ptr;
        const std::string text(raw, printed);
        const auto e = text.find('e');
        std::string digits = text.substr(0, e);
        std::erase(digits, '.');
        while (digits.size() > 1 && digits.back() == '0')
            digits.pop_back();
        const int exponent = std::stoi(text.substr(e + 1));
        const int length = static_cast<int>(digits.size()), dot = exponent + 1;
        if (dot >= -5 && dot <= 21) {
            if (dot <= 0)
                return sign + "0." + std::string(-dot, '0') + digits;
            if (dot >= length)
                return sign + digits + std::string(dot - length, '0');
            return sign + digits.substr(0, dot) + "." + digits.substr(dot);
        }
        const int power = std::abs(dot - 1);
        return sign + digits.substr(0, 1) + (length > 1 ? "." + digits.substr(1) : "") + "e" + (dot - 1 < 0 ? "-" : "+") +
               (power < 10 ? "0" : "") + std::to_string(power);
    }

    // the number arithmetic coerces a string to; only plain decimal spellings, which every C library reads alike
    static std::optional<double> NumberOf(const Constant &value) {
        if (const auto *number = std::get_if<double>(&value))
            return *number;
        const auto *text = std::get_if<std::string>(&value);
        if (!text || text->empty())
            return std::nullopt;
        size_t at = *text->begin() == '-' || *text->begin() == '+' ? 1 : 0;
        size_t digits = 0;
        const auto run = [&] {
            for (; at < text->size() && (*text)[at] >= '0' && (*text)[at] <= '9'; ++at)
                ++digits;
        };
        run();
        if (at < text->size() && (*text)[at] == '.') {
            ++at;
            run();
        }
        if (!digits)
            return std::nullopt;
        if (at < text->size() && ((*text)[at] == 'e' || (*text)[at] == 'E')) {
            ++at;
            if (at < text->size() && ((*text)[at] == '-' || (*text)[at] == '+'))
                ++at;
            digits = 0;
            run();
            if (!digits)
                return std::nullopt;
        }
        return at == text->size() ? std::optional{std::strtod(text->c_str(), nullptr)} : std::nullopt;
    }

    // `t.k` and `t[k]`: the table and the key read
    static bool Access(const std::shared_ptr<Expression> &expression, std::shared_ptr<Expression> &base, std::shared_ptr<Expression> &key) {
        if (const auto index = NodeCast<IndexExpressionNode>(expression)) {
            base = index->left;
            key = index->right;
            return true;
        }
        if (const auto member = NodeCast<MemberExpressionNode>(expression); member && member->table) {
            base = member->table;
            key = member->key;
            return true;
        }
        return false;
    }

    // `name` leaves the expression other than as the subject of a length or a field read
    static bool Escapes(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto *own = NameOf(expression))
            return *own == name;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression); unary && unary->op == "#" && NameOf(unary->operand))
            return false;
        if (std::shared_ptr<Expression> base, key; Access(expression, base, key) && NameOf(base))
            return Escapes(key, name);
        bool escapes = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { escapes = escapes || Escapes(child, name); });
        return escapes;
    }

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        const auto id =
            expression && expression->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(expression) : nullptr;
        return id && id->identifier && !id->identifier->bIsGlobal ? &id->identifier->name : nullptr;
    }

    // the block a test is decided in, and how many evaluations deep the reads stand at a point before its end
    mutable const std::vector<std::shared_ptr<Statement>> *m_block = nullptr;
    mutable int m_past = 0;
    mutable std::unordered_map<std::string, bool> m_declared;
    // declarations junk removal took out of the block being decided, whose bindings the scopes still hold
    mutable const boost::unordered_flat_set<std::string> *m_dropped = nullptr;
    struct Past {
        int &depth;
        explicit Past(int &depth) : depth(++depth) {}
        ~Past() { --depth; }
    };
    void Decides(const std::vector<std::shared_ptr<Statement>> *block) const {
        m_block = block;
        m_declared.clear();
    }

    // a block that leaves no `return` or `break` stranded and declares no local a later statement of its enclosing block
    // names runs the same as part of that block
    static bool Splices(const std::vector<std::shared_ptr<Statement>> &block, const std::span<const std::shared_ptr<Statement>> after) {
        for (const auto &statement : block)
            if (statement && (statement->nodeKind == ASTNodeKind::ReturnExpression || statement->nodeKind == ASTNodeKind::BreakStatement ||
                              statement->nodeKind == ASTNodeKind::ContinueStatement))
                return false;
        if (!NeedsScope(block))
            return true;
        for (const auto &statement : after) {
            if (!statement)
                continue;
            const auto names = DeclarationHoister::MentionedNames(statement);
            if (!names)
                return false;
            for (const auto &name : *names)
                if (std::ranges::any_of(block, [&](const std::shared_ptr<Statement> &inner) { return DeclaresName(inner, name); }))
                    return false;
        }
        return true;
    }

    static bool DeclaresName(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
        const auto among = [&](const std::shared_ptr<Expression> &target) {
            if (const auto *single = NameOf(target))
                return *single == name;
            bool found = false;
            ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) { found = found || (NameOf(child) && *NameOf(child) == name); });
            return found;
        };
        switch (subject->nodeKind) {
        case ASTNodeKind::VariableDeclaration:
            return among(std::static_pointer_cast<VariableDeclarationNode>(subject)->identifier);
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(subject);
            return function->bIsLocalDeclaration && function->functionName == name;
        }
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(subject);
            return call->bIsLocalDeclaration && std::ranges::any_of(call->rets, among);
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(subject);
            return call->bIsLocalDeclaration && std::ranges::any_of(call->rets, among);
        }
        default:
            return false;
        }
    }

    // how many statements of a block being walked declare each name, counted as the block grows; an erase moves the last
    // statement counted, which starts the count over
    struct DeclarationCounts {
        size_t counted = 0;
        const Statement *last = nullptr;
        boost::unordered_flat_map<std::string, uint32_t> names;
        // per name, the positions of the statements that declare it or may write it, and of those a forward run starts at
        size_t indexed = 0;
        const Statement *lastIndexed = nullptr;
        boost::unordered_flat_map<std::string, std::vector<uint32_t>> writers, starts;
        std::vector<uint32_t> closures;
    };
    static void ResetWriters(DeclarationCounts &index) {
        index.indexed = 0;
        index.lastIndexed = nullptr;
        index.writers.clear();
        index.starts.clear();
        index.closures.clear();
    }
    void ForgetFacts(const Statement *statement) const {
        const auto found = m_facts.find(statement);
        if (found == m_facts.end())
            return;
        if (const auto *block = found->second.indexedIn)
            if (const auto counts = m_declarationCounts.find(block); counts != m_declarationCounts.end())
                ResetWriters(counts->second);
        m_facts.erase(found);
    }
    // the writer index of the block being decided, brought up to its statements; null when `straight` is not that block
    const DeclarationCounts *WriterIndex(const Statements straight) const {
        if (!m_block || straight.data() != m_block->data() || straight.size() > m_block->size())
            return nullptr;
        const auto found = m_declarationCounts.find(m_block);
        if (found == m_declarationCounts.end())
            return nullptr;
        auto &index = found->second;
        const auto &block = *m_block;
        if (index.indexed > block.size() || (index.indexed && block[index.indexed - 1].get() != index.lastIndexed))
            ResetWriters(index);
        std::vector<std::string> names;
        for (; index.indexed < block.size(); ++index.indexed) {
            const auto &statement = block[index.indexed];
            if (!statement)
                continue;
            const auto position = static_cast<uint32_t>(index.indexed);
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement); declaration && NameOf(declaration->identifier))
                index.starts[*NameOf(declaration->identifier)].push_back(position);
            else if (const auto write = NodeCast<AssignmentStatementNode>(statement); write && NameOf(write->left))
                index.starts[*NameOf(write->left)].push_back(position);
            names.clear();
            DeclaredNames(statement, names);
            const auto &facts = FactsOf(statement);
            facts.indexedIn = m_block;
            if (facts.closure)
                index.closures.push_back(position);
            names.insert(names.end(), facts.writes.begin(), facts.writes.end());
            std::ranges::sort(names);
            const auto [first, last] = std::ranges::unique(names);
            names.erase(first, last);
            for (const auto &each : names)
                index.writers[each].push_back(position);
        }
        index.lastIndexed = block.empty() ? nullptr : block.back().get();
        return &index;
    }
    mutable boost::unordered_flat_map<const std::vector<std::shared_ptr<Statement>> *, DeclarationCounts> m_declarationCounts;

    // the names `DeclaresName` holds for
    static void DeclaredNames(const std::shared_ptr<Statement> &statement, std::vector<std::string> &names) {
        if (!statement)
            return;
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
        const auto among = [&](const std::shared_ptr<Expression> &target) {
            if (const auto *single = NameOf(target)) {
                names.push_back(*single);
                return;
            }
            ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) {
                if (const auto *name = NameOf(child))
                    names.push_back(*name);
            });
        };
        switch (subject->nodeKind) {
        case ASTNodeKind::VariableDeclaration:
            among(std::static_pointer_cast<VariableDeclarationNode>(subject)->identifier);
            break;
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto function = std::static_pointer_cast<FunctionDeclarationNode>(subject);
            if (function->bIsLocalDeclaration)
                names.push_back(function->functionName);
            break;
        }
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(subject);
            if (call->bIsLocalDeclaration)
                std::ranges::for_each(call->rets, among);
            break;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(subject);
            if (call->bIsLocalDeclaration)
                std::ranges::for_each(call->rets, among);
            break;
        }
        default:
            break;
        }
    }

    // the statements of `m_block` that declare `name`
    size_t Declarations(const std::string &name) const {
        const auto found = m_declarationCounts.find(m_block);
        if (found == m_declarationCounts.end())
            return static_cast<size_t>(std::ranges::count_if(*m_block, [&](const auto &statement) { return DeclaresName(statement, name); }));
        auto &index = found->second;
        const auto &block = *m_block;
        if (index.counted > block.size() || (index.counted && block[index.counted - 1].get() != index.last)) {
            index.counted = 0;
            index.names.clear();
        }
        std::vector<std::string> declared;
        for (; index.counted < block.size(); ++index.counted) {
            declared.clear();
            DeclaredNames(block[index.counted], declared);
            std::ranges::sort(declared);
            const auto [first, last] = std::ranges::unique(declared);
            declared.erase(first, last);
            for (const auto &each : declared)
                ++index.names[each];
        }
        index.last = index.counted ? block[index.counted - 1].get() : nullptr;
        const auto counted = index.names.find(name);
        return counted == index.names.end() ? 0 : counted->second;
    }

    // a read at a point before the block's end may see an earlier local than the one the scopes hold under its name
    bool Redeclared(const std::string &name) const {
        if (!m_past || !m_block)
            return false;
        const auto [it, inserted] = m_declared.try_emplace(name, false);
        if (inserted) {
            // one declaration and no outer local of the name: a local read before it could only be a global
            const auto count = Declarations(name) + (m_dropped && m_dropped->contains(name) ? 1 : 0);
            const auto depths = m_depths.find(name);
            it->second = count > 1 || (count == 1 && (!m_deep || depths == m_depths.end() || depths->second.size() != 1));
        }
        return it->second;
    }

    // a local, though maybe one a read before the block's end cannot pin down
    bool IsLocal(const std::string &name) const {
        return m_depths.contains(name) && !m_depths.at(name).empty();
    }

    const Binding *Find(const std::string &name) const {
        if (Redeclared(name))
            return nullptr;
        const auto depths = m_depths.find(name);
        if (depths == m_depths.end() || depths->second.empty())
            return nullptr;
        return &m_scopes[depths->second.back()].at(name);
    }

    void Bind(const std::shared_ptr<Expression> &target, std::optional<Constant> value = std::nullopt, const bool fixed = false, const bool number = false) {
        if (const auto *name = NameOf(target)) {
            Declare(*name, Binding{std::move(value), fixed, std::nullopt, number});
            return;
        }
        ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) { Bind(child); });
    }

    // the values one test's parts evaluate to while it is decided, nothing changing meanwhile; a run forward from inside
    // it sees other statements, so only evaluations in the context the test was decided in are kept
    struct EvaluateMemo {
        const Statements *straight;
        int forwardDepth, past;
        const std::vector<std::shared_ptr<Statement>> *walking, *block;
        size_t enclosing;
        const boost::unordered_flat_set<std::string> *carried, *testWrites;
        RunClosures *runClosures;
        const std::string *anchor;
        bool exact;
        Env *env;
        Tables *tables;
        boost::unordered_flat_set<std::string> *lost;
        // pinned, so a node freed meanwhile cannot hand its address to another
        boost::unordered_flat_map<std::pair<const Expression *, bool>, std::pair<std::shared_ptr<Expression>, std::optional<Constant>>> values{};
        bool operator==(const EvaluateMemo &other) const {
            return straight == other.straight && forwardDepth == other.forwardDepth && past == other.past && walking == other.walking && block == other.block &&
                   enclosing == other.enclosing && carried == other.carried && testWrites == other.testWrites && runClosures == other.runClosures &&
                   anchor == other.anchor && exact == other.exact && env == other.env && tables == other.tables && lost == other.lost;
        }
    };
    mutable EvaluateMemo *m_evaluateMemo = nullptr;
    EvaluateMemo EvaluateContext() const {
        return {m_straight, m_forwardDepth, m_past, m_walking, m_block, m_enclosing.size(), m_carriedWrites, m_testWrites, m_runClosures, m_anchor, m_exact, m_env, m_tables, m_lost};
    }

    std::optional<Constant> Evaluate(const std::shared_ptr<Expression> &expression) const {
        if (!m_evaluateMemo || !expression || !(EvaluateContext() == *m_evaluateMemo))
            return EvaluateFresh(expression);
        const std::pair key{static_cast<const Expression *>(expression.get()), m_inValue};
        if (const auto found = m_evaluateMemo->values.find(key); found != m_evaluateMemo->values.end())
            return found->second.second;
        auto value = EvaluateFresh(expression);
        m_evaluateMemo->values.try_emplace(key, expression, value);
        return value;
    }

    std::optional<Constant> EvaluateFresh(const std::shared_ptr<Expression> &expression) const {
        auto value = EvaluatePlain(expression);
        if (!value && !m_classNames.empty() && expression && MentionsClass(expression)) {
            int steps = kClassSteps;
            ClassFrame frame;
            if (Replay(expression, frame, steps))
                if (const auto result = ClassValueOf(expression, frame, steps))
                    if (const auto *constant = std::get_if<Constant>(&*result))
                        value = *constant;
        }
        return value;
    }

    std::optional<Constant> EvaluatePlain(const std::shared_ptr<Expression> &expression) const {
        if (!expression || !m_decide)
            return std::nullopt;
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return Constant{literal->value};
        if (const auto literal = AsLiteral<StringLiteralNode>(expression))
            return Constant{literal->value};
        if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
            return Constant{literal->value};
        if (AsLiteral<NilLiteralNode>(expression))
            return Constant{std::monostate{}};
        if (const auto *name = NameOf(expression)) {
            if (m_carriedWrites && m_carriedWrites->contains(*name))
                return std::nullopt;
            if (m_env)
                if (const auto it = m_env->find(*name); it != m_env->end())
                    return it->second;
            const auto *binding = Find(*name);
            if (binding && binding->value)
                return binding->value;
            if (!m_straight || (m_runClosures && std::ranges::any_of(m_runClosures->statements, [&](const auto &closure) {
                                    return m_mentions ? m_mentions->Mentions(closure, *name) : DeclarationHoister::Mentions(closure, *name);
                                })))
                return std::nullopt;
            // what the block stored before a forward run began knows nothing of the run's own state
            if (m_lost && m_lost->contains(*name))
                return std::nullopt;
            auto *env = std::exchange(m_env, nullptr);
            auto *tables = std::exchange(m_tables, nullptr);
            auto *lost = std::exchange(m_lost, nullptr);
            auto value = Current(*name);
            m_env = env;
            m_tables = tables;
            m_lost = lost;
            return value;
        }
        if (std::shared_ptr<Expression> base, index; Access(expression, base, index)) {
            if (m_inValue)
                return std::nullopt;
            const auto *table = NameOf(base);
            const auto *binding = table ? Find(*table) : nullptr;
            auto literal = table ? TableOf(*table, binding) : nullptr;
            const auto key = literal ? Evaluate(index) : std::nullopt;
            return key ? Field(*literal, *key) : std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            // a constructor of constant, non-nil, positional entries has no border but its count
            std::shared_ptr<TableLiteralNode> table = unary->op == "#" ? AsLiteral<TableLiteralNode>(unary->operand) : nullptr;
            const auto *straight = m_straight;
            if (const auto *name = unary->op == "#" && !table && !m_inValue ? NameOf(unary->operand) : nullptr) {
                // a sealed local's entries were evaluated where the table was built
                table = TableOf(*name, Find(*name));
                if (table)
                    straight = nullptr;
            }
            if (table) {
                const auto *outer = std::exchange(m_straight, straight);
                auto *env = straight ? m_env : nullptr;
                std::swap(env, m_env);
                const auto border = Border(*table);
                m_straight = outer;
                m_env = env;
                return border ? std::optional{Constant{*border}} : std::nullopt;
            }
            const auto operand = Evaluate(unary->operand);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return Constant{!Truthy(*operand)};
            if (const auto *number = std::get_if<double>(&*operand); number && unary->op == "-")
                return Constant{-*number};
            if (const auto *text = std::get_if<std::string>(&*operand); text && unary->op == "#")
                return Constant{static_cast<double>(text->size())};
            return std::nullopt;
        }
        if (const auto choice = NodeCast<IfExpressionNode>(expression)) {
            const auto condition = Evaluate(choice->condition);
            return condition ? Evaluate(Truthy(*condition) ? choice->thenExpr : choice->elseExpr) : std::nullopt;
        }
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return std::nullopt;
        const auto left = Evaluate(binary->left);
        if (!left)
            return Bounded(*binary);
        if (binary->op == "and")
            return Truthy(*left) ? Evaluate(binary->right) : left;
        if (binary->op == "or")
            return Truthy(*left) ? left : Evaluate(binary->right);
        const auto right = Evaluate(binary->right);
        if (!right)
            return Bounded(*binary);
        const auto *a = std::get_if<double>(&*left), *b = std::get_if<double>(&*right);
        const auto &op = binary->op;
        // arithmetic reads a numeric string as its number; comparison never does
        if (const auto x = NumberOf(*left), y = NumberOf(*right); x && y) {
            if (op == "+")
                return Constant{*x + *y};
            if (op == "-")
                return Constant{*x - *y};
            if (op == "*")
                return Constant{*x * *y};
            if (op == "/")
                return Constant{*x / *y};
            if (op == "//")
                return Constant{std::floor(*x / *y)};
            if (op == "%")
                return Constant{*x - std::floor(*x / *y) * *y};
            if (op == "^")
                return Constant{std::pow(*x, *y)};
        }
        // NaN is tested by its bits: under -ffast-math the comparisons below may assume it away
        if (a && b && (Fission::IsNaNDouble(*a) || Fission::IsNaNDouble(*b)) &&
            (op == "<" || op == "<=" || op == ">" || op == ">=" || op == "==" || op == "~="))
            return Constant{op == "~="};
        if (a && b) {
            if (op == "<")
                return Constant{*a < *b};
            if (op == "<=")
                return Constant{*a <= *b};
            if (op == ">")
                return Constant{*a > *b};
            if (op == ">=")
                return Constant{*a >= *b};
        }
        const auto *s = std::get_if<std::string>(&*left), *t = std::get_if<std::string>(&*right);
        if ((s || a) && (t || b) && op == "..")
            return Constant{(s ? *s : NumberText(*a)) + (t ? *t : NumberText(*b))};
        // strings order bytewise, as memcmp does
        if (s && t && (op == "<" || op == "<=" || op == ">" || op == ">=")) {
            const int order = s->compare(*t);
            return Constant{op == "<" ? order < 0 : op == "<=" ? order <= 0 : op == ">" ? order > 0 : order >= 0};
        }
        // primitives compare by value and never reach __eq
        if (binary->op == "==" || binary->op == "~=")
            return Constant{(*left == *right) == (binary->op == "==")};
        return std::nullopt;
    }

    // local classes declared once whose name nothing else binds or writes: what a call on them gives follows from their bodies
    boost::unordered_flat_set<std::string> m_classNames;
    // locals some store gives a class instance or another such local
    boost::unordered_flat_set<std::string> m_instanceNames;
    mutable std::unordered_map<const Expression *, bool> m_mentionsClass;
    mutable bool m_replaying = false;
    mutable const boost::unordered_flat_set<std::string> *m_replayUnknown = nullptr;
    static constexpr size_t kReplaySpan = 256;
    static constexpr int kClassSteps = 512;

    struct ClassInstance;
    // a table literal of inert entries: only its identity and truthiness are known
    struct FreshTable {};
    using ClassValue = std::variant<Constant, std::shared_ptr<ClassInstance>, std::shared_ptr<FreshTable>>;
    struct ClassInstance {
        const ClassDeclarationNode *cls;
        std::unordered_map<std::string, ClassValue> fields;
    };
    using ClassFrame = std::unordered_map<std::string, ClassValue>;

    void CollectClasses(const std::vector<std::shared_ptr<Statement>> &statements) {
        std::unordered_map<std::string, int> declared;
        boost::unordered_flat_set<std::string> written;
        std::vector<std::pair<std::string, std::shared_ptr<Expression>>> stores;
        bool environment = false;
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        const std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (const auto *name = NameOf(node); name && (*name == "_G" || *name == "getfenv" || *name == "setfenv"))
                environment = true;
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                written.insert(function->functionName);
                for (const auto &[_, argument] : function->argumentsNames)
                    if (const auto *name = argument ? NameOf(argument->argumentName) : nullptr)
                        written.insert(*name);
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
            }
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) {
            if (!node)
                return;
            if (const auto cls = NodeCast<ClassDeclarationNode>(node))
                ++declared[cls->className];
            if (std::shared_ptr<Expression> target, value; StoreOf(node, target, value) && value)
                if (const auto *name = NameOf(target))
                    stores.emplace_back(*name, value);
            std::vector<std::string> names;
            Writes(node, names);
            written.insert(names.begin(), names.end());
            const auto wrapped = NodeCast<ExpressionStatementNode>(node);
            const auto compound = wrapped ? NodeCast<CompoundBinaryExpressionNode>(wrapped->expression) : NodeCast<CompoundBinaryExpressionNode>(node);
            const auto assignment = NodeCast<AssignmentStatementNode>(node);
            if (const auto target = assignment ? assignment->left : compound ? compound->left : nullptr) {
                const auto global = [&](const std::shared_ptr<Expression> &child) {
                    if (const auto id = child && child->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(child) : nullptr;
                        id && id->identifier && id->identifier->bIsGlobal)
                        written.insert(id->identifier->name);
                };
                global(target);
                if (target->nodeKind != ASTNodeKind::MemberExpression && target->nodeKind != ASTNodeKind::IndexExpression)
                    ForEachSubExpression(target, global);
            }
            if (const auto declaration = NodeCast<VariableDeclarationNode>(node)) {
                if (const auto *name = NameOf(declaration->identifier))
                    written.insert(*name);
                ForEachSubExpression(declaration->identifier, [&](const std::shared_ptr<Expression> &child) {
                    if (const auto *name = NameOf(child))
                        written.insert(*name);
                });
            }
            if (const auto loop = NodeCast<ForNumericNode>(node))
                if (const auto *name = NameOf(loop->loopVariable))
                    written.insert(*name);
            if (const auto loop = NodeCast<ForGeneralNode>(node))
                for (const auto &variable : loop->loopVariables)
                    if (const auto *name = NameOf(variable))
                        written.insert(*name);
            if (const auto inner = AsExpression(node))
                expression(inner);
            ForEachStatementExpression(node, expression);
            ForEachChildBlock(node, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &child : body)
                    statement(child);
            });
        };
        for (const auto &node : statements)
            statement(node);
        for (const auto &[name, count] : declared)
            if (count == 1 && !written.contains(name))
                m_classNames.insert(name);
        // a global class is only as fixed as the environment nothing reaches by name
        if (environment)
            for (const auto &node : statements)
                if (const auto cls = NodeCast<ClassDeclarationNode>(node); cls && !cls->bLocal)
                    m_classNames.erase(cls->className);
        if (m_classNames.empty())
            return;
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto &[name, value] : stores) {
                if (m_instanceNames.contains(name) || m_classNames.contains(name))
                    continue;
                m_mentionsClass.clear();
                m_mentionsClass.clear();
                if (MentionsClass(value))
                    grew = m_instanceNames.insert(name).second || grew;
            }
        }
        m_mentionsClass.clear();
    }

    bool MentionsClass(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
            return false;
        if (const auto known = m_mentionsClass.find(expression.get()); known != m_mentionsClass.end())
            return known->second;
        bool mentions = false;
        if (const auto *name = ClassNameOf(expression))
            mentions = m_classNames.contains(*name) || m_instanceNames.contains(*name);
        else if (expression->nodeKind != ASTNodeKind::FunctionDeclarationNode)
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { mentions = mentions || MentionsClass(child); });
        m_mentionsClass.emplace(expression.get(), mentions);
        return mentions;
    }

    // a global class reads by name as the class: CollectClasses keeps only those nothing rebinds
    const std::string *ClassNameOf(const std::shared_ptr<Expression> &expression) const {
        if (const auto *name = NameOf(expression))
            return name;
        const auto id = expression && expression->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(expression) : nullptr;
        return id && id->identifier && id->identifier->bIsGlobal && m_classNames.contains(id->identifier->name) ? &id->identifier->name : nullptr;
    }

    const ClassDeclarationNode *ClassNamed(const std::shared_ptr<Expression> &expression, const ClassFrame &frame) const {
        const auto *name = ClassNameOf(expression);
        if (!name || frame.contains(*name) || !m_classNames.contains(*name))
            return nullptr;
        const auto *binding = Find(*name);
        return binding ? binding->cls : nullptr;
    }

    const FunctionDeclarationNode *MethodOf(const ClassDeclarationNode *cls, const std::string &name) const {
        for (int depth = 0; cls && depth < 16; ++depth) {
            for (const auto &method : cls->methods)
                if (method && method->functionName == name)
                    return method.get();
            cls = cls->superclass ? ClassNamed(cls->superclass, {}) : nullptr;
        }
        return nullptr;
    }

    static bool HasField(const ClassDeclarationNode *cls, const std::string &name, const DeadArmPruner &self) {
        for (int depth = 0; cls && depth < 16; ++depth) {
            if (std::ranges::contains(cls->propertyNames, name) || std::ranges::contains(cls->privatePropertyNames, name))
                return true;
            cls = cls->superclass ? self.ClassNamed(cls->superclass, {}) : nullptr;
        }
        return false;
    }

    static bool ClassTruthy(const ClassValue &value) {
        const auto *constant = std::get_if<Constant>(&value);
        return !constant || Truthy(*constant);
    }

    std::optional<ClassValue> Invoke(const FunctionDeclarationNode *function, std::vector<ClassValue> arguments, int &steps) const {
        if (!function || !function->lpFunctionBody || function->bIsVarArg || --steps < 0)
            return std::nullopt;
        ClassFrame frame;
        for (int32_t index = 0; index < function->argumentCount; ++index) {
            const auto argument = function->argumentsNames.find(index);
            const auto *name = argument != function->argumentsNames.end() && argument->second ? NameOf(argument->second->argumentName) : nullptr;
            if (!name)
                return std::nullopt;
            frame[*name] = static_cast<size_t>(index) < arguments.size() ? arguments[static_cast<size_t>(index)] : ClassValue{Constant{}};
        }
        for (const auto &statement : function->lpFunctionBody->body) {
            if (!statement || statement->nodeKind == ASTNodeKind::Comment)
                continue;
            if (const auto ret = NodeCast<ReturnStatementNode>(statement)) {
                if (ret->returnValues.empty())
                    return ClassValue{Constant{}};
                // a call ClassValueOf follows invokes a method of one return value or builds one instance
                const auto &only = ret->returnValues.front();
                const bool call = only && (only->nodeKind == ASTNodeKind::CallExpression || only->nodeKind == ASTNodeKind::MethodCallExpression);
                if (ret->returnValues.size() != 1 || (Multiple(only) && !call))
                    return std::nullopt;
                return ClassValueOf(only, frame, steps);
            }
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                const auto *name = NameOf(declaration->identifier);
                auto value = declaration->value ? ClassValueOf(declaration->value, frame, steps) : std::optional{ClassValue{Constant{}}};
                if (!name || !value)
                    return std::nullopt;
                frame[*name] = std::move(*value);
                continue;
            }
            const auto store = NodeCast<AssignmentStatementNode>(statement);
            if (!store || store->nodeKind != ASTNodeKind::AssignmentStatement)
                return std::nullopt;
            auto value = ClassValueOf(store->right, frame, steps);
            if (!value)
                return std::nullopt;
            if (const auto *name = NameOf(store->left); name && frame.contains(*name)) {
                frame[*name] = std::move(*value);
                continue;
            }
            const auto member = NodeCast<MemberExpressionNode>(store->left);
            const auto key = member && member->table ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            const auto target = key ? ClassValueOf(member->table, frame, steps) : std::nullopt;
            const auto *instance = target ? std::get_if<std::shared_ptr<ClassInstance>>(&*target) : nullptr;
            if (!instance || !HasField((*instance)->cls, key->value, *this))
                return std::nullopt;
            (*instance)->fields[key->value] = std::move(*value);
        }
        return ClassValue{Constant{}};
    }

    static bool HoldsExpression(const std::shared_ptr<Statement> &statement, const Expression *target) {
        bool found = false;
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression || found)
                return;
            if (expression.get() == target) {
                found = true;
                return;
            }
            ForEachSubExpression(expression, visit);
        };
        if (statement) {
            ForEachStatementExpression(statement, visit);
            if (const auto expression = AsExpression(statement))
                visit(expression);
        }
        return found;
    }

    // a table a local held before the call currently evaluating its argument, ignoring that call's own mention
    std::shared_ptr<TableLiteralNode> ArgumentTable(const std::string &name, const Expression *origin) const {
        if (!m_straight)
            return nullptr;
        for (auto it = m_straight->rbegin(); it != m_straight->rend(); ++it) {
            const auto &statement = *it;
            if (!statement || !m_walked.Mentions(statement, name))
                continue;
            if (origin && HoldsExpression(statement, origin))
                continue;
            return StoredTable(statement, name);
        }
        return nullptr;
    }

    std::optional<ClassValue> Construct(const ClassDeclarationNode *cls, const std::vector<std::shared_ptr<Expression>> &arguments, ClassFrame &frame, int &steps,
                                        const Expression *origin = nullptr) const {
        auto instance = std::make_shared<ClassInstance>(ClassInstance{cls, {}});
        if (const auto *init = MethodOf(cls, "__init")) {
            std::vector<ClassValue> values{instance};
            for (const auto &argument : arguments) {
                auto value = ClassValueOf(argument, frame, steps);
                if (!value || Multiple(argument))
                    return std::nullopt;
                values.push_back(std::move(*value));
            }
            if (!Invoke(init, std::move(values), steps))
                return std::nullopt;
            return ClassValue{instance};
        }
        if (arguments.empty())
            return ClassValue{instance};
        auto table = arguments.size() == 1 ? AsLiteral<TableLiteralNode>(arguments.front()) : nullptr;
        if (!table && arguments.size() == 1)
            if (const auto *name = NameOf(arguments.front()); name && !m_classNames.contains(*name)) {
                table = TableOf(*name, Find(*name));
                if (!table)
                    table = ArgumentTable(*name, origin);
            }
        if (!table)
            return std::nullopt;
        bool known = true;
        ForEachSubExpression(table, [&](const std::shared_ptr<Expression> &entry) {
            const auto pair = NodeCast<BinaryExpressionNode>(entry);
            const auto *name = pair && pair->op == "=" && pair->nodeKind == ASTNodeKind::BinaryExpression ? NameOf(pair->left) : nullptr;
            std::optional<std::string> key = name ? std::optional{*name} : std::nullopt;
            if (const auto member = pair && pair->op == "=" ? NodeCast<MemberExpressionNode>(pair->left) : nullptr; member && !member->table)
                if (const auto text = AsLiteral<StringLiteralNode>(member->key))
                    key = text->value;
            auto value = key ? ClassValueOf(pair->right, frame, steps) : std::nullopt;
            if (!value || !HasField(cls, *key, *this)) {
                known = false;
                return;
            }
            instance->fields[*key] = std::move(*value);
        });
        return known ? std::optional{ClassValue{instance}} : std::nullopt;
    }

    std::optional<ClassValue> Metamethod(const char *event, const ClassValue &left, const ClassValue &right, int &steps) const {
        const auto *a = std::get_if<std::shared_ptr<ClassInstance>>(&left);
        const auto *b = std::get_if<std::shared_ptr<ClassInstance>>(&right);
        const auto *method = a ? MethodOf((*a)->cls, event) : nullptr;
        if (!method && b)
            method = MethodOf((*b)->cls, event);
        return method ? Invoke(method, {left, right}, steps) : std::nullopt;
    }

    // a declaration, a plain assignment, or a call statement storing its one result: `local x = f()` before declarations are hoisted
    static bool StoreOf(const std::shared_ptr<Statement> &node, std::shared_ptr<Expression> &target, std::shared_ptr<Expression> &value) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(node)) {
            target = declaration->identifier;
            value = declaration->value;
            return true;
        }
        if (const auto store = NodeCast<AssignmentStatementNode>(node); store && store->nodeKind == ASTNodeKind::AssignmentStatement) {
            target = store->left;
            value = store->right;
            return true;
        }
        const auto wrapped = NodeCast<ExpressionStatementNode>(node);
        const auto call = wrapped ? NodeCast<CallExpressionNode>(wrapped->expression) : nullptr;
        const auto method = wrapped && !call ? NodeCast<NameCallExpressionNode>(wrapped->expression) : nullptr;
        const auto &rets = call && call->nodeKind == ASTNodeKind::CallExpression ? call->rets : method ? method->rets : decltype(method->rets){};
        if (rets.size() != 1)
            return false;
        target = rets.front();
        value = wrapped->expression;
        return true;
    }

    // runs the block's statements since the instances `expression` reads were stored, into one frame so identity holds
    bool Replay(const std::shared_ptr<Expression> &expression, ClassFrame &frame, int &steps) const {
        boost::unordered_flat_set<std::string> wanted;
        const std::function<void(const std::shared_ptr<Expression> &)> collect = [&](const std::shared_ptr<Expression> &node) {
            if (const auto *name = NameOf(node)) {
                if (m_instanceNames.contains(*name))
                    wanted.insert(*name);
            } else if (node && node->nodeKind != ASTNodeKind::FunctionDeclarationNode)
                ForEachSubExpression(node, collect);
        };
        collect(expression);
        if (wanted.empty())
            return true;
        if (!m_straight || m_replaying)
            return false;
        const auto &span = *m_straight;
        size_t start = span.size();
        for (const auto &name : wanted) {
            size_t at = span.size();
            while (at-- > 0)
                if (std::shared_ptr<Expression> target, value; StoreOf(span[at], target, value) && NameOf(target) && *NameOf(target) == name)
                    break;
            if (at >= span.size())
                return false;
            start = std::min(start, at);
        }
        if (span.size() - start > kReplaySpan)
            return false;
        // names the span binds or loses track of: a binding found outside the span says nothing of them
        boost::unordered_flat_set<std::string> unknown, tables;
        for (size_t at = start; at < span.size(); ++at)
            if (const auto declaration = NodeCast<VariableDeclarationNode>(span[at])) {
                if (const auto *name = NameOf(declaration->identifier))
                    unknown.insert(*name);
                ForEachSubExpression(declaration->identifier, [&](const std::shared_ptr<Expression> &child) {
                    if (const auto *name = NameOf(child))
                        unknown.insert(*name);
                });
            }
        m_replaying = true;
        const auto *outerUnknown = std::exchange(m_replayUnknown, &unknown);
        struct Reset {
            bool &flag;
            const boost::unordered_flat_set<std::string> *&set;
            const boost::unordered_flat_set<std::string> *saved;
            ~Reset() {
                flag = false;
                set = saved;
            }
        } reset{m_replaying, m_replayUnknown, outerUnknown};
        const auto tracked = [&](const std::string &name) { return frame.contains(name) || m_instanceNames.contains(name) || tables.contains(name); };
        const auto mentionsTracked = [&](const std::shared_ptr<Expression> &node) {
            bool found = false;
            const std::function<void(const std::shared_ptr<Expression> &)> walk = [&](const std::shared_ptr<Expression> &child) {
                if (const auto *name = NameOf(child))
                    found = found || tracked(*name);
                else if (child)
                    ForEachSubExpression(child, walk);
            };
            walk(node);
            return found;
        };
        // a call no instance reaches, handed only values: `print(p.x)`; a tracked receiver runs the method on the frame
        const auto passesValues = [&](const std::shared_ptr<Statement> &node) {
            const auto wrapped = NodeCast<ExpressionStatementNode>(node);
            const auto call = wrapped ? NodeCast<CallExpressionNode>(wrapped->expression) : nullptr;
            const auto method = wrapped && !call ? NodeCast<NameCallExpressionNode>(wrapped->expression) : nullptr;
            if (call && call->nodeKind == ASTNodeKind::CallExpression && call->rets.empty() && !mentionsTracked(call->callee))
                return std::ranges::all_of(call->arguments, [&](const std::shared_ptr<Expression> &argument) {
                    const auto passed = Multiple(argument) ? std::nullopt : ClassValueOf(argument, frame, steps);
                    return passed && !std::holds_alternative<std::shared_ptr<ClassInstance>>(*passed);
                });
            return method && method->rets.empty() && mentionsTracked(method->calledOn) && ClassValueOf(wrapped->expression, frame, steps).has_value();
        };
        for (size_t at = start; at < span.size(); ++at) {
            const auto &node = span[at];
            if (!node || node->nodeKind == ASTNodeKind::Comment)
                continue;
            const auto &mentioned = MentionedBy(node);
            if (!mentioned)
                return false;
            if (!std::ranges::any_of(*mentioned, tracked))
                continue;
            if (HasNestedClosure(node))
                return false;
            std::shared_ptr<Expression> target, value;
            if (!StoreOf(node, target, value)) {
                if (!passesValues(node))
                    return false;
                continue;
            }
            if (const auto *name = NameOf(target)) {
                frame.erase(*name);
                tables.erase(*name);
                unknown.insert(*name);
                // a fresh table of untracked entries is no instance and nothing stored in it reaches one
                if (const auto table = AsLiteral<TableLiteralNode>(value); table && !mentionsTracked(value)) {
                    tables.insert(*name);
                    continue;
                }
                if (auto result = value ? ClassValueOf(value, frame, steps) : std::optional{ClassValue{Constant{}}})
                    frame[*name] = std::move(*result);
                else if (mentionsTracked(value))
                    return false;
                continue;
            }
            std::shared_ptr<Expression> base, index;
            if (!Access(target, base, index))
                return false;
            if (const auto *name = NameOf(base); name && tables.contains(*name) && !mentionsTracked(index) && !mentionsTracked(value))
                continue;
            const auto member = NodeCast<MemberExpressionNode>(target);
            const auto key = member && member->table ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            const auto object = key ? ClassValueOf(member->table, frame, steps) : std::nullopt;
            const auto *instance = object ? std::get_if<std::shared_ptr<ClassInstance>>(&*object) : nullptr;
            auto stored = instance ? ClassValueOf(value, frame, steps) : std::nullopt;
            if (!stored || !HasField((*instance)->cls, key->value, *this))
                return false;
            (*instance)->fields[key->value] = std::move(*stored);
        }
        return true;
    }

    // a value built only from local classes, their fresh instances, literals and known locals; nothing it runs is observable
    std::optional<ClassValue> ClassValueOf(const std::shared_ptr<Expression> &expression, ClassFrame &frame, int &steps) const {
        if (!expression || --steps < 0)
            return std::nullopt;
        if (const auto *name = NameOf(expression)) {
            if (const auto found = frame.find(*name); found != frame.end())
                return found->second;
            if (m_classNames.contains(*name))
                return std::nullopt;
            // a replayed store reads what a name held back then, which only a constant binding still tells
            if (m_replaying) {
                if (m_replayUnknown && m_replayUnknown->contains(*name))
                    return std::nullopt;
                const auto *binding = Find(*name);
                return binding && binding->value ? std::optional{ClassValue{*binding->value}} : std::nullopt;
            }
            const auto value = EvaluatePlain(expression);
            return value ? std::optional{ClassValue{*value}} : std::nullopt;
        }
        if (expression->nodeKind == ASTNodeKind::LiteralValue) {
            if (AsLiteral<TableLiteralNode>(expression) && InertTable(expression) && !MentionsClass(expression))
                return ClassValue{std::make_shared<FreshTable>()};
            const auto value = EvaluatePlain(expression);
            return value ? std::optional{ClassValue{*value}} : std::nullopt;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression); call && call->nodeKind == ASTNodeKind::CallExpression) {
            if (const auto *cls = ClassNamed(call->callee, frame))
                return Construct(cls, call->arguments, frame, steps, call.get());
            const auto member = NodeCast<MemberExpressionNode>(call->callee);
            const auto key = member && member->table ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            const auto *cls = key ? ClassNamed(member->table, frame) : nullptr;
            const auto *method = cls ? MethodOf(cls, key->value) : nullptr;
            if (!method)
                return std::nullopt;
            std::vector<ClassValue> values;
            for (const auto &argument : call->arguments) {
                auto value = Multiple(argument) ? std::nullopt : ClassValueOf(argument, frame, steps);
                if (!value)
                    return std::nullopt;
                values.push_back(std::move(*value));
            }
            return Invoke(method, std::move(values), steps);
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(expression)) {
            const auto receiver = ClassValueOf(call->calledOn, frame, steps);
            const auto *instance = receiver ? std::get_if<std::shared_ptr<ClassInstance>>(&*receiver) : nullptr;
            const auto *name = NameOf(call->callWhat);
            const auto text = AsLiteral<StringLiteralNode>(call->callWhat);
            const auto *method = instance && (name || text) ? MethodOf((*instance)->cls, name ? *name : text->value) : nullptr;
            if (!method)
                return std::nullopt;
            std::vector<ClassValue> values{*receiver};
            for (const auto &argument : call->arguments) {
                auto value = Multiple(argument) ? std::nullopt : ClassValueOf(argument, frame, steps);
                if (!value)
                    return std::nullopt;
                values.push_back(std::move(*value));
            }
            return Invoke(method, std::move(values), steps);
        }
        if (std::shared_ptr<Expression> base, key; Access(expression, base, key)) {
            const auto field = AsLiteral<StringLiteralNode>(key);
            const auto target = field ? ClassValueOf(base, frame, steps) : std::nullopt;
            const auto *instance = target ? std::get_if<std::shared_ptr<ClassInstance>>(&*target) : nullptr;
            if (!instance)
                return std::nullopt;
            if (const auto found = (*instance)->fields.find(field->value); found != (*instance)->fields.end())
                return ClassValue{found->second};
            return HasField((*instance)->cls, field->value, *this) ? std::optional{ClassValue{Constant{}}} : std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            const auto operand = ClassValueOf(unary->operand, frame, steps);
            if (!operand)
                return std::nullopt;
            if (unary->op == "not ")
                return ClassValue{Constant{!ClassTruthy(*operand)}};
            if (std::holds_alternative<std::shared_ptr<ClassInstance>>(*operand))
                return Metamethod(unary->op == "#" ? "__len" : unary->op == "-" ? "__unm" : "", *operand, *operand, steps);
            if (!std::holds_alternative<Constant>(*operand))
                return std::nullopt;
            const auto value = EvaluatePlain(Fission::MakeShared<UnaryExpressionNode>(unary->op, Literal(std::get<Constant>(*operand))));
            return value ? std::optional{ClassValue{*value}} : std::nullopt;
        }
        if (const auto choice = NodeCast<IfExpressionNode>(expression)) {
            const auto condition = ClassValueOf(choice->condition, frame, steps);
            return condition ? ClassValueOf(ClassTruthy(*condition) ? choice->thenExpr : choice->elseExpr, frame, steps) : std::nullopt;
        }
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return std::nullopt;
        const auto left = ClassValueOf(binary->left, frame, steps);
        if (!left)
            return std::nullopt;
        if (binary->op == "and" || binary->op == "or")
            return ClassTruthy(*left) == (binary->op == "and") ? ClassValueOf(binary->right, frame, steps) : left;
        const auto right = ClassValueOf(binary->right, frame, steps);
        if (!right)
            return std::nullopt;
        const auto &op = binary->op;
        const bool objects = std::holds_alternative<std::shared_ptr<ClassInstance>>(*left) || std::holds_alternative<std::shared_ptr<ClassInstance>>(*right);
        if (!objects && !(std::holds_alternative<Constant>(*left) && std::holds_alternative<Constant>(*right))) {
            if (op != "==" && op != "~=")
                return std::nullopt;
            const auto *a = std::get_if<std::shared_ptr<FreshTable>>(&*left);
            const auto *b = std::get_if<std::shared_ptr<FreshTable>>(&*right);
            return ClassValue{Constant{(a && b && *a == *b) == (op == "==")}};
        }
        if (!objects) {
            const auto value = EvaluatePlain(Fission::MakeShared<BinaryExpressionNode>(op, Literal(std::get<Constant>(*left)), Literal(std::get<Constant>(*right))));
            return value ? std::optional{ClassValue{*value}} : std::nullopt;
        }
        if (op == "==" || op == "~=") {
            bool equal = false;
            const auto *a = std::get_if<std::shared_ptr<ClassInstance>>(&*left);
            const auto *b = std::get_if<std::shared_ptr<ClassInstance>>(&*right);
            if (a && b && *a != *b) {
                if (MethodOf((*a)->cls, "__eq") || MethodOf((*b)->cls, "__eq")) {
                    const auto result = Metamethod("__eq", *left, *right, steps);
                    if (!result)
                        return std::nullopt;
                    equal = ClassTruthy(*result);
                }
            } else
                equal = a && b;
            return ClassValue{Constant{equal == (op == "==")}};
        }
        static const std::unordered_map<std::string, const char *> events{{"+", "__add"}, {"-", "__sub"}, {"*", "__mul"}, {"/", "__div"},
                                                                          {"//", "__idiv"}, {"%", "__mod"}, {"^", "__pow"}, {"..", "__concat"},
                                                                          {"<", "__lt"}, {"<=", "__le"}};
        if (op == ">" || op == ">=") {
            const auto result = Metamethod(op == ">" ? "__lt" : "__le", *right, *left, steps);
            return result ? std::optional{ClassValue{Constant{ClassTruthy(*result)}}} : std::nullopt;
        }
        const auto event = events.find(op);
        if (event == events.end())
            return std::nullopt;
        const auto result = Metamethod(event->second, *left, *right, steps);
        if (result && (op == "<" || op == "<="))
            return ClassValue{Constant{ClassTruthy(*result)}};
        return result;
    }

    // an order test of a numeric `for`'s control local against a number its whole range falls on one side of
    std::optional<Constant> Bounded(const BinaryExpressionNode &binary) const {
        static constexpr std::array<std::pair<std::string_view, std::string_view>, 4> mirrored{{{"<", ">"}, {"<=", ">="}, {">", "<"}, {">=", "<="}}};
        const auto flip = std::ranges::find(mirrored, std::string_view{binary.op}, &std::pair<std::string_view, std::string_view>::first);
        if (!m_deep || flip == mirrored.end())
            return std::nullopt;
        const auto range = [&](const std::shared_ptr<Expression> &side) -> const Binding * {
            const auto *name = NameOf(side);
            const auto *binding = name && !(m_env && m_env->contains(*name)) ? Find(*name) : nullptr;
            return binding && (binding->low || binding->high) ? binding : nullptr;
        };
        const auto *control = range(binary.left);
        auto op = std::string_view{binary.op};
        auto other = binary.right;
        if (!control) {
            control = range(binary.right);
            op = flip->second;
            other = binary.left;
        }
        const auto bound = control ? Evaluate(other) : std::nullopt;
        const auto *c = bound ? std::get_if<double>(&*bound) : nullptr;
        if (!c || Fission::IsNaNDouble(*c))
            return std::nullopt;
        const auto &low = control->low, &high = control->high;
        if (op == "<")
            return high && *high < *c ? std::optional{Constant{true}} : low && *low >= *c ? std::optional{Constant{false}} : std::nullopt;
        if (op == "<=")
            return high && *high <= *c ? std::optional{Constant{true}} : low && *low > *c ? std::optional{Constant{false}} : std::nullopt;
        if (op == ">")
            return low && *low > *c ? std::optional{Constant{true}} : high && *high <= *c ? std::optional{Constant{false}} : std::nullopt;
        return low && *low >= *c ? std::optional{Constant{true}} : high && *high < *c ? std::optional{Constant{false}} : std::nullopt;
    }

    // a value whose arity a call list would see: it cannot stand in for `true and x` unparenthesized
    static bool Multiple(const std::shared_ptr<Expression> &expression) {
        return expression && (expression->nodeKind == ASTNodeKind::CallExpression || expression->nodeKind == ASTNodeKind::MethodCallExpression ||
                              expression->nodeKind == ASTNodeKind::VarArgExpression);
    }

    static bool Calls(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (expression->nodeKind == ASTNodeKind::CallExpression || expression->nodeKind == ASTNodeKind::MethodCallExpression)
            return true;
        bool calls = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { calls = calls || Calls(child); });
        return calls;
    }

    // reading locals and literals runs nothing; comparisons and arithmetic can reach a metamethod, globals the environment's
    static bool Pure(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return true;
        if (expression->nodeKind == ASTNodeKind::LiteralValue)
            return AsLiteral<TableLiteralNode>(expression) == nullptr;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression)
            return NameOf(expression) != nullptr;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "not " && Pure(unary->operand);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression)
            return (binary->op == "and" || binary->op == "or") && Pure(binary->left) && Pure(binary->right);
        if (const auto choice = NodeCast<IfExpressionNode>(expression))
            return Pure(choice->condition) && Pure(choice->thenExpr) && Pure(choice->elseExpr);
        return false;
    }

    // a test that runs no code: pure, or a comparison of numbers a metamethod cannot reach
    bool Quiet(const std::shared_ptr<Expression> &condition) const {
        if (Pure(condition))
            return true;
        const auto binary = NodeCast<BinaryExpressionNode>(condition);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression || !std::ranges::contains(std::array{"==", "~=", "<", "<=", ">", ">="}, binary->op))
            return false;
        const auto numeric = [&](const std::shared_ptr<Expression> &side) {
            if (AsLiteral<NumberLiteralNode>(side))
                return true;
            const auto *name = NameOf(side);
            const auto *binding = name ? Find(*name) : nullptr;
            return binding && binding->number;
        };
        return numeric(binary->left) && numeric(binary->right);
    }

    // a table constructor whose keys are names and whose values run nothing
    static bool InertTable(const std::shared_ptr<Expression> &expression) {
        if (!AsLiteral<TableLiteralNode>(expression))
            return Pure(expression);
        bool inert = true;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &entry) {
            const auto pair = NodeCast<BinaryExpressionNode>(entry);
            if (!pair || pair->op != "=" || pair->nodeKind != ASTNodeKind::BinaryExpression) {
                inert = inert && InertTable(entry);
                return;
            }
            const auto member = NodeCast<MemberExpressionNode>(pair->left);
            inert = inert && (NameOf(pair->left) || (member && !member->table)) && InertTable(pair->right);
        });
        return inert;
    }

    // `x > 5 and x <= 5` over a local that only holds numbers: comparing numbers runs nothing and no number passes every bound
    bool Contradicts(const std::shared_ptr<Expression> &expression) const {
        struct Range {
            double low = -Fission::InfinityDouble, high = Fission::InfinityDouble;
            bool lowOpen = false, highOpen = false;
        };
        std::unordered_map<std::string, Range> ranges;
        std::vector<std::shared_ptr<Expression>> pending{expression};
        bool compared = false;
        bool contradicted = false;
        while (!pending.empty()) {
            const auto term = pending.back();
            pending.pop_back();
            const auto binary = term && term->nodeKind == ASTNodeKind::BinaryExpression ? std::static_pointer_cast<BinaryExpressionNode>(term) : nullptr;
            if (binary && binary->op == "and") {
                pending.push_back(binary->left);
                pending.push_back(binary->right);
                continue;
            }
            if (Pure(term))
                continue;
            if (!binary)
                return false;
            auto op = binary->op;
            const auto *name = NameOf(binary->left);
            auto bound = Evaluate(binary->right);
            if (!name) {
                name = NameOf(binary->right);
                bound = Evaluate(binary->left);
                if (op == "<" || op == ">")
                    op = op == "<" ? ">" : "<";
                else if (op == "<=" || op == ">=")
                    op = op == "<=" ? ">=" : "<=";
            }
            const auto *binding = name ? Find(*name) : nullptr;
            const auto *limit = bound ? std::get_if<double>(&*bound) : nullptr;
            if (!binding || !binding->number || !limit || (op != "<" && op != "<=" && op != ">" && op != ">=" && op != "=="))
                return false;
            if (Fission::IsNaNDouble(*limit)) {
                contradicted = true;
                compared = true;
                continue;
            }
            auto &range = ranges[*name];
            if (op == ">" || op == ">=" || op == "==")
                if (*limit > range.low || (*limit == range.low && op == ">")) {
                    range.low = *limit;
                    range.lowOpen = op == ">";
                }
            if (op == "<" || op == "<=" || op == "==")
                if (*limit < range.high || (*limit == range.high && op == "<")) {
                    range.high = *limit;
                    range.highOpen = op == "<";
                }
            compared = true;
        }
        return compared && (contradicted || std::ranges::any_of(ranges, [](const auto &entry) {
                   const auto &range = entry.second;
                   return range.low > range.high || (range.low == range.high && (range.lowOpen || range.highOpen));
               }));
    }

    // a test's truthiness when it is fixed; `residue` is the part that still has to run for its effects
    // a literal no plain integer spells is a constant the program loses when its test folds away
    static bool HoldsLossyLiteral(const std::shared_ptr<Expression> &expression) {
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression)) {
            const double value = literal->value;
            return std::floor(value) != value || std::fabs(value) > 9007199254740992.0 || (value == 0 && std::signbit(value));
        }
        bool lossy = false;
        if (expression && expression->nodeKind != ASTNodeKind::FunctionDeclarationNode)
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { lossy = lossy || HoldsLossyLiteral(child); });
        return lossy;
    }

    // a value fold drops the literals of what it decides; only a pass asked to optimize may lose them
    bool Lossy(const std::shared_ptr<Expression> &expression) const { return !m_deep && HoldsLossyLiteral(expression); }

    std::optional<bool> Decide(const std::shared_ptr<Expression> &expression, std::shared_ptr<Expression> &residue) const {
        std::optional<EvaluateMemo> memo;
        if (!m_evaluateMemo)
            m_evaluateMemo = &memo.emplace(EvaluateContext());
        const struct Close {
            const DeadArmPruner &pruner;
            const bool opened;
            ~Close() {
                if (opened)
                    pruner.m_evaluateMemo = nullptr;
            }
        } close{*this, memo.has_value()};
        residue = nullptr;
        if (const auto value = Evaluate(expression))
            return Truthy(*value);
        if (const auto *name = NameOf(expression)) {
            const auto *binding = Find(*name);
            return binding ? binding->truthy : std::nullopt;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression); unary && unary->op == "not ") {
            const auto inner = Decide(unary->operand, residue);
            return inner ? std::optional{!*inner} : std::nullopt;
        }
        if (Contradicts(expression))
            return false;
        std::shared_ptr<Expression> first, second;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression);
            binary && binary->nodeKind == ASTNodeKind::BinaryExpression && (binary->op == "and" || binary->op == "or")) {
            const bool isAnd = binary->op == "and";
            // a call in the left operand may rewrite the tables the right operand reads
            const bool clobbered = Calls(binary->left);
            if (const auto left = Decide(binary->left, first)) {
                if (*left != isAnd) {
                    residue = first;
                    return left;
                }
                const bool outer = std::exchange(m_inValue, m_inValue || clobbered);
                const auto right = Decide(binary->right, second);
                m_inValue = outer;
                if (!right || (first && second))
                    return std::nullopt;
                residue = first ? first : second;
                return right;
            }
            // `x and false` is falsy and `x or true` truthy whatever x gives, but x still runs
            const bool outer = std::exchange(m_inValue, m_inValue || clobbered);
            const auto right = Decide(binary->right, second);
            m_inValue = outer;
            if (right && *right != isAnd) {
                if (second)
                    residue = Fission::MakeShared<BinaryExpressionNode>(binary->op, binary->left, second);
                else if (!Pure(binary->left))
                    residue = binary->left;
                return right;
            }
            return std::nullopt;
        }
        if (const auto choice = NodeCast<IfExpressionNode>(expression)) {
            const auto thenArm = Decide(choice->thenExpr, first);
            const auto elseArm = Decide(choice->elseExpr, second);
            if (thenArm && elseArm && *thenArm == *elseArm && !first && !second) {
                residue = Pure(choice->condition) ? nullptr : choice->condition;
                return thenArm;
            }
        }
        return std::nullopt;
    }

    // a test kept only for what evaluating it does; `local _` unless that would shadow a `_` read later
    static std::shared_ptr<Statement> Residue(std::shared_ptr<Expression> residue, const bool underscoreFree) {
        while (const auto unary = NodeCast<UnaryExpressionNode>(residue)) {
            if (unary->op != "not ")
                break;
            residue = unary->operand;
        }
        if (const auto call = NodeCast<CallExpressionNode>(residue); call && call->rets.empty()) {
            call->inlineCall = false;
            return call;
        }
        if (const auto call = NodeCast<NameCallExpressionNode>(residue); call && call->rets.empty()) {
            call->inlineCall = false;
            return call;
        }
        if (underscoreFree)
            return Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("_")), residue);
        auto test = Fission::MakeShared<IfStatementNode>();
        test->condition = std::move(residue);
        test->thenBranch = Fission::MakeShared<BlockStatementNode>();
        test->elseBranch = Fission::MakeShared<BlockStatementNode>();
        return test;
    }

    // the one iteration's loop variable value of a numeric `for` whose constant range runs exactly once
    static std::optional<double> SingleIteration(const std::optional<Constant> &start, const std::optional<Constant> &limit, const std::optional<Constant> &step) {
        if (!start || !limit || !step)
            return std::nullopt;
        const auto *a = std::get_if<double>(&*start), *b = std::get_if<double>(&*limit), *c = std::get_if<double>(&*step);
        if (!a || !b || !c || !Fission::IsFiniteDouble(*a) || !Fission::IsFiniteDouble(*b) || !Fission::IsFiniteDouble(*c))
            return std::nullopt;
        if ((*c > 0 && *a <= *b && *a + *c > *b) || (*c < 0 && *a >= *b && *a + *c < *b))
            return *a;
        return std::nullopt;
    }

    // a `break` (or with `orContinue`, a `continue`) that acts on the loop whose body this is, rather than one nested in it
    static bool LeavesLoop(const std::span<const std::shared_ptr<Statement>> body, const bool orContinue = true, const bool orBreak = true) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if ((orBreak && statement->nodeKind == ASTNodeKind::BreakStatement) || (orContinue && statement->nodeKind == ASTNodeKind::ContinueStatement))
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(statement);
                branch && ((branch->thenBranch && LeavesLoop(branch->thenBranch->body, orContinue, orBreak)) ||
                           (branch->elseBranch && LeavesLoop(branch->elseBranch->body, orContinue, orBreak))))
                return true;
            if (const auto block = NodeCast<BlockStatementNode>(statement); block && LeavesLoop(block->body, orContinue, orBreak))
                return true;
        }
        return false;
    }

    static std::shared_ptr<Expression> Negate(const std::shared_ptr<Expression> &condition) {
        if (const auto unary = NodeCast<UnaryExpressionNode>(condition); unary && unary->op == "not ")
            return unary->operand;
        return Fission::MakeShared<UnaryExpressionNode>("not ", condition);
    }

    // the test of `if c then <exit> end` with no else arm, and its arm
    static std::shared_ptr<IfStatementNode> Guard(const std::shared_ptr<Statement> &statement) {
        const auto branch = NodeCast<IfStatementNode>(statement);
        return branch && branch->condition && branch->thenBranch && !branch->thenBranch->body.empty() &&
                       (!branch->elseBranch || branch->elseBranch->body.empty())
                   ? branch
                   : nullptr;
    }

    static bool IsBreak(const std::shared_ptr<Statement> &statement) { return statement && statement->nodeKind == ASTNodeKind::BreakStatement; }

    enum class Flow { Next, Break, Continue, Return, Fail };
    struct Unrolling {
        std::vector<std::shared_ptr<Statement>> out;
        // the control locals the loop writes, by the target it wrote them through
        std::unordered_map<std::string, std::shared_ptr<Expression>> written;
        size_t steps = 0;
    };
    static constexpr size_t kUnrollSteps = 512, kUnrollStatements = 64, kUnrollIterations = 32;

    static std::shared_ptr<Expression> Literal(const Constant &value) {
        if (const auto *number = std::get_if<double>(&value))
            return Fission::MakeShared<NumberLiteralNode>(*number);
        if (const auto *boolean = std::get_if<bool>(&value))
            return Fission::MakeShared<BooleanLiteralNode>(*boolean);
        if (const auto *text = std::get_if<std::string>(&value))
            return Fission::MakeShared<StringLiteralNode>(*text);
        return Fission::MakeShared<NilLiteralNode>();
    }

    // reads of the loop's control locals become the value they hold on this pass
    void Substitute(std::shared_ptr<Expression> &slot, const std::unordered_map<std::string, Binding> &control) const {
        if (!slot)
            return;
        if (const auto *name = NameOf(slot)) {
            if (const auto it = control.find(*name); it != control.end() && it->second.value)
                slot = Literal(*it->second.value);
            return;
        }
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) { Substitute(const_cast<std::shared_ptr<Expression> &>(child), control); });
    }

    // a flat body, with no closure, redeclaration or write of `name`, can read the control local as its constant
    static bool SubstitutableOnce(const std::span<const std::shared_ptr<Statement>> body, const std::string &name) {
        std::vector<std::string> writes;
        for (const auto &statement : body) {
            bool nested = false;
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &) { nested = true; });
            if (nested || DeclaresName(statement, name) || ClosureMentions(statement, name))
                return false;
            Writes(statement, writes);
        }
        return !std::ranges::contains(writes, name);
    }

    void SubstituteOnce(std::vector<std::shared_ptr<Statement>> &body, const std::string &name, const double value, const size_t runs) const {
        Binding bound;
        bound.value = Constant{value};
        const std::unordered_map<std::string, Binding> control{{name, bound}};
        for (size_t k = 0; k < runs; ++k)
            ForEachStatementExpression(body[k], [&](const std::shared_ptr<Expression> &slot) { Substitute(const_cast<std::shared_ptr<Expression> &>(slot), control); });
    }

    static bool HasNestedClosure(const std::shared_ptr<Statement> &statement) {
        bool found = HasClosure(statement);
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) {
            found = found || std::ranges::any_of(nested, [](const std::shared_ptr<Statement> &inner) { return inner && HasNestedClosure(inner); });
        });
        return found;
    }

    // a function built anywhere in `statement` whose body reads or writes `name`
    static bool ClosureMentions(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        bool found = false;
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression || found)
                return;
            if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody) {
                found = std::ranges::any_of(function->lpFunctionBody->body, [&](const auto &inner) { return inner && DeclarationHoister::Mentions(inner, name); });
                return;
            }
            ForEachSubExpression(expression, visit);
        };
        ForEachStatementExpression(statement, visit);
        if (const auto expression = AsExpression(statement))
            visit(expression);
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) {
            found = found || std::ranges::any_of(nested, [&](const std::shared_ptr<Statement> &inner) { return ClosureMentions(inner, name); });
        });
        return found;
    }

    // the names `ClosureMentions` holds for; nullopt when a function `statement` builds may mention any name
    static std::optional<DeclarationHoister::NameSet> ClosureNames(const std::shared_ptr<Statement> &statement) {
        DeclarationHoister::NameSet names;
        bool any = false;
        const std::function<void(const std::shared_ptr<Statement> &)> walk = [&](const std::shared_ptr<Statement> &at) {
            if (!at)
                return;
            const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
                if (!expression || any)
                    return;
                if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody) {
                    for (const auto &inner : function->lpFunctionBody->body)
                        if (inner) {
                            if (const auto mentioned = DeclarationHoister::MentionedNames(inner))
                                names.insert(mentioned->begin(), mentioned->end());
                            else
                                any = true;
                        }
                    return;
                }
                ForEachSubExpression(expression, visit);
            };
            ForEachStatementExpression(at, visit);
            if (const auto expression = AsExpression(at))
                visit(expression);
            ForEachChildBlock(at, [&](std::vector<std::shared_ptr<Statement>> &nested) { std::ranges::for_each(nested, walk); });
        };
        walk(statement);
        if (any)
            return std::nullopt;
        return names;
    }

    // a function `statement` builds may store into `name` when it is called
    static bool ClosureWrites(const std::shared_ptr<Statement> &statement, const std::string &name) {
        bool found = false;
        std::function<void(const std::shared_ptr<Statement> &, bool)> walk;
        const std::function<void(const std::shared_ptr<Expression> &, bool)> visit = [&](const std::shared_ptr<Expression> &expression, const bool inside) {
            if (!expression || found)
                return;
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                if (const auto &body = std::static_pointer_cast<FunctionDeclarationNode>(expression)->lpFunctionBody)
                    for (const auto &inner : body->body)
                        walk(inner, true);
                return;
            }
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { visit(child, inside); });
        };
        walk = [&](const std::shared_ptr<Statement> &current, const bool inside) {
            if (!current || found)
                return;
            if (inside) {
                std::vector<std::string> names;
                Writes(current, names);
                found = std::ranges::contains(names, name);
            }
            ForEachStatementExpression(current, [&](const std::shared_ptr<Expression> &slot) { visit(slot, inside); });
            if (const auto expression = AsExpression(current))
                visit(expression, inside);
            ForEachChildBlock(current, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &inner : body)
                    walk(inner, inside);
            });
        };
        walk(statement, false);
        return found;
    }

    static bool HasClosure(const std::shared_ptr<Statement> &statement) {
        bool found = false;
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression || found)
                return;
            found = expression->nodeKind == ASTNodeKind::FunctionDeclarationNode;
            ForEachSubExpression(expression, visit);
        };
        ForEachStatementExpression(statement, visit);
        if (const auto expression = AsExpression(statement))
            visit(expression);
        return found;
    }

    bool MentionsControl(const std::shared_ptr<Statement> &statement, const std::unordered_map<std::string, Binding> &control) const {
        std::optional<std::optional<DeclarationHoister::NameSet>> mentioned;
        return std::ranges::any_of(control, [&](const auto &entry) {
            if (!entry.second.value)
                return false;
            if (!mentioned)
                mentioned.emplace(DeclarationHoister::MentionedNames(statement));
            return !*mentioned || (*mentioned)->contains(entry.first);
        });
    }

    // runs `body` with every control decision fixed by the control locals, emitting what it does
    Flow Execute(std::vector<std::shared_ptr<Statement>> &body, Unrolling &unrolling) {
        auto &control = m_scopes.back();
        const auto emit = [&](const std::shared_ptr<Statement> &statement) {
            auto copy = CloneStatement(statement);
            ForEachStatementExpression(copy, [&](const std::shared_ptr<Expression> &slot) { Substitute(const_cast<std::shared_ptr<Expression> &>(slot), control); });
            if (const auto expression = AsExpression(copy); expression && expression->nodeKind != ASTNodeKind::CompoundAssignment)
                ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { Substitute(const_cast<std::shared_ptr<Expression> &>(child), control); });
            unrolling.out.push_back(std::move(copy));
            return unrolling.out.size() <= kUnrollStatements;
        };
        const auto store = [&](const std::shared_ptr<Expression> &target, const std::optional<Constant> &value) {
            const auto *name = NameOf(target);
            const auto it = name ? control.find(*name) : control.end();
            if (it == control.end() || !it->second.value)
                return false;
            if (!value)
                return false;
            it->second.value = value;
            unrolling.written.try_emplace(*name, target);
            return true;
        };
        const auto isControl = [&](const std::shared_ptr<Expression> &target) {
            const auto *name = NameOf(target);
            const auto it = name ? control.find(*name) : control.end();
            return it != control.end() && it->second.value.has_value();
        };
        for (auto &statement : body) {
            if (!statement)
                continue;
            if (++unrolling.steps > kUnrollSteps)
                return Flow::Fail;
            switch (statement->nodeKind) {
            case ASTNodeKind::BreakStatement:
                return Flow::Break;
            case ASTNodeKind::ContinueStatement:
                return Flow::Continue;
            case ASTNodeKind::ReturnExpression:
                return emit(statement) ? Flow::Return : Flow::Fail;
            case ASTNodeKind::Comment:
                continue;
            case ASTNodeKind::CompoundAssignment: {
                const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(statement);
                if (isControl(compound->left)) {
                    if (!store(compound->left, Evaluate(Fission::MakeShared<BinaryExpressionNode>(compound->op, compound->left, compound->right))))
                        return Flow::Fail;
                    continue;
                }
                break;
            }
            case ASTNodeKind::AssignmentStatement: {
                const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
                if (isControl(assignment->left)) {
                    if (!store(assignment->left, Evaluate(assignment->right)))
                        return Flow::Fail;
                    continue;
                }
                break;
            }
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                std::shared_ptr<Expression> residue;
                const auto taken = Decide(branch->condition, residue);
                if (!taken) {
                    if (MentionsControl(statement, control) || (branch->thenBranch && LeavesLoop(branch->thenBranch->body)) ||
                        (branch->elseBranch && LeavesLoop(branch->elseBranch->body)))
                        return Flow::Fail;
                    if (!emit(statement))
                        return Flow::Fail;
                    continue;
                }
                if (residue)
                    return Flow::Fail;
                const auto &arm = *taken ? branch->thenBranch : branch->elseBranch;
                if (!arm)
                    continue;
                if (const auto flow = Execute(arm->body, unrolling); flow != Flow::Next)
                    return flow;
                continue;
            }
            case ASTNodeKind::WhileStatement:
            case ASTNodeKind::RepeatStatement: {
                const bool repeat = statement->nodeKind == ASTNodeKind::RepeatStatement;
                const auto &condition = repeat ? std::static_pointer_cast<RepeatStatementNode>(statement)->condition
                                               : std::static_pointer_cast<WhileStatementNode>(statement)->condition;
                const auto &inner = repeat ? std::static_pointer_cast<RepeatStatementNode>(statement)->body
                                           : std::static_pointer_cast<WhileStatementNode>(statement)->body;
                if (!inner)
                    return Flow::Fail;
                std::shared_ptr<Expression> residue;
                for (size_t pass = 0;; ++pass) {
                    if (pass == kUnrollIterations)
                        return Flow::Fail;
                    if (!repeat) {
                        const auto enter = Decide(condition, residue);
                        if (!enter || residue)
                            return Flow::Fail;
                        if (!*enter)
                            break;
                    }
                    const auto flow = Execute(inner->body, unrolling);
                    if (flow == Flow::Fail || flow == Flow::Return)
                        return flow;
                    if (flow == Flow::Break)
                        break;
                    if (repeat) {
                        const auto done = Decide(condition, residue);
                        if (!done || residue)
                            return Flow::Fail;
                        if (*done)
                            break;
                    }
                }
                continue;
            }
            default:
                break;
            }
            if (MentionsControl(statement, control) && statement->nodeKind != ASTNodeKind::CompoundAssignment &&
                statement->nodeKind != ASTNodeKind::AssignmentStatement && statement->nodeKind != ASTNodeKind::CallExpression &&
                statement->nodeKind != ASTNodeKind::MethodCallExpression && statement->nodeKind != ASTNodeKind::VariableDeclaration)
                return Flow::Fail;
            // a pass's locals would leak into the next one; a closure would see the control locals' final values
            if (statement->nodeKind == ASTNodeKind::VariableDeclaration || HasClosure(statement))
                return Flow::Fail;
            if (const auto assignment = NodeCast<AssignmentStatementNode>(statement); assignment && !NameOf(assignment->left) &&
                                                                                       assignment->left->nodeKind != ASTNodeKind::IndexExpression &&
                                                                                       assignment->left->nodeKind != ASTNodeKind::MemberExpression)
                return Flow::Fail;
            const auto calls = [&](const auto &call) {
                return call->bIsLocalDeclaration || std::ranges::any_of(call->rets, [&](const auto &ret) { return isControl(ret) || !NameOf(ret); });
            };
            if ((statement->nodeKind == ASTNodeKind::CallExpression && calls(std::static_pointer_cast<CallExpressionNode>(statement))) ||
                (statement->nodeKind == ASTNodeKind::MethodCallExpression && calls(std::static_pointer_cast<NameCallExpressionNode>(statement))))
                return Flow::Fail;
            if (!emit(statement))
                return Flow::Fail;
        }
        return Flow::Next;
    }

    // a flattened program's dispatcher: its passes declare locals, build closures and run junk loops of their own
    struct Passes {
        std::vector<std::shared_ptr<Statement>> out;
        // the locals the passes declared; an empty value is one whose reads stay as written
        Env locals;
        // an expression naming each tracked local, to store a value the passes kept to themselves back through
        std::unordered_map<std::string, std::shared_ptr<Expression>> targets;
        // the entry locals the loop wrote, by the target it wrote them through
        std::unordered_map<std::string, std::shared_ptr<Expression>> written;
        boost::unordered_flat_set<const ASTNode *> emitted;
        // statements emitted as written still point at the loop body; they are copied only once the passes succeed
        boost::unordered_flat_set<const Statement *> asWritten;
        std::unordered_map<std::string, bool> captured;
        const std::vector<std::shared_ptr<Statement>> *loop = nullptr;
        size_t steps = 0, repeats = 0;
    };
    struct Shadow {
        std::string name;
        std::optional<std::optional<Constant>> previous;
        std::shared_ptr<Expression> target;
    };
    static constexpr size_t kPassSteps = 1u << 17, kPassRepeats = 4096;

    // a closure in the loop reads or writes it, so a call can change it behind the passes' back
    bool Captured(Passes &passes, const std::string &name) const {
        const auto [it, fresh] = passes.captured.try_emplace(name, false);
        if (fresh)
            it->second = std::ranges::any_of(*passes.loop, [&](const std::shared_ptr<Statement> &statement) { return Captures(statement, name); });
        return it->second;
    }

    static bool FreeIn(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto *own = NameOf(expression))
            return *own == name;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return FreeInFunction(*function, name);
        bool free = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { free = free || FreeIn(child, name); });
        return free;
    }

    static bool FreeInFunction(const FunctionDeclarationNode &function, const std::string &name) {
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument && NameOf(argument->argumentName) && *NameOf(argument->argumentName) == name)
                return false;
        return function.lpFunctionBody && Free(function.lpFunctionBody->body, name);
    }

    // the names `Free` holds for, gathered in one walk; `bound` counts the enclosing locals and parameters that took each name over
    struct FreeScope {
        DeclarationHoister::NameSet names;
        boost::unordered_flat_map<std::string, uint32_t> bound;
        void Mention(const std::string &name) {
            if (const auto it = bound.find(name); it == bound.end() || it->second == 0)
                names.insert(name);
        }
    };

    static void FreeNamesIn(const std::shared_ptr<Expression> &expression, FreeScope &scope) {
        if (!expression)
            return;
        if (const auto *own = NameOf(expression)) {
            scope.Mention(*own);
            return;
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            FreeNamesInFunction(*function, scope);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { FreeNamesIn(child, scope); });
    }

    static void FreeNamesInFunction(const FunctionDeclarationNode &function, FreeScope &scope) {
        std::vector<const std::string *> arguments;
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument && NameOf(argument->argumentName))
                arguments.push_back(NameOf(argument->argumentName));
        for (const auto *name : arguments)
            ++scope.bound[*name];
        if (function.lpFunctionBody)
            FreeNamesOf(function.lpFunctionBody->body, scope);
        for (const auto *name : arguments)
            --scope.bound[*name];
    }

    static void FreeNamesOf(const std::vector<std::shared_ptr<Statement>> &body, FreeScope &scope) {
        std::vector<std::string> declared;
        const auto bind = [&](const std::string &name) {
            ++scope.bound[name];
            declared.push_back(name);
        };
        for (const auto &statement : body) {
            if (!statement)
                continue;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            const auto among = [&](const std::shared_ptr<Expression> &target) {
                if (const auto *single = NameOf(target)) {
                    bind(*single);
                    return;
                }
                ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) {
                    if (const auto *name = NameOf(child))
                        bind(*name);
                });
            };
            if (const auto declaration = NodeCast<VariableDeclarationNode>(subject)) {
                FreeNamesIn(declaration->value, scope);
                among(declaration->identifier);
            } else if (const auto function = NodeCast<FunctionDeclarationNode>(subject); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                if (!function->bIsLocalDeclaration)
                    scope.Mention(function->functionName);
                FreeNamesInFunction(*function, scope);
                if (function->bIsLocalDeclaration)
                    bind(function->functionName);
            } else if (const auto call = NodeCast<CallExpressionNode>(subject); call && call->nodeKind == ASTNodeKind::CallExpression && call->bIsLocalDeclaration) {
                FreeNamesIn(call->callee, scope);
                for (const auto &argument : call->arguments)
                    FreeNamesIn(argument, scope);
                for (const auto &ret : call->rets)
                    among(ret);
            } else if (const auto method = NodeCast<NameCallExpressionNode>(subject); method && method->nodeKind == ASTNodeKind::MethodCallExpression && method->bIsLocalDeclaration) {
                FreeNamesIn(method->calledOn, scope);
                for (const auto &argument : method->arguments)
                    FreeNamesIn(argument, scope);
                for (const auto &ret : method->rets)
                    among(ret);
            } else {
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { FreeNamesIn(slot, scope); });
                if (const auto expression = AsExpression(statement))
                    FreeNamesIn(expression, scope);
                std::vector<const std::string *> loopVariables;
                if (const auto numeric = NodeCast<ForNumericNode>(statement); numeric && NameOf(numeric->loopVariable))
                    loopVariables.push_back(NameOf(numeric->loopVariable));
                if (const auto generic = NodeCast<ForGeneralNode>(statement))
                    for (const auto &variable : generic->loopVariables)
                        if (NameOf(variable))
                            loopVariables.push_back(NameOf(variable));
                for (const auto *name : loopVariables)
                    ++scope.bound[*name];
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { FreeNamesOf(nested, scope); });
                for (const auto *name : loopVariables)
                    --scope.bound[*name];
            }
        }
        for (const auto &name : declared)
            --scope.bound[name];
    }

    static DeclarationHoister::NameSet FreeNames(const std::vector<std::shared_ptr<Statement>> &body) {
        FreeScope scope;
        FreeNamesOf(body, scope);
        return std::move(scope.names);
    }

    // the names `Free({statement}, name)` holds for, per statement, composed from its children's; keys are addresses,
    // forgotten where m_walked and m_ahead are
    class FreeCache {
      public:
        const DeclarationHoister::NameSet &Of(const std::shared_ptr<Statement> &statement) {
            if (const auto cached = m_sets.find(statement.get()); cached != m_sets.end())
                return cached->second.second;
            DeclarationHoister::NameSet names;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(subject)) {
                In(declaration->value, names);
            } else if (const auto function = NodeCast<FunctionDeclarationNode>(subject); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                if (!function->bIsLocalDeclaration)
                    names.insert(function->functionName);
                Closure(*function, names);
            } else if (const auto call = NodeCast<CallExpressionNode>(subject); call && call->nodeKind == ASTNodeKind::CallExpression && call->bIsLocalDeclaration) {
                In(call->callee, names);
                for (const auto &argument : call->arguments)
                    In(argument, names);
            } else if (const auto method = NodeCast<NameCallExpressionNode>(subject); method && method->nodeKind == ASTNodeKind::MethodCallExpression && method->bIsLocalDeclaration) {
                In(method->calledOn, names);
                for (const auto &argument : method->arguments)
                    In(argument, names);
            } else {
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { In(slot, names); });
                if (const auto expression = AsExpression(statement))
                    In(expression, names);
                DeclarationHoister::NameSet nested;
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { Body(body, nested); });
                if (const auto numeric = NodeCast<ForNumericNode>(statement); numeric && NameOf(numeric->loopVariable))
                    nested.erase(*NameOf(numeric->loopVariable));
                if (const auto generic = NodeCast<ForGeneralNode>(statement))
                    for (const auto &variable : generic->loopVariables)
                        if (NameOf(variable))
                            nested.erase(*NameOf(variable));
                names.insert(nested.begin(), nested.end());
            }
            return m_sets.insert_or_assign(statement.get(), std::pair{statement, std::move(names)}).first->second.second;
        }

        void Forget(const Statement *statement) { m_sets.erase(statement); }

      private:
        void In(const std::shared_ptr<Expression> &expression, DeclarationHoister::NameSet &names) {
            if (!expression)
                return;
            if (const auto *own = NameOf(expression)) {
                names.insert(*own);
                return;
            }
            if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                Closure(*function, names);
                return;
            }
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { In(child, names); });
        }

        void Closure(const FunctionDeclarationNode &function, DeclarationHoister::NameSet &names) {
            if (!function.lpFunctionBody)
                return;
            DeclarationHoister::NameSet inner;
            Body(function.lpFunctionBody->body, inner);
            for (const auto &[_, argument] : function.argumentsNames)
                if (argument && NameOf(argument->argumentName))
                    inner.erase(*NameOf(argument->argumentName));
            names.insert(inner.begin(), inner.end());
        }

        void Body(const std::vector<std::shared_ptr<Statement>> &body, DeclarationHoister::NameSet &names) {
            DeclarationHoister::NameSet bound;
            for (const auto &statement : body) {
                if (!statement)
                    continue;
                for (const auto &name : Of(statement))
                    if (!bound.contains(name))
                        names.insert(name);
                const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
                const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
                const auto among = [&](const std::shared_ptr<Expression> &target) {
                    if (const auto *single = NameOf(target)) {
                        bound.insert(*single);
                        return;
                    }
                    ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) {
                        if (const auto *name = NameOf(child))
                            bound.insert(*name);
                    });
                };
                if (const auto declaration = NodeCast<VariableDeclarationNode>(subject))
                    among(declaration->identifier);
                else if (const auto function = NodeCast<FunctionDeclarationNode>(subject);
                         function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode && function->bIsLocalDeclaration)
                    bound.insert(function->functionName);
                else if (const auto call = NodeCast<CallExpressionNode>(subject); call && call->nodeKind == ASTNodeKind::CallExpression && call->bIsLocalDeclaration)
                    std::ranges::for_each(call->rets, among);
                else if (const auto method = NodeCast<NameCallExpressionNode>(subject); method && method->nodeKind == ASTNodeKind::MethodCallExpression && method->bIsLocalDeclaration)
                    std::ranges::for_each(method->rets, among);
            }
        }

        boost::unordered_node_map<const Statement *, std::pair<std::shared_ptr<Statement>, DeclarationHoister::NameSet>> m_sets;
    };
    mutable FreeCache m_freeNames;
    bool FreeOf(const std::shared_ptr<Statement> &statement, const std::string &name) const {
        return m_freeNames.Of(statement).contains(name);
    }

    // `body` reads or writes `name` where none of its own locals has taken the name over
    static bool Free(const std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            bool free = false;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(subject)) {
                free = FreeIn(declaration->value, name);
            } else if (const auto function = NodeCast<FunctionDeclarationNode>(subject); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                free = (!function->bIsLocalDeclaration && function->functionName == name) || FreeInFunction(*function, name);
            } else if (const auto call = NodeCast<CallExpressionNode>(subject); call && call->nodeKind == ASTNodeKind::CallExpression && call->bIsLocalDeclaration) {
                free = FreeIn(call->callee, name) || std::ranges::any_of(call->arguments, [&](const auto &argument) { return FreeIn(argument, name); });
            } else if (const auto method = NodeCast<NameCallExpressionNode>(subject); method && method->nodeKind == ASTNodeKind::MethodCallExpression && method->bIsLocalDeclaration) {
                free = FreeIn(method->calledOn, name) || std::ranges::any_of(method->arguments, [&](const auto &argument) { return FreeIn(argument, name); });
            } else {
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { free = free || FreeIn(slot, name); });
                if (const auto expression = AsExpression(statement))
                    free = free || FreeIn(expression, name);
                const auto numeric = NodeCast<ForNumericNode>(statement);
                const auto generic = NodeCast<ForGeneralNode>(statement);
                const bool shadowed = (numeric && NameOf(numeric->loopVariable) && *NameOf(numeric->loopVariable) == name) ||
                                      (generic && std::ranges::any_of(generic->loopVariables, [&](const auto &variable) { return NameOf(variable) && *NameOf(variable) == name; }));
                if (!shadowed)
                    ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { free = free || Free(nested, name); });
            }
            if (free)
                return true;
            if (DeclaresName(statement, name))
                return false;
        }
        return false;
    }

    // a closure built anywhere in `statement` that reaches the `name` outside it
    static bool Captures(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (!statement)
            return false;
        bool found = false;
        const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression || found)
                return;
            if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                found = FreeInFunction(*function, name);
                return;
            }
            ForEachSubExpression(expression, visit);
        };
        ForEachStatementExpression(statement, visit);
        if (const auto expression = AsExpression(statement))
            visit(expression);
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) {
            found = found || std::ranges::any_of(nested, [&](const std::shared_ptr<Statement> &inner) { return Captures(inner, name); });
        });
        return found;
    }

    std::optional<Constant> *Known(Passes &passes, const std::string &name) {
        if (const auto it = passes.locals.find(name); it != passes.locals.end())
            return &it->second;
        auto &control = m_scopes.back();
        const auto it = control.find(name);
        return it != control.end() ? &it->second.value : nullptr;
    }

    std::vector<std::string> KnownNames(Passes &passes, const std::shared_ptr<Statement> &statement) {
        std::vector<std::string> names;
        std::optional<std::optional<DeclarationHoister::NameSet>> mentioned;
        const auto mentions = [&](const std::string &name) {
            if (!mentioned)
                mentioned.emplace(DeclarationHoister::MentionedNames(statement));
            return !*mentioned || (*mentioned)->contains(name);
        };
        for (const auto &[name, value] : passes.locals)
            if (value && mentions(name))
                names.push_back(name);
        for (const auto &[name, binding] : m_scopes.back())
            if (binding.value && !passes.locals.contains(name) && mentions(name))
                names.push_back(name);
        return names;
    }

    // reads of tracked locals become what they hold; a callee or an indexed base keeps its name
    void Replace(std::shared_ptr<Expression> &slot, Passes &passes) {
        if (!slot)
            return;
        if (const auto *name = NameOf(slot)) {
            if (const auto *value = Known(passes, *name); value && *value)
                slot = Literal(**value);
            return;
        }
        const auto base = [&](std::shared_ptr<Expression> &operand) {
            if (!NameOf(operand))
                Replace(operand, passes);
        };
        switch (slot->nodeKind) {
        case ASTNodeKind::MemberExpression: {
            const auto member = std::static_pointer_cast<MemberExpressionNode>(slot);
            base(member->table);
            Replace(member->key, passes);
            return;
        }
        case ASTNodeKind::IndexExpression: {
            const auto index = std::static_pointer_cast<IndexExpressionNode>(slot);
            base(index->left);
            Replace(index->right, passes);
            return;
        }
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(slot);
            base(call->callee);
            for (auto &argument : call->arguments)
                Replace(argument, passes);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(slot);
            base(call->calledOn);
            for (auto &argument : call->arguments)
                Replace(argument, passes);
            return;
        }
        default:
            ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) { Replace(const_cast<std::shared_ptr<Expression> &>(child), passes); });
        }
    }

    bool Emit(std::shared_ptr<Statement> statement, const ASTNode *source, Passes &passes) {
        if (!passes.emitted.insert(source).second && ++passes.repeats > kPassRepeats) {
            return false;
        }
        passes.out.push_back(std::move(statement));
        return true;
    }

    bool EmitAsWritten(const std::shared_ptr<Statement> &statement, Passes &passes) {
        if (!Emit(statement, statement.get(), passes))
            return false;
        passes.asWritten.insert(statement.get());
        return true;
    }

    static void CopyAsWritten(std::vector<std::shared_ptr<Statement>> &out, const boost::unordered_flat_set<const Statement *> &asWritten) {
        for (auto &statement : out) {
            if (!statement)
                continue;
            if (asWritten.contains(statement.get()))
                statement = CloneStatement(statement);
            else if (statement->nodeKind == ASTNodeKind::BlockStatement)
                CopyAsWritten(static_cast<BlockStatementNode *>(statement.get())->body, asWritten);
        }
    }

    // stores what the passes kept to themselves back into the locals `statement` reads directly
    bool Materialize(Passes &passes, const std::shared_ptr<Statement> &statement) {
        for (const auto &name : KnownNames(passes, statement)) {
            const auto target = passes.targets.find(name);
            if (target == passes.targets.end() || !target->second)
                return false;
            passes.out.push_back(Fission::MakeShared<AssignmentStatementNode>(CloneExpression(target->second), Literal(**Known(passes, name))));
        }
        return true;
    }

    void Forget(Passes &passes, const std::shared_ptr<Statement> &statement) {
        std::vector<std::string> written;
        Writes(statement, written);
        for (const auto &name : written)
            if (auto *value = Known(passes, name))
                value->reset();
    }

    void Introduce(Passes &passes, std::vector<Shadow> &saved, const std::string &name, const std::shared_ptr<Expression> &target, std::optional<Constant> value) {
        const auto local = passes.locals.find(name);
        const auto named = passes.targets.find(name);
        Shadow shadow{name, std::nullopt, named != passes.targets.end() ? named->second : nullptr};
        if (local != passes.locals.end())
            shadow.previous.emplace(local->second);
        saved.push_back(std::move(shadow));
        passes.locals[name] = Captured(passes, name) ? std::nullopt : std::move(value);
        passes.targets[name] = target;
    }

    void Introduce(Passes &passes, std::vector<Shadow> &saved, const std::shared_ptr<Expression> &target, std::optional<Constant> value) {
        if (const auto *name = NameOf(target)) {
            Introduce(passes, saved, *name, target, std::move(value));
            return;
        }
        ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) { Introduce(passes, saved, child, std::nullopt); });
    }

    // a statement the passes cannot run ahead of time goes out as written, over locals that hold what the passes tracked
    Flow AsIs(Passes &passes, const std::shared_ptr<Statement> &statement) {
        if (!Materialize(passes, statement) || !EmitAsWritten(statement, passes))
            return Flow::Fail;
        Forget(passes, statement);
        return Flow::Next;
    }

    // runs one lexical block of a pass; its locals end with it
    template <typename Body> Flow Scoped(Passes &passes, Body &&body) {
        const size_t mark = passes.out.size();
        std::vector<Shadow> saved;
        const Flow flow = body(saved);
        for (auto it = saved.rbegin(); it != saved.rend(); ++it) {
            if (it->previous)
                passes.locals[it->name] = *it->previous;
            else
                passes.locals.erase(it->name);
            if (it->target)
                passes.targets[it->name] = it->target;
            else
                passes.targets.erase(it->name);
        }
        if (flow != Flow::Fail && NeedsScope(std::span<const std::shared_ptr<Statement>>(passes.out).subspan(mark))) {
            auto scope = Fission::MakeShared<BlockStatementNode>();
            scope->body.assign(std::make_move_iterator(passes.out.begin() + static_cast<std::ptrdiff_t>(mark)), std::make_move_iterator(passes.out.end()));
            scope->bEmitAsDoBlock = true;
            passes.out.resize(mark);
            passes.out.push_back(std::move(scope));
        }
        return flow;
    }

    Flow RunBlock(Passes &passes, const std::vector<std::shared_ptr<Statement>> &body) {
        return Scoped(passes, [&](std::vector<Shadow> &saved) { return RunStatements(passes, body, saved); });
    }

    Flow RunStatements(Passes &passes, const std::vector<std::shared_ptr<Statement>> &body, std::vector<Shadow> &saved) {
        for (const auto &statement : body) {
            if (!statement || statement->nodeKind == ASTNodeKind::Comment)
                continue;
            if (++passes.steps > kPassSteps)
                return Flow::Fail;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            switch (subject->nodeKind) {
            case ASTNodeKind::BreakStatement:
                return Flow::Break;
            case ASTNodeKind::ContinueStatement:
                return Flow::Continue;
            case ASTNodeKind::ReturnExpression: {
                auto copy = std::static_pointer_cast<ReturnStatementNode>(CloneStatement(statement));
                for (auto &value : copy->returnValues)
                    Replace(value, passes);
                return Emit(copy, statement.get(), passes) ? Flow::Return : Flow::Fail;
            }
            case ASTNodeKind::CompoundAssignment:
            case ASTNodeKind::AssignmentStatement: {
                const bool compound = subject->nodeKind == ASTNodeKind::CompoundAssignment;
                const auto &left = compound ? std::static_pointer_cast<CompoundBinaryExpressionNode>(subject)->left : std::static_pointer_cast<AssignmentStatementNode>(subject)->left;
                const auto &right = compound ? std::static_pointer_cast<CompoundBinaryExpressionNode>(subject)->right : std::static_pointer_cast<AssignmentStatementNode>(subject)->right;
                const auto *name = NameOf(left);
                if (!name && left->nodeKind != ASTNodeKind::MemberExpression && left->nodeKind != ASTNodeKind::IndexExpression)
                    return Flow::Fail;
                auto *value = name && !Captured(passes, *name) ? Known(passes, *name) : nullptr;
                if (value) {
                    const auto stored = compound ? Evaluate(Fission::MakeShared<BinaryExpressionNode>(std::static_pointer_cast<CompoundBinaryExpressionNode>(subject)->op, left, right))
                                                 : Evaluate(right);
                    if (stored && (!compound || *value)) {
                        *value = stored;
                        if (!passes.locals.contains(*name))
                            passes.written.try_emplace(*name, left);
                        continue;
                    }
                }
                // the target's own name is never replaced; an indexed target reads its base directly
                if ((compound || !name) && !Materialize(passes, Fission::MakeShared<ExpressionStatementNode>(left)))
                    return Flow::Fail;
                auto copy = CloneStatement(statement);
                const auto replaced = NodeCast<ExpressionStatementNode>(copy);
                const std::shared_ptr<ASTNode> inner = replaced && replaced->expression ? std::static_pointer_cast<ASTNode>(replaced->expression) : copy;
                Replace(compound ? std::static_pointer_cast<CompoundBinaryExpressionNode>(inner)->right : std::static_pointer_cast<AssignmentStatementNode>(inner)->right, passes);
                if (!Emit(copy, statement.get(), passes))
                    return Flow::Fail;
                if (value)
                    value->reset();
                continue;
            }
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(subject);
                auto value = declaration->value ? Evaluate(declaration->value) : std::optional<Constant>{std::monostate{}};
                const auto copy = std::static_pointer_cast<VariableDeclarationNode>(CloneStatement(declaration));
                Replace(copy->value, passes);
                if (!Emit(copy, statement.get(), passes))
                    return Flow::Fail;
                Introduce(passes, saved, declaration->identifier, NameOf(declaration->identifier) ? std::move(value) : std::nullopt);
                continue;
            }
            case ASTNodeKind::FunctionDeclarationNode: {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(subject);
                if (!EmitAsWritten(statement, passes))
                    return Flow::Fail;
                if (function->bIsLocalDeclaration)
                    Introduce(passes, saved, function->functionName, nullptr, std::nullopt);
                continue;
            }
            case ASTNodeKind::CallExpression:
            case ASTNodeKind::MethodCallExpression: {
                const bool plain = subject->nodeKind == ASTNodeKind::CallExpression;
                const auto expression = std::static_pointer_cast<Expression>(subject);
                const bool local = plain ? std::static_pointer_cast<CallExpressionNode>(expression)->bIsLocalDeclaration
                                         : std::static_pointer_cast<NameCallExpressionNode>(expression)->bIsLocalDeclaration;
                const auto &rets = plain ? std::static_pointer_cast<CallExpressionNode>(expression)->rets : std::static_pointer_cast<NameCallExpressionNode>(expression)->rets;
                if (!local && std::ranges::any_of(rets, [](const auto &ret) { return !NameOf(ret); }))
                    return Flow::Fail;
                auto copy = CloneStatement(statement);
                const auto replaced = NodeCast<ExpressionStatementNode>(copy);
                auto call = replaced && replaced->expression ? replaced->expression : std::static_pointer_cast<Expression>(copy);
                if (plain) {
                    const auto cloned = std::static_pointer_cast<CallExpressionNode>(call);
                    if (!NameOf(cloned->callee))
                        Replace(cloned->callee, passes);
                    for (auto &argument : cloned->arguments)
                        Replace(argument, passes);
                } else {
                    const auto cloned = std::static_pointer_cast<NameCallExpressionNode>(call);
                    if (!NameOf(cloned->calledOn))
                        Replace(cloned->calledOn, passes);
                    for (auto &argument : cloned->arguments)
                        Replace(argument, passes);
                }
                if (!Emit(copy, statement.get(), passes))
                    return Flow::Fail;
                for (const auto &ret : rets) {
                    if (local)
                        Introduce(passes, saved, ret, std::nullopt);
                    else if (auto *value = Known(passes, *NameOf(ret)))
                        value->reset();
                }
                continue;
            }
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(subject);
                std::shared_ptr<Expression> residue;
                const auto taken = Decide(branch->condition, residue);
                if (taken && residue)
                    return Flow::Fail;
                if (taken) {
                    const auto &arm = *taken ? branch->thenBranch : branch->elseBranch;
                    if (!arm)
                        continue;
                    if (const auto flow = RunBlock(passes, arm->body); flow != Flow::Next)
                        return flow;
                    continue;
                }
                if ((branch->thenBranch && LeavesLoop(branch->thenBranch->body)) || (branch->elseBranch && LeavesLoop(branch->elseBranch->body)))
                    return Flow::Fail;
                if (AsIs(passes, statement) == Flow::Fail)
                    return Flow::Fail;
                continue;
            }
            case ASTNodeKind::WhileStatement:
            case ASTNodeKind::RepeatStatement: {
                const bool repeat = subject->nodeKind == ASTNodeKind::RepeatStatement;
                const auto &condition = repeat ? std::static_pointer_cast<RepeatStatementNode>(subject)->condition
                                               : std::static_pointer_cast<WhileStatementNode>(subject)->condition;
                const auto &inner = repeat ? std::static_pointer_cast<RepeatStatementNode>(subject)->body : std::static_pointer_cast<WhileStatementNode>(subject)->body;
                std::shared_ptr<Expression> residue;
                const auto enter = repeat ? std::optional{true} : Decide(condition, residue);
                if (!inner || KnownNames(passes, statement).empty() || !enter || residue) {
                    if (AsIs(passes, statement) == Flow::Fail)
                        return Flow::Fail;
                    continue;
                }
                Flow flow = *enter ? Flow::Next : Flow::Break;
                for (size_t pass = 0; flow == Flow::Next || flow == Flow::Continue; ++pass) {
                    if (pass == kUnrollIterations)
                        return Flow::Fail;
                    flow = Scoped(passes, [&](std::vector<Shadow> &own) {
                        auto ran = RunStatements(passes, inner->body, own);
                        if (ran != Flow::Next && ran != Flow::Continue)
                            return ran;
                        // a repeat's test sees the body's locals; a while's runs before the next pass
                        const auto again = Decide(condition, residue);
                        if (!again || residue)
                            return Flow::Fail;
                        return *again != repeat ? Flow::Next : Flow::Break;
                    });
                }
                if (flow == Flow::Fail || flow == Flow::Return)
                    return flow;
                continue;
            }
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(subject);
                const auto start = Evaluate(loop->startVariable), limit = Evaluate(loop->maxIncreased);
                const auto step = loop->increaseBy ? Evaluate(loop->increaseBy) : std::optional<Constant>{1.0};
                const auto *a = start ? std::get_if<double>(&*start) : nullptr, *b = limit ? std::get_if<double>(&*limit) : nullptr;
                const auto *c = step ? std::get_if<double>(&*step) : nullptr;
                const auto *control = NameOf(loop->loopVariable);
                const bool finite = a && b && c && *c != 0 && Fission::IsFiniteDouble(*a) && Fission::IsFiniteDouble(*b) && Fission::IsFiniteDouble(*c);
                if (!finite || !control || !loop->lpLoopBody || Captured(passes, *control) || KnownNames(passes, statement).empty() ||
                    std::floor((*b - *a) / *c) >= static_cast<double>(kUnrollIterations)) {
                    if (AsIs(passes, statement) == Flow::Fail)
                        return Flow::Fail;
                    continue;
                }
                Flow flow = Flow::Next;
                for (double at = *a; (*c > 0 ? at <= *b : at >= *b) && (flow == Flow::Next || flow == Flow::Continue); at += *c)
                    flow = Scoped(passes, [&](std::vector<Shadow> &own) {
                        Introduce(passes, own, *control, loop->loopVariable, Constant{at});
                        return RunStatements(passes, loop->lpLoopBody->body, own);
                    });
                if (flow == Flow::Fail || flow == Flow::Return)
                    return flow;
                continue;
            }
            case ASTNodeKind::BlockStatement:
                if (const auto flow = RunBlock(passes, std::static_pointer_cast<BlockStatementNode>(subject)->body); flow != Flow::Next)
                    return flow;
                continue;
            default:
                if (AsIs(passes, statement) == Flow::Fail)
                    return Flow::Fail;
                continue;
            }
        }
        return Flow::Next;
    }

    // `name == literal` or `name ~= literal` anywhere in the statements, closures aside
    static bool TestsEquality(const std::vector<std::shared_ptr<Statement>> &statements, const std::string &name) {
        bool found = false;
        std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
            if (found || !expression || expression->nodeKind == ASTNodeKind::FunctionDeclarationNode || expression->nodeKind == ASTNodeKind::FunctionExpression)
                return;
            if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && (binary->op == "==" || binary->op == "~="))
                for (const auto &[side, other] : {std::pair{binary->left, binary->right}, std::pair{binary->right, binary->left}})
                    if (const auto *named = NameOf(side); named && *named == name && (AsLiteral<NumberLiteralNode>(other) || AsLiteral<StringLiteralNode>(other)))
                        found = true;
            ForEachSubExpression(expression, visit);
        };
        std::function<void(const std::vector<std::shared_ptr<Statement>> &)> walk = [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &statement : body) {
                if (found || !statement)
                    continue;
                ForEachStatementExpression(statement, visit);
                ForEachChildBlock(statement, walk);
            }
        };
        walk(statements);
        return found;
    }

    // a flattened dispatcher `while true` whose passes the constant state decides: the code it runs, in order
    std::optional<std::vector<std::shared_ptr<Statement>>> UnrollPasses(const WhileStatementNode &loop, const std::vector<std::shared_ptr<Statement>> &kept,
                                                                       bool &returns) {
        BindEntryValues(kept);
        auto &control = m_scopes.back();
        Passes passes;
        passes.loop = &loop.body->body;
        for (auto it = kept.rbegin(); it != kept.rend(); ++it) {
            const auto declaration = NodeCast<VariableDeclarationNode>(*it);
            const auto *name = declaration && !declaration->bExported ? NameOf(declaration->identifier) : nullptr;
            if (!name)
                break;
            passes.targets.try_emplace(*name, declaration->identifier);
        }
        // a state local set further up, with other code in between
        std::vector<std::string> written;
        for (const auto &statement : loop.body->body)
            Writes(statement, written);
        const Statements keptView{kept};
        m_straight = &keptView;
        Decides(&kept);
        for (const auto &name : written) {
            if (control.contains(name) || !IsLocal(name))
                continue;
            // The binding may be declared outside this block or initialized by an assignment before the loop;
            // find its last straight-line store so the entry value is known to the pass runner.
            std::optional<Constant> value;
            std::shared_ptr<Expression> target;
            const auto *outerStraight = std::exchange(m_straight, nullptr);
            for (auto it = kept.rbegin(); it != kept.rend(); ++it) {
                const auto &statement = *it;
                if (!statement)
                    continue;
                if (const auto assignment = NodeCast<AssignmentStatementNode>(statement);
                    assignment && NameOf(assignment->left) && *NameOf(assignment->left) == name) {
                    if (NameOf(assignment->left) && assignment->left->nodeKind == ASTNodeKind::IdentifierExpression &&
                        assignment->right && !DeclarationHoister::Mentions(assignment->right, name)) {
                        value = Evaluate(assignment->right);
                        target = assignment->left;
                    }
                    break;
                }
                if (const auto declaration = NodeCast<VariableDeclarationNode>(statement);
                    declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name) {
                    if (declaration->value && !DeclarationHoister::Mentions(declaration->value, name)) {
                        value = Evaluate(declaration->value);
                        target = declaration->identifier;
                    }
                    break;
                }
                if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement);
                    compound && NameOf(compound->left) && *NameOf(compound->left) == name)
                    break;
                std::vector<std::string> statementWrites;
                Writes(statement, statementWrites);
                if (std::ranges::find(statementWrites, name) != statementWrites.end())
                    break;
            }
            m_straight = outerStraight;
            if (value && target) {
                Declare(name, Binding{std::move(value), false, std::nullopt});
                passes.targets.try_emplace(name, std::move(target));
            }
        }
        m_straight = nullptr;
        Decides(nullptr);
        // a closure may store into a local it captures, unless nothing ever does
        for (auto &[name, binding] : control)
            if (binding.value && !binding.fixed && Captured(passes, name))
                binding.value.reset();
        // a dispatcher picks its arm by testing the state for equality; a counter the loop only bounds is the program's own loop
        const bool dispatches = std::ranges::any_of(control, [&](const auto &entry) {
            return entry.second.value.has_value() && TestsEquality(loop.body->body, entry.first);
        });
        Flow flow = dispatches ? Flow::Next : Flow::Fail;
        auto *const env = std::exchange(m_env, &passes.locals);
        // a pass reads only the control values (its own locals end with it), so a boundary state met again repeats until the
        // budget fails (Brent)
        using ControlState = std::vector<std::pair<std::optional<Constant>, std::optional<bool>>>;
        const auto snapshot = [&] {
            ControlState state;
            state.reserve(control.size());
            for (const auto &[_, binding] : control)
                state.emplace_back(binding.value, binding.truthy);
            return state;
        };
        const auto same = [](const ControlState &left, const ControlState &right) {
            return std::ranges::equal(left, right, [](const auto &a, const auto &b) {
                if (a.second != b.second || a.first.has_value() != b.first.has_value())
                    return false;
                if (!a.first)
                    return true;
                if (a.first->index() != b.first->index())
                    return false;
                // -0 and 0 compare equal but divide apart
                if (const auto *number = std::get_if<double>(&*a.first))
                    return std::bit_cast<uint64_t>(*number) == std::bit_cast<uint64_t>(std::get<double>(*b.first));
                return *a.first == *b.first;
            });
        };
        ControlState checkpoint;
        bool checkpointed = false;
        size_t power = 1, sinceCheckpoint = 0;
        for (size_t pass = 0; flow == Flow::Next || flow == Flow::Continue; ++pass) {
            if (pass == kPassRepeats) {
                flow = Flow::Fail;
                break;
            }
            auto state = snapshot();
            if (checkpointed && same(state, checkpoint)) {
                flow = Flow::Fail;
                break;
            }
            if (++sinceCheckpoint == power) {
                power *= 2;
                sinceCheckpoint = 0;
                checkpoint = std::move(state);
                checkpointed = true;
            }
            flow = RunBlock(passes, loop.body->body);
        }
        m_env = env;
        if (flow == Flow::Break)
            for (const auto &[name, target] : passes.written)
                if (const auto &value = control.at(name).value)
                    passes.out.push_back(Fission::MakeShared<AssignmentStatementNode>(CloneExpression(target), Literal(*value)));
        PopScope();
        if (flow != Flow::Break && flow != Flow::Return)
            return std::nullopt;
        returns = flow == Flow::Return;
        CopyAsWritten(passes.out, passes.asWritten);
        return std::move(passes.out);
    }

    // a `while true` whose every exit the constant control locals decide becomes the passes it makes
    bool Unroll(const WhileStatementNode &loop, std::vector<std::shared_ptr<Statement>> &kept, bool &unreachable) {
        BindEntryValues(kept);
        auto &control = m_scopes.back();
        if (std::ranges::none_of(control, [](const auto &entry) { return entry.second.value.has_value(); })) {
            PopScope();
            return false;
        }
        Unrolling unrolling;
        Flow flow = Flow::Next;
        for (size_t pass = 0; flow == Flow::Next || flow == Flow::Continue; ++pass) {
            if (pass == kUnrollIterations) {
                flow = Flow::Fail;
                break;
            }
            flow = Execute(loop.body->body, unrolling);
        }
        std::vector<std::pair<std::shared_ptr<Expression>, Constant>> finals;
        if (flow == Flow::Break)
            for (const auto &[name, target] : unrolling.written)
                finals.emplace_back(target, *control.at(name).value);
        PopScope();
        if (flow != Flow::Break && flow != Flow::Return)
            return false;
        for (const auto &[target, value] : finals)
            unrolling.out.push_back(Fission::MakeShared<AssignmentStatementNode>(CloneExpression(target), Literal(value)));
        unreachable = Splice(kept, unrolling.out);
        return true;
    }

    // `while true do` shapes that read as a plain loop; true when it replaced the loop
    bool Reshape(const WhileStatementNode &loop, std::vector<std::shared_ptr<Statement>> &kept, bool &unreachable) const {
        auto &body = loop.body->body;
        if (body.empty())
            return false;
        // a block wrapper left around the whole loop body hides its exit
        if (body.size() == 1) {
            if (const auto block = NodeCast<BlockStatementNode>(body.front());
                block && !block->body.empty() && block->body.back() && block->body.back()->nodeKind == ASTNodeKind::ReturnExpression &&
                !LeavesLoop(block->body)) {
                unreachable = Splice(kept, block->body);
                return true;
            }
        }
        // ends in a return no path skips: it runs once
        if (body.back() && body.back()->nodeKind == ASTNodeKind::ReturnExpression && !LeavesLoop(body)) {
            unreachable = Splice(kept, body);
            return true;
        }
        if (IsBreak(body.back()) && !LeavesLoop(std::span(body).first(body.size() - 1))) {
            body.pop_back();
            Splice(kept, body);
            return true;
        }
        // a local only the `if` after it tests is that test's condition (a `while` test the lifter could not inline)
        if (const auto declaration = body.size() > 1 ? NodeCast<VariableDeclarationNode>(body.front()) : nullptr;
            declaration && declaration->value && declaration->extraIdentifiers.empty() && declaration->extraValues.empty() && NameOf(declaration->identifier))
            if (const auto guard = Guard(body[1])) {
                const std::string &name = *NameOf(declaration->identifier);
                const auto unary = NodeCast<UnaryExpressionNode>(guard->condition);
                const bool negated = unary && unary->op == "not " && NameOf(unary->operand) && *NameOf(unary->operand) == name;
                const bool plain = NameOf(guard->condition) && *NameOf(guard->condition) == name;
                if ((negated || plain) && !Free({guard->thenBranch, guard->elseBranch}, name) && !Free({body.begin() + 2, body.end()}, name)) {
                    guard->condition = negated ? Fission::MakeShared<UnaryExpressionNode>("not ", declaration->value) : declaration->value;
                    body.erase(body.begin());
                }
            }
        // `if c then <leave> end` first: the loop runs while c fails, then leaves the way the arm does
        if (const auto guard = Guard(body.front())) {
            auto &exit = guard->thenBranch->body;
            const auto &last = exit.back();
            const bool leaves = IsBreak(last) || (last && last->nodeKind == ASTNodeKind::ReturnExpression);
            if (leaves && !LeavesLoop(std::span(exit).first(exit.size() - 1)) && !LeavesLoop(std::span(body).subspan(1), false)) {
                auto reshaped = Fission::MakeShared<WhileStatementNode>();
                reshaped->condition = Negate(guard->condition);
                reshaped->body = Fission::MakeShared<BlockStatementNode>();
                reshaped->body->body.assign(body.begin() + 1, body.end());
                kept.push_back(std::move(reshaped));
                if (IsBreak(exit.back()))
                    exit.pop_back();
                unreachable = Splice(kept, exit);
                return true;
            }
        }
        // trailing `if c then break end` tests with nothing able to skip them: a repeat until any of them holds
        size_t tests = 0;
        while (tests < body.size()) {
            const auto guard = Guard(body[body.size() - 1 - tests]);
            if (!guard || guard->thenBranch->body.size() != 1 || !IsBreak(guard->thenBranch->body.front()))
                break;
            ++tests;
        }
        const auto prefix = std::span(body).first(body.size() - tests);
        // a last `if c then <leave> end` whose arm reads nothing the body declares: repeat until c, then leave
        if (tests == 0 && body.size() > 1 && !LeavesLoop(std::span(body).first(body.size() - 1)) &&
            !NeedsScope(std::span(body).first(body.size() - 1))) {
            const auto guard = Guard(body.back());
            auto *exit = guard ? &guard->thenBranch->body : nullptr;
            const auto &last = exit ? exit->back() : nullptr;
            if (exit && (IsBreak(last) || (last && last->nodeKind == ASTNodeKind::ReturnExpression)) &&
                !LeavesLoop(std::span(*exit).first(exit->size() - 1))) {
                auto repeat = Fission::MakeShared<RepeatStatementNode>();
                repeat->body = Fission::MakeShared<BlockStatementNode>();
                repeat->body->body.assign(body.begin(), body.end() - 1);
                repeat->condition = guard->condition;
                kept.push_back(std::move(repeat));
                if (IsBreak(exit->back()))
                    exit->pop_back();
                unreachable = Splice(kept, *exit);
                return true;
            }
        }
        if (tests == 0 || LeavesLoop(prefix))
            return false;
        auto repeat = Fission::MakeShared<RepeatStatementNode>();
        repeat->body = Fission::MakeShared<BlockStatementNode>();
        repeat->body->body.assign(prefix.begin(), prefix.end());
        for (size_t index = body.size() - tests; index < body.size(); ++index) {
            const auto &test = NodeCast<IfStatementNode>(body[index])->condition;
            repeat->condition = repeat->condition ? Fission::MakeShared<BinaryExpressionNode>("or", repeat->condition, test) : test;
        }
        kept.push_back(std::move(repeat));
        return true;
    }

    // statement kinds and block sizes agree all the way down; rendering, which costs far more, settles the rest
    static bool SameShape(const std::vector<std::shared_ptr<Statement>> &a, const std::vector<std::shared_ptr<Statement>> &b) {
        if (a.size() != b.size())
            return false;
        for (size_t index = 0; index < a.size(); ++index) {
            if (!a[index] || !b[index]) {
                if (a[index] != b[index])
                    return false;
                continue;
            }
            if (a[index]->nodeKind != b[index]->nodeKind)
                return false;
            std::vector<std::vector<std::shared_ptr<Statement>> *> left, right;
            ForEachChildBlock(a[index], [&](std::vector<std::shared_ptr<Statement>> &body) { left.push_back(&body); });
            ForEachChildBlock(b[index], [&](std::vector<std::shared_ptr<Statement>> &body) { right.push_back(&body); });
            if (left.size() != right.size())
                return false;
            for (size_t block = 0; block < left.size(); ++block)
                if (!SameShape(*left[block], *right[block]))
                    return false;
        }
        return true;
    }

    static std::string Render(const std::vector<std::shared_ptr<Statement>> &body) {
        SourceGenerator generator;
        for (const auto &statement : body)
            if (statement)
                statement->Accept(&generator);
        return generator.buffer.str();
    }

    // places a block that runs exactly once where the statement that held it was; true when nothing after it can run
    static bool Splice(std::vector<std::shared_ptr<Statement>> &kept, std::vector<std::shared_ptr<Statement>> &body) {
        // nothing after an arm that always leaves can run, and Luau rejects it after a bare `return`
        const auto last = body.empty() ? nullptr : body.back();
        const bool leaves = last && (last->nodeKind == ASTNodeKind::ReturnExpression || last->nodeKind == ASTNodeKind::BreakStatement ||
                                     last->nodeKind == ASTNodeKind::ContinueStatement);
        // a trailing exit ends this block, so only what comes before it can be stranded
        if (NeedsScope(std::span<const std::shared_ptr<Statement>>(body).first(body.size() - (leaves ? 1 : 0)))) {
            auto scope = Fission::MakeShared<BlockStatementNode>();
            scope->body = std::move(body);
            scope->bEmitAsDoBlock = true;
            kept.push_back(std::move(scope));
        } else {
            for (auto &inner : body)
                kept.push_back(std::move(inner));
        }
        return leaves;
    }

    // a numeric `for` whose constant range runs no iteration
    bool EmptyRange(const ForNumericNode &loop) const {
        const auto start = Evaluate(loop.startVariable), limit = Evaluate(loop.maxIncreased);
        const auto step = loop.increaseBy ? Evaluate(loop.increaseBy) : std::optional<Constant>{1.0};
        if (!start || !limit || !step)
            return false;
        const auto *a = std::get_if<double>(&*start), *b = std::get_if<double>(&*limit), *c = std::get_if<double>(&*step);
        return a && b && c && Fission::IsFiniteDouble(*a) && Fission::IsFiniteDouble(*b) && ((*c > 0 && *a > *b) || (*c < 0 && *a < *b));
    }

    // the values the locals declared right before `kept`'s end hold when control reaches it
    void BindEntryValues(const std::vector<std::shared_ptr<Statement>> &kept) {
        auto first = kept.end();
        while (first != kept.begin()) {
            const auto &statement = *(first - 1);
            if (!statement)
                break;
            if (statement->nodeKind == ASTNodeKind::Comment) {
                --first;
                continue;
            }
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            if (!declaration || declaration->bExported || !NameOf(declaration->identifier))
                break;
            --first;
        }
        // in order: each initializer sees the locals declared before it, not a later one of the same name
        m_scopes.emplace_back();
        Decides(&kept);
        for (auto statement = first; statement != kept.end(); ++statement) {
            if (!*statement || (*statement)->nodeKind == ASTNodeKind::Comment)
                continue;
            const auto declaration = NodeCast<VariableDeclarationNode>(*statement);
            if (!declaration)
                continue;
            const Past past{m_past};
            auto value = declaration->value ? Evaluate(declaration->value) : std::optional<Constant>{std::monostate{}};
            Declare(*NameOf(declaration->identifier), Binding{std::move(value), declaration->value && m_unwritten.contains(&declaration->bConst), std::nullopt});
        }
        Decides(nullptr);
    }

    // a value keeps the table reads it was written with; only a test's outcome may rest on a sealed table's entries
    mutable bool m_inValue = false;
    void SimplifyValue(std::shared_ptr<Expression> &slot) {
        const bool outer = std::exchange(m_inValue, true);
        Simplify(slot);
        m_inValue = outer;
    }

    void Simplify(std::shared_ptr<Expression> &slot) {
        if (!slot)
            return;
        if (slot->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            WalkFunction(*std::static_pointer_cast<FunctionDeclarationNode>(slot));
            return;
        }
        if (const auto binary = slot->nodeKind == ASTNodeKind::BinaryExpression ? std::static_pointer_cast<BinaryExpressionNode>(slot) : nullptr;
            binary && (binary->op == "and" || binary->op == "or")) {
            Simplify(binary->left);
            if (const auto left = Evaluate(binary->left)) {
                const bool keepLeft = Truthy(*left) == (binary->op == "or");
                if ((keepLeft || !Multiple(binary->right)) && !Lossy(keepLeft ? binary->right : binary->left)) {
                    auto kept = keepLeft ? binary->left : binary->right;
                    slot = std::move(kept);
                    if (!keepLeft)
                        Simplify(slot);
                    return;
                }
            }
            Simplify(binary->right);
            return;
        }
        if (const auto choice = slot->nodeKind == ASTNodeKind::IfExpression ? std::static_pointer_cast<IfExpressionNode>(slot) : nullptr) {
            Simplify(choice->condition);
            if (const auto condition = Evaluate(choice->condition); condition && !Multiple(Truthy(*condition) ? choice->thenExpr : choice->elseExpr) &&
                                                                    !Lossy(choice->condition) && !Lossy(Truthy(*condition) ? choice->elseExpr : choice->thenExpr)) {
                auto kept = Truthy(*condition) ? choice->thenExpr : choice->elseExpr;
                slot = std::move(kept);
                Simplify(slot);
                return;
            }
            Simplify(choice->thenExpr);
            Simplify(choice->elseExpr);
            return;
        }
        ForEachSubExpression(slot, [&](const std::shared_ptr<Expression> &child) { Simplify(const_cast<std::shared_ptr<Expression> &>(child)); });
        if (const auto inlined = Outlined(slot, false))
            slot = inlined;
    }

    void WalkFunction(FunctionDeclarationNode &function) {
        m_walked.ForgetClosure(&function);
        m_ahead.ForgetClosure(&function);
        m_scopes.emplace_back();
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                Bind(argument->argumentName);
        auto continuation = std::exchange(m_continuation, {});
        auto containers = std::exchange(m_containers, {});
        const bool inValue = std::exchange(m_inValue, false);
        const auto *straight = std::exchange(m_straight, nullptr);
        const auto *block = m_block;
        if (function.lpFunctionBody) {
            try {
                WalkBlock(function.lpFunctionBody->body);
            } catch (...) {
                // The enclosing WalkBlock's Resume guard pops these on unwind; restore the moved-out stacks
                // first so the destructor does not pop an empty vector when a deadline exception aborts.
                m_continuation = std::move(continuation);
                m_containers = std::move(containers);
                throw;
            }
        }
        m_straight = straight;
        Decides(block);
        m_inValue = inValue;
        m_continuation = std::move(continuation);
        m_containers = std::move(containers);
        PopScope();
    }

    // the name a test reads directly, and whether it holds when the test passes
    const std::string *Tested(const std::shared_ptr<Expression> &condition, bool &holds) const {
        holds = true;
        auto tested = condition;
        while (const auto unary = NodeCast<UnaryExpressionNode>(tested)) {
            if (unary->op != "not ")
                return nullptr;
            holds = !holds;
            tested = unary->operand;
        }
        const auto *name = NameOf(tested);
        const auto *binding = name ? Find(*name) : nullptr;
        return binding && binding->fixed ? name : nullptr;
    }

    void WalkScoped(const std::shared_ptr<BlockStatementNode> &block, const std::vector<std::shared_ptr<Expression>> &bindings = {},
                    const std::string *known = nullptr, const bool truthy = false) {
        std::optional<Binding> fact;
        if (known) {
            fact = *Find(*known);
            fact->truthy = truthy;
        }
        m_scopes.emplace_back();
        if (fact)
            Declare(*known, std::move(*fact));
        for (const auto &binding : bindings)
            Bind(binding);
        if (block)
            WalkBlock(block->body);
        PopScope();
    }

    // a pruned arm can leave `continue` as a loop body's last statement, where it does nothing
    static void TrimContinue(const std::shared_ptr<BlockStatementNode> &body) {
        while (body && !body->body.empty() && body->body.back() && body->body.back()->nodeKind == ASTNodeKind::ContinueStatement)
            body->body.pop_back();
    }

    // splicing an arm in place leaks its locals and can strand a `return` or `break` mid-block
    static bool NeedsScope(const std::span<const std::shared_ptr<Statement>> body) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            switch (subject->nodeKind) {
            case ASTNodeKind::VariableDeclaration:
            case ASTNodeKind::ReturnExpression:
            case ASTNodeKind::BreakStatement:
            case ASTNodeKind::ContinueStatement:
                return true;
            case ASTNodeKind::FunctionDeclarationNode:
                if (std::static_pointer_cast<FunctionDeclarationNode>(subject)->bIsLocalDeclaration)
                    return true;
                break;
            case ASTNodeKind::CallExpression:
                if (std::static_pointer_cast<CallExpressionNode>(subject)->bIsLocalDeclaration)
                    return true;
                break;
            case ASTNodeKind::MethodCallExpression:
                if (std::static_pointer_cast<NameCallExpressionNode>(subject)->bIsLocalDeclaration)
                    return true;
                break;
            default:
                break;
            }
        }
        return false;
    }

    template <typename Call> void BindCallResults(Call &call) {
        if (!call.bIsLocalDeclaration)
            return;
        for (const auto &ret : call.rets) {
            Bind(ret, std::nullopt, m_unwritten.contains(&call.bConst));
            if (const auto *name = NameOf(ret))
                m_scopes.back().at(*name).open = !m_captured.contains(&call.bConst);
        }
    }

    // `t.k = a` right before `t.k = b`, where `t = {}` was built here and only had fields stored since: with no
    // metatable and nobody else holding it, the first store is never seen
    static void DropOverwrittenFields(std::vector<std::shared_ptr<Statement>> &body) {
        DeclarationHoister::MentionCache mentions;
        const auto store = [](const std::shared_ptr<Statement> &statement, const std::string &table) -> const std::string * {
            const auto assignment = NodeCast<AssignmentStatementNode>(statement);
            std::shared_ptr<Expression> base, index;
            if (!assignment || !Access(assignment->left, base, index))
                return nullptr;
            const auto key = AsLiteral<StringLiteralNode>(index);
            const auto *name = NameOf(base);
            return key && name && *name == table && !DeclarationHoister::Mentions(assignment->right, table) ? &key->value : nullptr;
        };
        for (size_t at = 0; at < body.size(); ++at) {
            const auto declaration = NodeCast<VariableDeclarationNode>(body[at]);
            const auto fresh = declaration ? AsLiteral<TableLiteralNode>(declaration->value) : nullptr;
            const auto *table = fresh && fresh->expressions.empty() ? NameOf(declaration->identifier) : nullptr;
            if (!table)
                continue;
            for (size_t next = at + 1; next < body.size(); ++next) {
                if (!body[next] || !mentions.Mentions(body[next], *table))
                    continue;
                const auto *key = store(body[next], *table);
                if (!key)
                    break;
                const auto *again = next + 1 < body.size() ? store(body[next + 1], *table) : nullptr;
                if (again && *again == *key && Pure(NodeCast<AssignmentStatementNode>(body[next])->right))
                    body.erase(body.begin() + static_cast<std::ptrdiff_t>(next--));
            }
        }
    }

    // a statement that declares a name the rest of its block sees, or ends the block early
    static bool Binds(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration:
        case ASTNodeKind::ReturnExpression:
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
            return true;
        case ASTNodeKind::FunctionDeclarationNode:
            return std::static_pointer_cast<FunctionDeclarationNode>(statement)->bIsLocalDeclaration;
        case ASTNodeKind::CallExpression: {
            const auto call = std::static_pointer_cast<CallExpressionNode>(statement);
            return call->bIsLocalDeclaration && !call->rets.empty();
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto call = std::static_pointer_cast<NameCallExpressionNode>(statement);
            return call->bIsLocalDeclaration && !call->rets.empty();
        }
        default:
            if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement))
                return wrapped->expression && wrapped->expression != statement && Binds(wrapped->expression);
            return false;
        }
    }

    // `if c then A end if c then B end` over a local nothing writes again tests once, when A leaves nothing B could see
    void MergeRepeatedGuards(std::vector<std::shared_ptr<Statement>> &body) const {
        const auto lone = [](const std::shared_ptr<IfStatementNode> &branch) {
            return branch && branch->thenBranch && (!branch->elseBranch || branch->elseBranch->body.empty());
        };
        for (size_t at = 0; at + 1 < body.size();) {
            const auto first = NodeCast<IfStatementNode>(body[at]), second = NodeCast<IfStatementNode>(body[at + 1]);
            bool holds = true, again = true;
            const auto *name = lone(first) ? Tested(first->condition, holds) : nullptr;
            const auto *other = lone(second) ? Tested(second->condition, again) : nullptr;
            if (!name || !other || *name != *other || holds != again || std::ranges::any_of(first->thenBranch->body, Binds)) {
                ++at;
                continue;
            }
            m_walked.Forget(first.get());
            m_ahead.Forget(first.get());
            m_lastingReads.erase(first.get());
            m_freeNames.Forget(first.get());
            ForgetFacts(first.get());
            auto &into = first->thenBranch->body;
            into.insert(into.end(), second->thenBranch->body.begin(), second->thenBranch->body.end());
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(at) + 1);
        }
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &body) {
        const auto ownTest = std::exchange(m_bodyTest, {});
        struct Walking {
            const std::vector<std::shared_ptr<Statement>> *&walking;
            const std::vector<std::shared_ptr<Statement>> *outer;
            ~Walking() { walking = outer; }
        } walking{m_walking, std::exchange(m_walking, &body)};
        std::vector<std::shared_ptr<Statement>> kept;
        kept.reserve(body.size());
        m_declarationCounts.try_emplace(&kept);
        struct Counted {
            boost::unordered_flat_map<const std::vector<std::shared_ptr<Statement>> *, DeclarationCounts> &counts;
            const std::vector<std::shared_ptr<Statement>> *block;
            ~Counted() { counts.erase(block); }
        } counted{m_declarationCounts, &kept};
        bool unreachable = false;
        // statements ahead are not walked yet, so until the block is edited a scan for `_` stays true for every later index:
        // none from `clearFrom` on, and the one at `mentionAt` does
        constexpr size_t unknown = std::numeric_limits<size_t>::max();
        size_t clearFrom = unknown, mentionAt = unknown;
        const Statement *mentioning = nullptr;
        const auto edited = [&] { clearFrom = mentionAt = unknown; };
        for (size_t index = 0; index < body.size(); ++index) {
            auto &statement = body[index];
            // a loop nothing breaks out of and that never ends on its own: what follows it never runs
            bool endless = false;
            const auto residueOf = [&](const std::shared_ptr<Expression> &residue) {
                bool clear = clearFrom != unknown && index + 1 >= clearFrom;
                if (!clear && !(mentionAt != unknown && mentionAt > index && body[mentionAt].get() == mentioning)) {
                    const auto found = std::find_if(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, body.end(),
                                                    [](const std::shared_ptr<Statement> &later) { return DeclarationHoister::Mentions(later, "_"); });
                    clear = found == body.end();
                    if (clear)
                        clearFrom = index + 1;
                    else {
                        mentionAt = static_cast<size_t>(found - body.begin());
                        mentioning = found->get();
                    }
                }
                return Residue(residue, clear);
            };
            Fission::CheckDecompileDeadline();
            if (unreachable)
                break;
            if (!statement)
                continue;
            m_walked.Forget(statement.get());
            m_ahead.Forget(statement.get());
            m_lastingReads.erase(statement.get());
            m_freeNames.Forget(statement.get());
            ForgetFacts(statement.get());
            m_continuation.emplace_back(std::span(body).subspan(index + 1));
            m_containers.push_back(&statement);
            struct Resume {
                std::vector<std::span<const std::shared_ptr<Statement>>> &continuation;
                std::vector<const std::shared_ptr<Statement> *> &containers;
                ~Resume() {
                    continuation.pop_back();
                    containers.pop_back();
                }
            } resume{m_continuation, m_containers};
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            switch (subject->nodeKind) {
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(subject);
                const Statements keptView{kept};
                m_straight = &keptView;
                Decides(&kept);
                std::shared_ptr<Expression> residue;
                Simplify(branch->condition);
                const auto fallsThrough = [](const std::shared_ptr<BlockStatementNode> &arm) {
                    const auto last = arm && !arm->body.empty() ? arm->body.back() : nullptr;
                    return !last || (last->nodeKind != ASTNodeKind::ReturnExpression && last->nodeKind != ASTNodeKind::BreakStatement &&
                                     last->nodeKind != ASTNodeKind::ContinueStatement);
                };
                const auto literal = AsLiteral<BooleanLiteralNode>(branch->condition);
                const bool keep = !m_deep && (!branch->elseBranch || branch->elseBranch->body.empty()) && fallsThrough(branch->thenBranch) && !literal &&
                                  Truthy(Evaluate(branch->condition).value_or(Constant{false}));
                const auto decided = keep ? std::optional<bool>{} : Decide(branch->condition, residue);
                m_straight = nullptr;
                Decides(nullptr);
                if (const auto condition = decided) {
                    const auto chosen = *condition ? branch->thenBranch : branch->elseBranch;
                    if (residue)
                        kept.push_back(residueOf(residue));
                    if (!chosen || chosen->body.empty())
                        continue;
                    // an arm that declares nothing and runs to its end goes on as this block, where what ran before it is in view
                    if (const auto &last = chosen->body.back(); m_deep && !NeedsScope(chosen->body) && last && last->nodeKind != ASTNodeKind::ReturnExpression &&
                                                                last->nodeKind != ASTNodeKind::BreakStatement && last->nodeKind != ASTNodeKind::ContinueStatement) {
                        const auto arm = std::move(chosen->body);
                        body.insert(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, arm.begin(), arm.end());
                        edited();
                        continue;
                    }
                    {
                        const EnterArm arm{m_enclosing, {&chosen->body, Statements{kept}, &body}};
                        WalkScoped(chosen);
                    }
                    unreachable = Splice(kept, chosen->body);
                    continue;
                }
                bool holds = true;
                const auto *known = Tested(branch->condition, holds);
                const auto walkArm = [&](const std::shared_ptr<BlockStatementNode> &arm, const bool truthy) {
                    if (!arm || !m_deep || !Quiet(branch->condition)) {
                        WalkScoped(arm, {}, known, truthy);
                        return;
                    }
                    const EnterArm enter{m_enclosing, {&arm->body, Statements{kept}, &body}};
                    WalkScoped(arm, {}, known, truthy);
                };
                walkArm(branch->thenBranch, holds);
                walkArm(branch->elseBranch, !holds);
                // both arms do the same: only evaluating the test is left
                if (branch->thenBranch && branch->elseBranch && !branch->thenBranch->body.empty() &&
                    SameShape(branch->thenBranch->body, branch->elseBranch->body) && Render(branch->thenBranch->body) == Render(branch->elseBranch->body)) {
                    if (!Pure(branch->condition))
                        kept.push_back(residueOf(branch->condition));
                    unreachable = Splice(kept, branch->thenBranch->body);
                    continue;
                }
                if ((!branch->thenBranch || branch->thenBranch->body.empty()) && (!branch->elseBranch || branch->elseBranch->body.empty()) &&
                    Quiet(branch->condition) && !Lossy(branch->condition))
                    continue;
                // an empty arm ahead of an elseif chain is how the source wrote it; flipping would nest the chain
                if (!branch->bEmptyThen && (!branch->thenBranch || branch->thenBranch->body.empty()) && branch->elseBranch && !branch->elseBranch->body.empty() &&
                    !(branch->elseBranch->body.size() == 1 && branch->elseBranch->body[0] && branch->elseBranch->body[0]->nodeKind == ASTNodeKind::IfStatement)) {
                    branch->condition = Negate(branch->condition);
                    branch->thenBranch = std::move(branch->elseBranch);
                    branch->bFallthroughInElse = !branch->bFallthroughInElse;
                }
                break;
            }
            case ASTNodeKind::WhileStatement: {
                const auto loop = std::static_pointer_cast<WhileStatementNode>(subject);
                boost::unordered_flat_set<std::string> testWrites;
                if (m_deep)
                    AllWrites(statement, testWrites);
                std::shared_ptr<Expression> residue;
                std::optional<bool> entered;
                const bool conditionWritesLoop = std::ranges::any_of(testWrites, [&](const std::string &name) { return FreeIn(loop->condition, name); });
                {
                    const ScopedTestWrites testScope{m_testWrites, m_deep ? &testWrites : nullptr};
                    Simplify(loop->condition);
                    BindEntryValues(kept);
                    const Statements keptView{kept};
                    m_straight = m_deep ? &keptView : nullptr;
                    Decides(&kept);
                    entered = Decide(loop->condition, residue);
                    m_straight = nullptr;
                    Decides(nullptr);
                }
                PopScope();
                if (entered && !*entered) {
                    if (residue)
                        kept.push_back(residueOf(residue));
                    continue;
                }
                if (m_deep && loop->body && Quiet(loop->condition)) {
                    auto writes = std::make_shared<boost::unordered_flat_set<std::string>>();
                    AllWrites(statement, *writes);
                    const EnterArm enter{m_enclosing, {&loop->body->body, Statements{kept}, &body, std::move(writes)}};
                    WalkScoped(loop->body);
                } else {
                    WalkScoped(loop->body);
                }
                TrimContinue(loop->body);
                bool returns = false;
                std::optional<Constant> forever = Evaluate(loop->condition);
                const bool conditionWritesLoopKnown = forever && conditionWritesLoop;
                if (conditionWritesLoopKnown)
                    forever.reset();
                if (m_deep && forever && Truthy(*forever) && loop->body)
                    if (auto passes = UnrollPasses(*loop, kept, returns)) {
                        // what the passes run goes on as this block, where the walk prunes it like any other code
                        if (returns)
                            body.erase(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, body.end());
                        body.insert(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, passes->begin(), passes->end());
                        edited();
                        continue;
                    }
                // `while c do` around a dispatch on the state c reads: a `while true` that leaves once c fails
                if (m_deep && !forever && !conditionWritesLoopKnown && loop->body) {
                    auto guarded = Fission::MakeShared<WhileStatementNode>();
                    guarded->condition = Fission::MakeShared<BooleanLiteralNode>(true);
                    guarded->body = Fission::MakeShared<BlockStatementNode>();
                    auto exit = Fission::MakeShared<IfStatementNode>();
                    exit->condition = Negate(CloneExpression(loop->condition));
                    exit->thenBranch = Fission::MakeShared<BlockStatementNode>();
                    exit->thenBranch->body.push_back(Fission::MakeShared<BreakStatementNode>());
                    guarded->body->body.push_back(std::move(exit));
                    guarded->body->body.insert(guarded->body->body.end(), loop->body->body.begin(), loop->body->body.end());
                    if (auto passes = UnrollPasses(*guarded, kept, returns)) {
                        if (returns)
                            body.erase(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, body.end());
                        body.insert(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, passes->begin(), passes->end());
                        edited();
                        continue;
                    }
                }
                if (forever && Truthy(*forever) && loop->body && (Unroll(*loop, kept, unreachable) || Reshape(*loop, kept, unreachable)))
                    continue;
                // `while flag do ... flag = false end` entered with `flag` set runs its body once
                if (entered && *entered && !residue && loop->body && !loop->body->body.empty() && !LeavesLoop(loop->body->body)) {
                    const auto *flag = NameOf(loop->condition);
                    const auto reset = NodeCast<AssignmentStatementNode>(loop->body->body.back());
                    const auto *target = reset ? NameOf(reset->left) : nullptr;
                    const auto cleared = reset ? Evaluate(reset->right) : std::nullopt;
                    if (flag && target && *flag == *target && cleared && !Truthy(*cleared) &&
                        std::none_of(loop->body->body.begin(), loop->body->body.end() - 1,
                                     [&](const std::shared_ptr<Statement> &inner) { return DeclarationHoister::Mentions(inner, *flag); })) {
                        unreachable = Splice(kept, loop->body->body);
                        continue;
                    }
                }
                if (const auto forever = Evaluate(loop->condition); forever && Truthy(*forever) && loop->body && !LeavesLoop(loop->body->body, false))
                    endless = true;
                break;
            }
            case ASTNodeKind::RepeatStatement: {
                // the condition sees the body's locals
                const auto loop = std::static_pointer_cast<RepeatStatementNode>(subject);
                boost::unordered_flat_set<std::string> testWrites;
                if (m_deep)
                    AllWrites(statement, testWrites);
                const ScopedTestWrites testScope{m_testWrites, m_deep ? &testWrites : nullptr};
                // an `until` the body cannot change, already true on entry: the body runs once, as a block
                if (m_deep && loop->body && loop->condition && !LeavesLoop(loop->body->body)) {
                    const auto names = DeclarationHoister::MentionedNames(Fission::MakeShared<ExpressionStatementNode>(loop->condition));
                    boost::unordered_flat_set<std::string> writes;
                    AllWrites(statement, writes);
                    if (names && std::ranges::none_of(*names, [&](const std::string &name) {
                            return writes.contains(name) ||
                                   std::ranges::any_of(loop->body->body, [&](const auto &inner) { return DeclaresName(inner, name); });
                        })) {
                        std::shared_ptr<Expression> residue;
                        const Statements keptView{kept};
                        m_straight = &keptView;
                        Decides(&kept);
                        const auto once = Decide(loop->condition, residue);
                        m_straight = nullptr;
                        Decides(nullptr);
                        if (once && *once && !residue) {
                            auto block = Fission::MakeShared<BlockStatementNode>();
                            block->body = std::move(loop->body->body);
                            statement = std::move(block);
                            --index;
                            continue;
                        }
                    }
                }
                m_scopes.emplace_back();
                const std::vector<std::shared_ptr<Statement>> test{Fission::MakeShared<ExpressionStatementNode>(loop->condition)};
                m_continuation.emplace_back(test);
                m_containers.push_back(nullptr);
                m_bodyTest = test;
                if (loop->body)
                    WalkBlock(loop->body->body);
                m_bodyTest = {};
                m_continuation.pop_back();
                m_containers.pop_back();
                TrimContinue(loop->body);
                Simplify(loop->condition);
                PopScope();
                // `if c then break end` right before `until d`, with no `continue` able to skip it, is `until c or d`
                while (loop->body && loop->condition && !loop->body->body.empty()) {
                    const auto guard = Guard(loop->body->body.back());
                    if (!guard || guard->thenBranch->body.size() != 1 || !IsBreak(guard->thenBranch->body.front()) ||
                        LeavesLoop(std::span(loop->body->body).first(loop->body->body.size() - 1), true, false))
                        break;
                    loop->condition = Fission::MakeShared<BinaryExpressionNode>("or", guard->condition, loop->condition);
                    loop->body->body.pop_back();
                }
                if (const auto until = Evaluate(loop->condition); until && !Truthy(*until) && loop->body && !LeavesLoop(loop->body->body, false))
                    endless = true;
                break;
            }
            case ASTNodeKind::ForNumeric: {
                const auto loop = std::static_pointer_cast<ForNumericNode>(subject);
                Simplify(loop->startVariable);
                Simplify(loop->maxIncreased);
                Simplify(loop->increaseBy);
                const Statements keptView{kept};
                m_straight = m_deep ? &keptView : nullptr;
                Decides(&kept);
                const bool empty = EmptyRange(*loop);
                const auto start = Evaluate(loop->startVariable), limit = Evaluate(loop->maxIncreased);
                const auto step = loop->increaseBy ? Evaluate(loop->increaseBy) : std::optional<Constant>{1.0};
                m_straight = nullptr;
                Decides(nullptr);
                if (empty)
                    continue;
                m_scopes.emplace_back();
                Bind(loop->loopVariable);
                if (const auto *name = NameOf(loop->loopVariable); name && loop->lpLoopBody && step && std::holds_alternative<double>(*step)) {
                    std::vector<std::string> written;
                    for (const auto &inner : loop->lpLoopBody->body)
                        Writes(inner, written);
                    const bool steady = std::ranges::find(written, *name) == written.end() && std::ranges::none_of(loop->lpLoopBody->body, [&](const auto &inner) {
                                            return HasNestedClosure(inner) && ClosureWrites(inner, *name);
                                        });
                    const double by = std::get<double>(*step);
                    const auto *from = start ? std::get_if<double>(&*start) : nullptr;
                    const auto *to = limit ? std::get_if<double>(&*limit) : nullptr;
                    auto &control = m_scopes.back()[*name];
                    control.number = steady;
                    if (steady && by > 0) {
                        control.low = from ? std::optional{*from} : std::nullopt;
                        control.high = to ? std::optional{*to} : std::nullopt;
                    } else if (steady && by < 0) {
                        control.low = to ? std::optional{*to} : std::nullopt;
                        control.high = from ? std::optional{*from} : std::nullopt;
                    }
                }
                if (loop->lpLoopBody) {
                    auto loopWrites = std::make_shared<boost::unordered_flat_set<std::string>>();
                    AllWrites(statement, *loopWrites);
                    if (const auto *name = NameOf(loop->loopVariable))
                        loopWrites->insert(*name);
                    const EnterArm arm{m_enclosing, {&loop->lpLoopBody->body, Statements{kept}, &body, std::move(loopWrites)}};
                    WalkBlock(loop->lpLoopBody->body);
                }
                PopScope();
                TrimContinue(loop->lpLoopBody);
                if (const auto only = SingleIteration(start, limit, step); only && loop->lpLoopBody) {
                    auto &inner = loop->lpLoopBody->body;
                    const size_t runs = !inner.empty() && IsBreak(inner.back()) ? inner.size() - 1 : inner.size();
                    if (!LeavesLoop(std::span(inner).first(runs))) {
                        std::vector<std::shared_ptr<Statement>> once;
                        once.reserve(runs + 1);
                        const auto *control = NameOf(loop->loopVariable);
                        const auto body = std::span(inner).first(runs);
                        const bool mentioned = control && std::ranges::any_of(body, [&](const auto &s) { return DeclarationHoister::Mentions(s, *control); });
                        if (!control || mentioned) {
                            if (!control || !SubstitutableOnce(body, *control))
                                once.push_back(Fission::MakeShared<VariableDeclarationNode>(loop->loopVariable, Fission::MakeShared<NumberLiteralNode>(*only)));
                            else
                                SubstituteOnce(inner, *control, *only, runs);
                        }
                        for (size_t k = 0; k < runs; ++k)
                            once.push_back(std::move(inner[k]));
                        unreachable = Splice(kept, once);
                        continue;
                    }
                }
                break;
            }
            case ASTNodeKind::ForGeneral: {
                const auto loop = std::static_pointer_cast<ForGeneralNode>(subject);
                SimplifyValue(loop->generator);
                SimplifyValue(loop->state);
                SimplifyValue(loop->index);
                {
                    auto loopWrites = std::make_shared<boost::unordered_flat_set<std::string>>();
                    AllWrites(statement, *loopWrites);
                    for (const auto &variable : loop->loopVariables)
                        if (const auto *name = NameOf(variable))
                            loopWrites->insert(*name);
                    const EnterArm arm{m_enclosing, {loop->body ? &loop->body->body : nullptr, Statements{kept}, &body, std::move(loopWrites)}};
                    WalkScoped(loop->body, loop->loopVariables);
                }
                TrimContinue(loop->body);
                break;
            }
            case ASTNodeKind::FunctionDeclarationNode: {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(subject);
                if (function->bIsLocalDeclaration)
                    Declare(function->functionName, Binding{});
                WalkFunction(*function);
                break;
            }
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(subject);
                {
                    const Statements prefix{kept};
                    const auto *outerStraight = std::exchange(m_straight, m_deep ? &prefix : nullptr);
                    SimplifyValue(declaration->value);
                    m_straight = outerStraight;
                }
                std::optional<Constant> value;
                const bool fixed = declaration->value && m_unwritten.contains(&declaration->bConst);
                if (fixed)
                    value = Evaluate(declaration->value);
                Bind(declaration->identifier, std::move(value), fixed, m_numeric.contains(&declaration->bConst));
                if (const auto *name = NameOf(declaration->identifier); name && !declaration->bExported) {
                    auto &binding = m_scopes.back().at(*name);
                    binding.open = !m_captured.contains(&declaration->bConst);
                    if (m_sealed.contains(&declaration->bConst))
                        binding.table = AsLiteral<TableLiteralNode>(declaration->value);
                }
                break;
            }
            case ASTNodeKind::BlockStatement: {
                const auto block = std::static_pointer_cast<BlockStatementNode>(subject);
                if (m_deep && Splices(block->body, std::span(body).subspan(index + 1))) {
                    auto inner = std::move(block->body);
                    body.insert(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, inner.begin(), inner.end());
                    edited();
                    continue;
                }
                {
                    const EnterArm arm{m_enclosing, {&block->body, Statements{kept}, &body}};
                    WalkScoped(block);
                }
                break;
            }
            case ASTNodeKind::CallExpression:
            case ASTNodeKind::MethodCallExpression: {
                const auto expression = std::static_pointer_cast<Expression>(subject);
                const bool plain = subject->nodeKind == ASTNodeKind::CallExpression;
                const auto &rets = plain ? std::static_pointer_cast<CallExpressionNode>(expression)->rets : std::static_pointer_cast<NameCallExpressionNode>(expression)->rets;
                {
                    const Statements prefix{kept};
                    const auto *outerStraight = std::exchange(m_straight, m_deep ? &prefix : nullptr);
                    ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                        if (!std::ranges::contains(rets, child))
                            SimplifyValue(const_cast<std::shared_ptr<Expression> &>(child));
                    });
                    m_straight = outerStraight;
                }
                if (const auto inlined = rets.size() == 1 ? Outlined(expression, true) : nullptr) {
                    const auto call = std::static_pointer_cast<CallExpressionNode>(expression);
                    if (call->bIsLocalDeclaration) {
                        auto declaration = Fission::MakeShared<VariableDeclarationNode>(call->rets.front(), inlined);
                        declaration->bConst = call->bConst;
                        statement = std::move(declaration);
                    } else {
                        statement = Fission::MakeShared<AssignmentStatementNode>(call->rets.front(), inlined);
                    }
                    --index;
                    continue;
                }
                if (plain)
                    BindCallResults(*std::static_pointer_cast<CallExpressionNode>(expression));
                else
                    BindCallResults(*std::static_pointer_cast<NameCallExpressionNode>(expression));
                break;
            }
            default:
                if (const auto cls = NodeCast<ClassDeclarationNode>(statement); cls && m_classNames.contains(cls->className))
                {
                    Binding binding;
                    binding.cls = cls.get();
                    Declare(cls->className, binding);
                }
                {
                    const Statements prefix{kept};
                    const auto *outerStraight = std::exchange(m_straight, m_deep ? &prefix : nullptr);
                    ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { SimplifyValue(const_cast<std::shared_ptr<Expression> &>(slot)); });
                    m_straight = outerStraight;
                }
                ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) {
                    m_scopes.emplace_back();
                    WalkBlock(nested);
                    PopScope();
                });
                break;
            }
            kept.push_back(std::move(statement));
            unreachable = unreachable || endless;
        }
        DropOverwrittenFields(kept);
        // each pass can take out the last reader of what the other keeps
        for (size_t before = kept.size() + 1; before != kept.size();) {
            before = kept.size();
            DropDeadJunk(kept, ownTest);
            if (m_deep)
                DropWriteOnlyLocals(kept, ownTest);
        }
        MergeRepeatedGuards(kept);
        body = std::move(kept);
    }
};
