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
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <functional>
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
    explicit DeadArmPruner(const bool deep = true) : m_deep(deep) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        ConstLocalMarker marker;
        for (bool *flag : marker.UnwrittenFlags(statements))
            m_unwritten.insert(flag);
        for (bool *flag : marker.NumericFlags())
            m_numeric.insert(flag);
        m_captured = marker.CapturedFlags();
        for (bool *flag : marker.SealedFlags())
            m_sealed.insert(flag);
        m_scopes.emplace_back();
        WalkBlock(statements);
        PopScope();
    }

  private:
    bool m_deep = true;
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
    mutable const std::vector<std::shared_ptr<Statement>> *m_straight = nullptr;

    // a local declared in this block holds what its last plain write stored, while no closure could write it since
    std::optional<Constant> Current(const std::string &name) const {
        if (auto forward = Forward(*m_straight, name))
            return forward;
        // a stored value is read where it was stored, not here
        const auto *straight = std::exchange(m_straight, nullptr);
        const auto restore = [&](std::optional<Constant> value) {
            m_straight = straight;
            return value;
        };
        std::optional<Constant> stored;
        for (auto it = straight->rbegin(); it != straight->rend(); ++it) {
            const auto &statement = *it;
            if (!statement || !DeclarationHoister::Mentions(statement, name))
                continue;
            if (HasNestedClosure(statement))
                return restore(std::nullopt);
            const Past past{m_past};
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement);
                declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name) {
                if (!stored)
                    stored = declaration->value ? Evaluate(declaration->value) : std::optional<Constant>{std::monostate{}};
                return restore(stored);
            }
            const auto write = NodeCast<AssignmentStatementNode>(statement);
            if (stored)
                continue;
            if (!write || !NameOf(write->left) || *NameOf(write->left) != name || !(stored = Evaluate(write->right)))
                return restore(std::nullopt);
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
    // closures a forward run built: what they capture may change behind the run's back
    mutable std::vector<std::shared_ptr<Statement>> *m_runClosures = nullptr;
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

    // every local a statement may write through plain stores, compound stores or call results, nested blocks included
    static void Writes(const std::shared_ptr<Statement> &statement, std::vector<std::string> &names) {
        if (!statement)
            return;
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
        const auto targets = [&](const std::shared_ptr<Expression> &target) {
            if (const auto *name = NameOf(target))
                names.push_back(*name);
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
        Writes(statement, written);
        for (const auto &name : written)
            if (const auto it = Slot(name, env); it != env.end())
                it->second.reset();
    }

    // whether a run can follow its stores to a local from before it: no closure holding it may store behind the run's back
    bool Trusted(const std::string &name) const {
        if (m_anchor && *m_anchor == name)
            return true;
        return m_straight && Uncaptured(*m_straight, m_straight->size(), name) &&
               (!m_runClosures || std::ranges::none_of(*m_runClosures, [&](const auto &closure) { return ClosureMentions(closure, name); }));
    }

    // whether the local a store to `name` at `straight[at]` reaches is one no closure holds
    bool Uncaptured(const std::vector<std::shared_ptr<Statement>> &straight, const size_t at, const std::string &name) const {
        if (!Redeclared(name)) {
            const auto *binding = Find(name);
            return binding && binding->open;
        }
        // the block declares it: only a declaration ahead of the store makes it the block's own
        const auto ahead = std::span(straight).first(std::min(at, straight.size()));
        return std::ranges::any_of(ahead, [&](const auto &statement) { return DeclaresName(statement, name); }) &&
               std::ranges::none_of(straight, [&](const std::shared_ptr<Statement> &statement) { return ClosureMentions(statement, name); });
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
    bool Simulate(std::span<const std::shared_ptr<Statement>> statements, Env &env, int &budget, const bool scoped = true) const {
        const Past past{m_past};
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
            boost::unordered::erase_if(tables, [&](const auto &entry) { return DeclarationHoister::Mentions(statement, entry.first); });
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
                    m_exact = m_exact && entry && entry->nodeKind != ASTNodeKind::TableBinaryExpression && Evaluate(named ? pair->right : entry).has_value();
                }
        };
        bool ok = true;
        for (const auto &raw : statements) {
            if (!raw)
                continue;
            if (--budget < 0 || (HasNestedClosure(raw) && std::ranges::any_of(env, [&](const auto &entry) {
                                     return DeclarationHoister::Mentions(raw, entry.first);
                                 }))) {
                ok = false;
                break;
            }
            if (m_runClosures && HasNestedClosure(raw))
                m_runClosures->push_back(raw);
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
                m_exact = false;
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
        return ok;
    }

    // the constructor a local's last write in this block stored, when nothing since mentions it and no closure can reach it
    std::shared_ptr<TableLiteralNode> StraightTable(const std::string &name) const {
        if (!m_straight)
            return nullptr;
        for (auto it = m_straight->rbegin(); it != m_straight->rend(); ++it) {
            const auto &statement = *it;
            if (!statement || !DeclarationHoister::Mentions(statement, name))
                continue;
            if (HasNestedClosure(statement))
                return nullptr;
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement);
                declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name)
                return AsLiteral<TableLiteralNode>(declaration->value);
            const auto write = NodeCast<AssignmentStatementNode>(statement);
            const auto *binding = Find(name);
            if (!write || !NameOf(write->left) || *NameOf(write->left) != name || !binding || !binding->open)
                return nullptr;
            return AsLiteral<TableLiteralNode>(write->right);
        }
        return nullptr;
    }

    // the constructor `name` holds here: a run's own tracking is authoritative, since the statements ahead of it predate
    // its stores
    std::shared_ptr<TableLiteralNode> TableOf(const std::string &name, const Binding *binding) const {
        if (m_tables)
            if (auto table = RunTable(name))
                return table;
        if (binding && binding->table)
            return binding->table;
        if (m_tables || !m_straight)
            return nullptr;
        if (auto table = StraightTable(name))
            return table;
        std::shared_ptr<TableLiteralNode> table;
        if (m_deep)
            Forward(*m_straight, name, &table);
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
        for (const auto &statement : *m_straight) {
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const auto write = NodeCast<AssignmentStatementNode>(statement);
            const auto *stored = declaration ? NameOf(declaration->identifier) : write ? NameOf(write->left) : nullptr;
            if (stored && !tables.contains(*stored))
                if (auto table = StraightTable(*stored))
                    tables.emplace(*stored, std::move(table));
        }
    }

    // `table` after `table[key] = value`, or nothing when its entries cannot be told apart
    std::shared_ptr<TableLiteralNode> Store(const TableLiteralNode &table, const Constant &key, const Constant &value) const {
        const auto *number = std::get_if<double>(&key);
        if (std::holds_alternative<std::monostate>(key) || (number && std::isnan(*number)))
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
    std::optional<Constant> Forward(const std::vector<std::shared_ptr<Statement>> &straight, const std::string &name,
                                    std::shared_ptr<TableLiteralNode> *table = nullptr) const {
        for (size_t index = straight.size(); index-- > 0;) {
            const auto declaration = NodeCast<VariableDeclarationNode>(straight[index]);
            const auto write = NodeCast<AssignmentStatementNode>(straight[index]);
            // a plain store to a local no closure holds starts the run as well as its declaration
            if (!(declaration && NameOf(declaration->identifier) && *NameOf(declaration->identifier) == name) &&
                !(m_deep && write && NameOf(write->left) && *NameOf(write->left) == name && Uncaptured(straight, index, name)))
                continue;
            const Past past{m_past};
            // constructors stored ahead of the run that nothing has touched since enter it tracked
            Tables seeded;
            const std::vector<std::shared_ptr<Statement>> prefix(straight.begin(), straight.begin() + static_cast<std::ptrdiff_t>(index));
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
            std::vector<std::shared_ptr<Statement>> closures;
            auto *outerClosures = std::exchange(m_runClosures, &closures);
            auto *outerLost = std::exchange(m_lost, nullptr);
            const auto *outerAnchor = std::exchange(m_anchor, write ? &name : nullptr);
            const bool ok = Simulate(std::span(straight).subspan(index), env, budget, false);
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

    // junk an obfuscator leaves behind: a local, or a numeric loop over this block's locals, whose run has no effect but on
    // locals nothing reads afterwards
    void DropDeadJunk(std::vector<std::shared_ptr<Statement>> &kept) const {
        for (size_t index = kept.size(); index-- > 0;) {
            const auto declaration = NodeCast<VariableDeclarationNode>(kept[index]);
            const auto loop = NodeCast<ForNumericNode>(kept[index]);
            const auto store = NodeCast<AssignmentStatementNode>(kept[index]);
            std::vector<std::string> written;
            // an unread table is source the compiler kept after folding the reads of its constant fields
            if (declaration && NameOf(declaration->identifier) && !declaration->bExported && !declaration->bRetain && !declaration->type &&
                !AsLiteral<TableLiteralNode>(declaration->value))
                written.push_back(*NameOf(declaration->identifier));
            else if (loop)
                Writes(kept[index], written);
            else if (m_deep && store && NameOf(store->left) && IsLocal(*NameOf(store->left)))
                written.push_back(*NameOf(store->left));
            else
                continue;
            const auto later = std::span(kept).subspan(index + 1);
            const auto declaredAt = [&](const std::string &name) {
                for (size_t at = index; at-- > 0;)
                    if (const auto earlier = NodeCast<VariableDeclarationNode>(kept[at]); earlier && NameOf(earlier->identifier) && *NameOf(earlier->identifier) == name)
                        return at;
                return static_cast<size_t>(-1);
            };
            const auto read = [](const std::string &name) {
                return [&name](const std::shared_ptr<Statement> &statement) { return statement && DeclarationHoister::Mentions(statement, name); };
            };
            // a store is dead once a plain store that does not read it comes first; a declaration must go unmentioned
            const auto dead = [&](const std::string &name, const bool own) {
                for (const auto &statement : later) {
                    if (read(name)(statement))
                        return !declaration && m_deep && Overwrites(statement, name);
                    // a `break` or `continue` ahead of the store reaches code that may read it
                    if (!declaration && LeavesLoop(std::span(&statement, 1)))
                        return false;
                }
                return own && std::ranges::none_of(m_continuation, [&](const auto &rest) { return std::ranges::any_of(rest, read(name)); });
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
                    if (!dead(name, own) || (!own && (!m_deep || !Uncaptured(kept, index, name)))) {
                        live = true;
                        break;
                    }
                    if (own)
                        from = std::min(from, at);
                }
                Decides(outerBlock);
            }
            if (live)
                continue;
            const std::vector<std::shared_ptr<Statement>> prefix(kept.begin(), kept.begin() + static_cast<std::ptrdiff_t>(from));
            Env env;
            int budget = 4096;
            const auto *outerBlock = m_block;
            Decides(&kept);
            const Past past{m_past};
            auto *outerEnv = std::exchange(m_env, &env);
            const auto *outerStraight = std::exchange(m_straight, &prefix);
            const bool outerExact = std::exchange(m_exact, true);
            Tables tables;
            SeedTables(tables);
            auto *outerTables = std::exchange(m_tables, &tables);
            boost::unordered_flat_set<std::string> lost;
            auto *outerLost = std::exchange(m_lost, &lost);
            bool ok = Simulate(std::span(kept).subspan(from, index - from), env, budget, false);
            m_exact = true;
            ok = ok && Simulate(std::span(kept).subspan(index, 1), env, budget, false);
            ok = ok && m_exact;
            m_lost = outerLost;
            m_tables = outerTables;
            m_env = outerEnv;
            m_straight = outerStraight;
            m_exact = outerExact;
            Decides(outerBlock);
            if (ok)
                kept.erase(kept.begin() + static_cast<std::ptrdiff_t>(index));
        }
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
    struct Past {
        int &depth;
        explicit Past(int &depth) : depth(++depth) {}
        ~Past() { --depth; }
    };
    void Decides(const std::vector<std::shared_ptr<Statement>> *block) const {
        m_block = block;
        m_declared.clear();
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

    // a read at a point before the block's end may see an earlier local than the one the scopes hold under its name
    bool Redeclared(const std::string &name) const {
        if (!m_past || !m_block)
            return false;
        const auto [it, inserted] = m_declared.try_emplace(name, false);
        if (inserted)
            it->second = std::ranges::any_of(*m_block, [&](const auto &statement) { return DeclaresName(statement, name); });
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

    std::optional<Constant> Evaluate(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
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
            if (m_env)
                if (const auto it = m_env->find(*name); it != m_env->end())
                    return it->second;
            const auto *binding = Find(*name);
            if (binding && binding->value)
                return binding->value;
            if (!m_straight || (m_runClosures && std::ranges::any_of(*m_runClosures, [&](const auto &closure) {
                                    return DeclarationHoister::Mentions(closure, *name);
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
        if (!c)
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

    // `x > 5 and x <= 5` over a local that only holds numbers: comparing numbers runs nothing and no number passes every bound
    bool Contradicts(const std::shared_ptr<Expression> &expression) const {
        struct Range {
            double low = -Fission::InfinityDouble, high = Fission::InfinityDouble;
            bool lowOpen = false, highOpen = false;
        };
        std::unordered_map<std::string, Range> ranges;
        std::vector<std::shared_ptr<Expression>> pending{expression};
        bool compared = false;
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
            if (Fission::IsNaNDouble(*limit))
                return true;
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
        return compared && std::ranges::any_of(ranges, [](const auto &entry) {
                   const auto &range = entry.second;
                   return range.low > range.high || (range.low == range.high && (range.lowOpen || range.highOpen));
               });
    }

    // a test's truthiness when it is fixed; `residue` is the part that still has to run for its effects
    std::optional<bool> Decide(const std::shared_ptr<Expression> &expression, std::shared_ptr<Expression> &residue) const {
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
            if (const auto left = Decide(binary->left, first)) {
                if (*left != isAnd) {
                    residue = first;
                    return left;
                }
                const auto right = Decide(binary->right, second);
                if (!right || (first && second))
                    return std::nullopt;
                residue = first ? first : second;
                return right;
            }
            // `x and false` is falsy and `x or true` truthy whatever x gives, but x still runs
            if (const auto right = Decide(binary->right, second); right && *right != isAnd) {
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
        if (underscoreFree)
            return Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("_")), residue);
        auto test = Fission::MakeShared<IfStatementNode>();
        test->condition = std::move(residue);
        test->thenBranch = Fission::MakeShared<BlockStatementNode>();
        test->elseBranch = Fission::MakeShared<BlockStatementNode>();
        return test;
    }

    // the one iteration's loop variable value of a numeric `for` whose constant range runs exactly once
    std::optional<double> SingleIteration(const ForNumericNode &loop) const {
        const auto start = Evaluate(loop.startVariable), limit = Evaluate(loop.maxIncreased);
        const auto step = loop.increaseBy ? Evaluate(loop.increaseBy) : std::optional<Constant>{1.0};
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
    static bool LeavesLoop(const std::span<const std::shared_ptr<Statement>> body, const bool orContinue = true) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::BreakStatement || (orContinue && statement->nodeKind == ASTNodeKind::ContinueStatement))
                return true;
            if (const auto branch = NodeCast<IfStatementNode>(statement);
                branch && ((branch->thenBranch && LeavesLoop(branch->thenBranch->body, orContinue)) ||
                           (branch->elseBranch && LeavesLoop(branch->elseBranch->body, orContinue))))
                return true;
            if (const auto block = NodeCast<BlockStatementNode>(statement); block && LeavesLoop(block->body, orContinue))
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
        return std::ranges::any_of(control, [&](const auto &entry) { return entry.second.value && DeclarationHoister::Mentions(statement, entry.first); });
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
            const auto declaration = NodeCast<VariableDeclarationNode>(*(first - 1));
            if (!declaration || declaration->bExported || !NameOf(declaration->identifier))
                break;
            --first;
        }
        // in order: each initializer sees the locals declared before it, not a later one of the same name
        m_scopes.emplace_back();
        Decides(&kept);
        for (auto statement = first; statement != kept.end(); ++statement) {
            const auto declaration = NodeCast<VariableDeclarationNode>(*statement);
            const Past past{m_past};
            auto value = declaration->value ? Evaluate(declaration->value) : std::optional<Constant>{std::monostate{}};
            Declare(*NameOf(declaration->identifier), Binding{std::move(value), false, std::nullopt});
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
                if (keepLeft || !Multiple(binary->right)) {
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
            if (const auto condition = Evaluate(choice->condition); condition && !Multiple(Truthy(*condition) ? choice->thenExpr : choice->elseExpr)) {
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
    }

    void WalkFunction(FunctionDeclarationNode &function) {
        m_scopes.emplace_back();
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                Bind(argument->argumentName);
        auto continuation = std::exchange(m_continuation, {});
        const bool inValue = std::exchange(m_inValue, false);
        const auto *straight = std::exchange(m_straight, nullptr);
        const auto *block = m_block;
        if (function.lpFunctionBody)
            WalkBlock(function.lpFunctionBody->body);
        m_straight = straight;
        Decides(block);
        m_inValue = inValue;
        m_continuation = std::move(continuation);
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
        if (call.bIsLocalDeclaration)
            for (const auto &ret : call.rets)
                Bind(ret, std::nullopt, m_unwritten.contains(&call.bConst));
    }

    // `t.k = a` right before `t.k = b`, where `t = {}` was built here and only had fields stored since: with no
    // metatable and nobody else holding it, the first store is never seen
    static void DropOverwrittenFields(std::vector<std::shared_ptr<Statement>> &body) {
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
                if (!body[next] || !DeclarationHoister::Mentions(body[next], *table))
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
            auto &into = first->thenBranch->body;
            into.insert(into.end(), second->thenBranch->body.begin(), second->thenBranch->body.end());
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(at) + 1);
        }
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &body) {
        std::vector<std::shared_ptr<Statement>> kept;
        kept.reserve(body.size());
        bool unreachable = false;
        for (size_t index = 0; index < body.size(); ++index) {
            auto &statement = body[index];
            // a loop nothing breaks out of and that never ends on its own: what follows it never runs
            bool endless = false;
            const auto residueOf = [&](const std::shared_ptr<Expression> &residue) {
                return Residue(residue, std::none_of(body.begin() + static_cast<std::ptrdiff_t>(index) + 1, body.end(),
                                                     [](const std::shared_ptr<Statement> &later) { return DeclarationHoister::Mentions(later, "_"); }));
            };
            Fission::CheckDecompileDeadline();
            if (unreachable)
                break;
            if (!statement)
                continue;
            m_continuation.emplace_back(std::span(body).subspan(index + 1));
            struct Resume {
                std::vector<std::span<const std::shared_ptr<Statement>>> &continuation;
                ~Resume() { continuation.pop_back(); }
            } resume{m_continuation};
            const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
            const std::shared_ptr<ASTNode> subject = wrapped && wrapped->expression ? std::static_pointer_cast<ASTNode>(wrapped->expression) : statement;
            switch (subject->nodeKind) {
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(subject);
                m_straight = &kept;
                Decides(&kept);
                Simplify(branch->condition);
                std::shared_ptr<Expression> residue;
                const auto decided = Decide(branch->condition, residue);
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
                        continue;
                    }
                    WalkScoped(chosen);
                    unreachable = Splice(kept, chosen->body);
                    continue;
                }
                bool holds = true;
                const auto *known = Tested(branch->condition, holds);
                WalkScoped(branch->thenBranch, {}, known, holds);
                WalkScoped(branch->elseBranch, {}, known, !holds);
                // both arms do the same: only evaluating the test is left
                if (branch->thenBranch && branch->elseBranch && !branch->thenBranch->body.empty() &&
                    branch->thenBranch->body.size() == branch->elseBranch->body.size() && Render(branch->thenBranch->body) == Render(branch->elseBranch->body)) {
                    if (!Pure(branch->condition))
                        kept.push_back(residueOf(branch->condition));
                    unreachable = Splice(kept, branch->thenBranch->body);
                    continue;
                }
                // an empty arm ahead of an elseif chain is how the source wrote it; flipping would nest the chain
                if ((!branch->thenBranch || branch->thenBranch->body.empty()) && branch->elseBranch && !branch->elseBranch->body.empty() &&
                    !(branch->elseBranch->body.size() == 1 && branch->elseBranch->body[0] && branch->elseBranch->body[0]->nodeKind == ASTNodeKind::IfStatement)) {
                    branch->condition = Negate(branch->condition);
                    branch->thenBranch = std::move(branch->elseBranch);
                    branch->bFallthroughInElse = !branch->bFallthroughInElse;
                }
                break;
            }
            case ASTNodeKind::WhileStatement: {
                const auto loop = std::static_pointer_cast<WhileStatementNode>(subject);
                Simplify(loop->condition);
                std::shared_ptr<Expression> residue;
                BindEntryValues(kept);
                m_straight = m_deep ? &kept : nullptr;
                Decides(&kept);
                const auto entered = Decide(loop->condition, residue);
                m_straight = nullptr;
                Decides(nullptr);
                PopScope();
                if (entered && !*entered) {
                    if (residue)
                        kept.push_back(residueOf(residue));
                    continue;
                }
                WalkScoped(loop->body);
                TrimContinue(loop->body);
                if (const auto forever = Evaluate(loop->condition);
                    forever && Truthy(*forever) && loop->body && (Unroll(*loop, kept, unreachable) || Reshape(*loop, kept, unreachable)))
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
                m_scopes.emplace_back();
                const std::vector<std::shared_ptr<Statement>> test{Fission::MakeShared<ExpressionStatementNode>(loop->condition)};
                m_continuation.emplace_back(test);
                if (loop->body)
                    WalkBlock(loop->body->body);
                m_continuation.pop_back();
                TrimContinue(loop->body);
                Simplify(loop->condition);
                PopScope();
                // `if c then break end` right before `until d`, with nothing able to skip it, is `until c or d`
                while (loop->body && loop->condition && !loop->body->body.empty()) {
                    const auto guard = Guard(loop->body->body.back());
                    if (!guard || guard->thenBranch->body.size() != 1 || !IsBreak(guard->thenBranch->body.front()) ||
                        LeavesLoop(std::span(loop->body->body).first(loop->body->body.size() - 1)))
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
                m_straight = m_deep ? &kept : nullptr;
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
                                            return HasNestedClosure(inner) && DeclarationHoister::Mentions(inner, *name);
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
                if (loop->lpLoopBody)
                    WalkBlock(loop->lpLoopBody->body);
                PopScope();
                TrimContinue(loop->lpLoopBody);
                if (const auto only = SingleIteration(*loop); only && loop->lpLoopBody && !LeavesLoop(loop->lpLoopBody->body)) {
                    std::vector<std::shared_ptr<Statement>> once;
                    once.reserve(loop->lpLoopBody->body.size() + 1);
                    once.push_back(Fission::MakeShared<VariableDeclarationNode>(loop->loopVariable, Fission::MakeShared<NumberLiteralNode>(*only)));
                    for (auto &inner : loop->lpLoopBody->body)
                        once.push_back(std::move(inner));
                    unreachable = Splice(kept, once);
                    continue;
                }
                break;
            }
            case ASTNodeKind::ForGeneral: {
                const auto loop = std::static_pointer_cast<ForGeneralNode>(subject);
                SimplifyValue(loop->generator);
                SimplifyValue(loop->state);
                SimplifyValue(loop->index);
                WalkScoped(loop->body, loop->loopVariables);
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
                SimplifyValue(declaration->value);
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
            case ASTNodeKind::BlockStatement:
                WalkScoped(std::static_pointer_cast<BlockStatementNode>(subject));
                break;
            case ASTNodeKind::CallExpression:
            case ASTNodeKind::MethodCallExpression: {
                const auto expression = std::static_pointer_cast<Expression>(subject);
                const bool plain = subject->nodeKind == ASTNodeKind::CallExpression;
                const auto &rets = plain ? std::static_pointer_cast<CallExpressionNode>(expression)->rets : std::static_pointer_cast<NameCallExpressionNode>(expression)->rets;
                ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                    if (!std::ranges::contains(rets, child))
                        SimplifyValue(const_cast<std::shared_ptr<Expression> &>(child));
                });
                if (plain)
                    BindCallResults(*std::static_pointer_cast<CallExpressionNode>(expression));
                else
                    BindCallResults(*std::static_pointer_cast<NameCallExpressionNode>(expression));
                break;
            }
            default:
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { SimplifyValue(const_cast<std::shared_ptr<Expression> &>(slot)); });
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
        DropDeadJunk(kept);
        MergeRepeatedGuards(kept);
        body = std::move(kept);
    }
};
