// Places generated register declarations in the lowest scope dominating every access.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/DeadCodeSupport.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <memory>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#ifdef FISSION_VERIFY_MENTION_CACHE
inline thread_local const char *g_verifyPass = "";
#endif

class DeclarationHoister {
  public:
    // true when `statement` may read or write `name`
    static bool Mentions(const std::shared_ptr<Statement> &statement, const std::string &name) {
        NameProbe probe{name};
        CollectStatementMentions(statement, probe);
        return probe.Found();
    }

    // an expression walked as a statement yields only the names its statement kinds expose
    static bool Mentions(const std::shared_ptr<Expression> &expression, const std::string &name) {
        NameProbe probe{name};
        CollectExprMentions(expression, probe);
        return probe.Found();
    }

    // every name the statement mentions; nullopt when it may mention any name
    using NameSet = boost::unordered_flat_set<std::string>;

    static std::optional<NameSet> MentionedNames(const std::shared_ptr<Statement> &statement) {
        MentionSet set;
        CollectStatementMentions(statement, set);
        if (set.everything)
            return std::nullopt;
        return std::move(set.names);
    }

    // names as small ids, so the sets a cache composes level by level copy ids rather than strings
    class NameInterner {
      public:
        NameInterner() = default;
        NameInterner(const NameInterner &) = delete;
        NameInterner &operator=(const NameInterner &) = delete;
        NameInterner(NameInterner &&) = default;
        NameInterner &operator=(NameInterner &&) = default;
        uint32_t Intern(const std::string &name) {
            const auto [it, fresh] = m_ids.try_emplace(name, static_cast<uint32_t>(m_names.size()));
            if (fresh)
                m_names.push_back(&it->first);
            return it->second;
        }
        std::optional<uint32_t> Find(const std::string &name) const {
            const auto it = m_ids.find(name);
            return it == m_ids.end() ? std::nullopt : std::optional{it->second};
        }
        const std::string &Name(const uint32_t id) const { return *m_names[id]; }

      private:
        boost::unordered_node_map<std::string, uint32_t> m_ids;
        std::vector<const std::string *> m_names;
    };
    using IdSet = boost::unordered_flat_set<uint32_t>;

    // a closure's reads that none of its own bindings resolve
    struct ClosureReads {
        IdSet names;
        bool everything = false;
    };
    using ClosureCache = boost::unordered_node_map<std::shared_ptr<FunctionDeclarationNode>, ClosureReads>;
    // a MentionSet that walks each closure once and reuses its reads at every enclosing level
    struct CachedMentionSet {
        IdSet names;
        bool everything = false;
        ClosureCache *closures = nullptr;
        NameInterner *interner = nullptr;
        void Add(const std::string &name) { names.insert(interner->Intern(name)); }
    };

    // Per-statement mention sets built from the children's cached sets, so a deep tree is walked once rather than once
    // per enclosing level. Keys are node addresses: Forget a statement before it is replaced or freed.
    class MentionCache {
      public:
        using Names = std::optional<IdSet>; // nullopt: may mention any name

        bool Mentions(const std::shared_ptr<Statement> &statement, const std::string &name) {
            if (!statement)
                return false;
            return Holds(Of(statement), name);
        }
        bool Holds(const Names &names, const std::string &name) const {
            if (!names)
                return true;
            const auto id = m_interner.Find(name);
            return id && names->contains(*id);
        }
        const std::string &Name(const uint32_t id) const { return m_interner.Name(id); }
        std::optional<uint32_t> Find(const std::string &name) const { return m_interner.Find(name); }

        const Names &Of(const std::shared_ptr<Statement> &statement) {
            const auto &names = Compose(statement);
#ifdef FISSION_VERIFY_MENTION_CACHE
            bool movedOut = false;
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { movedOut = movedOut || std::ranges::any_of(body, [](const auto &c) { return !c; }); });
            std::optional<NameSet> spelled;
            if (names) {
                spelled.emplace();
                for (const auto id : *names)
                    spelled->insert(Name(id));
            }
            if (!movedOut && MentionedNames(statement) != spelled) {
                const auto fresh = MentionedNames(statement);
                size_t nulls = 0, total = 0;
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { for (const auto &c : body) { ++total; nulls += !c; } });
                std::fprintf(stderr, "mention cache stale at statement kind %d in %s: cached %d/%zu fresh %d/%zu children %zu nulls %zu\n", static_cast<int>(statement->nodeKind), g_verifyPass,
                             (bool)names, names ? names->size() : 0, (bool)fresh, fresh ? fresh->size() : 0, total, nulls);
                if (spelled && fresh) { for (const auto &n : *spelled) if (!fresh->contains(n)) std::fprintf(stderr, " -%s", n.c_str()); for (const auto &n : *fresh) if (!spelled->contains(n)) std::fprintf(stderr, " +%s", n.c_str()); std::fprintf(stderr, "\n"); }
                std::abort();
            }
#endif
            return names;
        }

        void Forget(const Statement *statement) { m_names.erase(statement); }
        void ForgetClosure(FunctionDeclarationNode *function) { m_closures.erase(std::shared_ptr<FunctionDeclarationNode>(std::shared_ptr<void>{}, function)); }

      private:
        const Names &Compose(const std::shared_ptr<Statement> &statement) {
            if (const auto cached = m_names.find(statement.get()); cached != m_names.end())
                return cached->second.second;
            Names names;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode || statement->nodeKind == ASTNodeKind::ClassDeclaration) {
                CachedMentionSet set{{}, false, &m_closures, &m_interner};
                CollectStatementMentions(statement, set);
                if (!set.everything)
                    names = std::move(set.names);
            } else {
                names.emplace();
                const auto merge = [&](const Names &from) {
                    if (!names)
                        return;
                    if (!from)
                        names.reset();
                    else
                        names->insert(from->begin(), from->end());
                };
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) {
                    CachedMentionSet set{{}, false, &m_closures, &m_interner};
                    CollectExprMentions(expression, set);
                    merge(set.everything ? Names{} : Names{std::move(set.names)});
                });
                if (const auto expression = AsExpression(statement)) {
                    CachedMentionSet set{{}, false, &m_closures, &m_interner};
                    CollectExprMentions(expression, set);
                    merge(set.everything ? Names{} : Names{std::move(set.names)});
                }
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                    for (const auto &child : body)
                        if (child)
                            merge(Compose(child));
                });
            }
            return m_names.insert_or_assign(statement.get(), std::pair{statement, std::move(names)}).first->second.second;
        }

        // pinned, so a freed node's address never answers for a new one
        boost::unordered_node_map<const Statement *, std::pair<std::shared_ptr<Statement>, Names>> m_names;
        ClosureCache m_closures;
        NameInterner m_interner;
    };

    // the names WritesName answers true for and those a closure captured by reference, per statement; Forget a statement before changing it
    class EffectCache {
      public:
        struct Effects {
            NameSet written, referenced;
        };

        const Effects &Of(const std::shared_ptr<Statement> &statement) {
            static const Effects none;
            if (!statement)
                return none;
            if (const auto cached = m_effects.find(statement.get()); cached != m_effects.end())
                return cached->second.second;
            Effects effects;
            const auto bare = [&](const std::shared_ptr<Expression> &expression) {
                if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier)
                    effects.written.insert(identifier->identifier->name);
            };
            const auto closure = [&](const FunctionDeclarationNode &function, const bool nested) {
                const auto refer = [&](const auto &names) {
                    for (const auto &name : names)
                        if (!function.valueCaptures.contains(name))
                            effects.referenced.insert(name);
                };
                refer(function.capturedNames);
                if (function.lpFunctionBody)
                    for (const auto &child : function.lpFunctionBody->body) {
                        const auto &inner = Of(child);
                        effects.written.insert(inner.written.begin(), inner.written.end());
                        if (nested)
                            refer(inner.referenced);
                    }
            };
            if (const auto assignment = NodeCast<AssignmentStatementNode>(statement))
                bare(assignment->left);
            if (statement->nodeKind == ASTNodeKind::CompoundAssignment)
                bare(std::static_pointer_cast<CompoundBinaryExpressionNode>(statement)->left);
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
                if (!function->bIsLocalDeclaration)
                    effects.written.insert(function->functionName);
                closure(*function, false);
            }
            if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
                if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && !call->bIsLocalDeclaration)
                    std::ranges::for_each(call->rets, bare);
                if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && !call->bIsLocalDeclaration)
                    std::ranges::for_each(call->rets, bare);
            }
            const std::function<void(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &expression) {
                if (const auto function = NodeCast<FunctionDeclarationNode>(expression))
                    closure(*function, true);
                else if (expression)
                    ForEachSubExpression(expression, visit);
            };
            ForEachStatementExpression(statement, visit);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) {
                for (const auto &child : body) {
                    const auto &inner = Of(child);
                    effects.written.insert(inner.written.begin(), inner.written.end());
                    effects.referenced.insert(inner.referenced.begin(), inner.referenced.end());
                }
            });
            return m_effects.insert_or_assign(statement.get(), std::pair{statement, std::move(effects)}).first->second.second;
        }

        void Forget(const Statement *statement) { m_effects.erase(statement); }

      private:
        boost::unordered_node_map<const Statement *, std::pair<std::shared_ptr<Statement>, Effects>> m_effects;
    };

    // `local x; x = rhs` with x captured by reference afterwards and never written again: as `local x = rhs` the capture would be
    // by value, so the split form is the source's. For one list queried at rising `from`, where only statements before `from` change
    // between queries.
    class ReferenceCaptureScan {
      public:
        ReferenceCaptureScan(const std::vector<std::shared_ptr<Statement>> &body, EffectCache &effects) {
            for (size_t i = 0; i < body.size(); ++i) {
                const auto &of = effects.Of(body[i]);
                for (const auto &name : of.written)
                    m_writes[name].push_back(i);
                for (const auto &name : of.referenced)
                    m_captures[name].push_back(i);
            }
        }

        // a statement before the next query's `from` left the list
        void Erased() { ++m_shift; }

        bool Keeps(size_t from, const std::string &name) const {
            from += m_shift;
            const auto captures = m_captures.find(name);
            if (captures == m_captures.end())
                return false;
            const auto capture = std::ranges::lower_bound(captures->second, from);
            if (capture == captures->second.end())
                return false;
            const auto writes = m_writes.find(name);
            if (writes == m_writes.end())
                return true;
            const auto write = std::ranges::lower_bound(writes->second, from);
            return write == writes->second.end() || *capture < *write;
        }

      private:
        boost::unordered_flat_map<std::string, std::vector<size_t>> m_writes, m_captures;
        size_t m_shift = 0;
    };

    // every name the expression mentions; nullopt when it may mention any name
    static std::optional<NameSet> ExpressionMentionedNames(const std::shared_ptr<Expression> &expression) {
        MentionSet set;
        CollectExprMentions(expression, set);
        if (set.everything)
            return std::nullopt;
        return std::move(set.names);
    }

    static bool ExpressionMentions(const std::shared_ptr<Expression> &expression, const std::string &name) {
        NameProbe probe{name};
        CollectExprMentions(expression, probe);
        return probe.Found();
    }

    static bool CapturesNameInClosure(const std::shared_ptr<Expression> &expr, const std::string &name) {
        if (!expr)
            return false;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(expr)) {
            if (fn->capturedNames.contains(name))
                return true;
            if (fn->lpFunctionBody)
                for (const auto &child : fn->lpFunctionBody->body)
                    if (StatementCapturesNameInClosure(child, name))
                        return true;
            return false;
        }
        bool found = false;
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { found |= CapturesNameInClosure(child, name); });
        return found;
    }

    static bool StatementCapturesNameInClosure(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (!stmt)
            return false;
        bool found = false;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { found |= CapturesNameInClosure(expr, name); });
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->capturedNames.contains(name))
            return true;
        ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found |= StatementCapturesNameInClosure(child, name);
        });
        return found;
    }

    // true when `statement` may assign `name`, closures included
    static bool WritesName(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (!stmt)
            return false;
        const auto isName = [&](const std::shared_ptr<Expression> &e) {
            const auto id = NodeCast<IdentifierExpressionNode>(e);
            return id && id->identifier && id->identifier->name == name;
        };
        if (const auto asn = NodeCast<AssignmentStatementNode>(stmt); asn && isName(asn->left))
            return true;
        if (stmt->nodeKind == ASTNodeKind::CompoundAssignment && isName(std::static_pointer_cast<CompoundBinaryExpressionNode>(stmt)->left))
            return true;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt)) {
            if (!fn->bIsLocalDeclaration && fn->functionName == name)
                return true;
            if (fn->lpFunctionBody)
                for (const auto &child : fn->lpFunctionBody->body)
                    if (WritesName(child, name))
                        return true;
        }
        if (const auto es = NodeCast<ExpressionStatementNode>(stmt)) {
            if (const auto call = NodeCast<CallExpressionNode>(es->expression); call && !call->bIsLocalDeclaration && std::ranges::any_of(call->rets, isName))
                return true;
            if (const auto call = NodeCast<NameCallExpressionNode>(es->expression); call && !call->bIsLocalDeclaration && std::ranges::any_of(call->rets, isName))
                return true;
        }
        bool found = false;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { found |= ExpressionWritesName(expr, name); });
        ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found |= WritesName(child, name);
        });
        return found;
    }

    static bool ExpressionWritesName(const std::shared_ptr<Expression> &expr, const std::string &name) {
        if (!expr)
            return false;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(expr)) {
            if (fn->lpFunctionBody)
                for (const auto &child : fn->lpFunctionBody->body)
                    if (WritesName(child, name))
                        return true;
            return false;
        }
        bool found = false;
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { found |= ExpressionWritesName(child, name); });
        return found;
    }

    // whether `name` may be declared at `index` of a repeat's body: no `continue` may jump over a local its `until` reads
    static bool CanDeclareAt(
        const std::vector<std::shared_ptr<Statement>> &body, size_t index, const std::string &name, const std::shared_ptr<Expression> &until
    ) {
        return !until || !ExpressionMentions(until, name) || std::none_of(body.begin(), body.begin() + static_cast<std::ptrdiff_t>(index), ContinuesLoop);
    }

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        std::vector<FunctionWork> functions{{&statements, {}}};
        for (size_t i = 0; i < functions.size(); ++i) {
            Fission::CheckDecompileDeadline();
            SplitRecursiveInitializers(*functions[i].body);
            m_excludedNames = functions[i].capturedNames;
            m_locallyCapturedNames.clear();
            const auto resetWalk = [&]() {
                m_scopes.clear();
                m_subtreeEnd.clear();
                m_mentions.clear();
                m_closures.clear();
                m_effects = {};
                m_access.clear();
                m_bareAssigned.clear();
                m_bareAssignmentScopes.clear();
                m_declCount.clear();
                m_declScope.clear();
                m_scopedBindings.clear();
                m_bindingSpans.clear();
                m_accessSites.clear();
                m_readSites.clear();
                m_writeSites.clear();
                m_sharedWrites.clear();
                m_declSites.clear();
                m_declaredBy.clear();
                m_splitNames.clear();
                m_nestedFunctions.clear();
                m_capturedNames.clear();
                m_walkOrder = 0;
                m_namedCaptureDiscovered = false;
            };

            // the walk's own bookkeeping depends on every named capture in the body, so a first walk only finds them
            resetWalk();
            m_discovering = true;
            WalkBlock(*functions[i].body, NewScope(/*parent*/ -1, /*isLoopBody*/ false, functions[i].body));
            m_discovering = false;
            resetWalk();
            const int root = NewScope(/*parent*/ -1, /*isLoopBody*/ false, functions[i].body);
            if (functions[i].implicitSelf)
                m_scopedBindings["self"].insert(root);
            WalkBlock(*functions[i].body, root);

            InsertMissingDeclarations();
            DemoteDeepDeclarations();
            InsertMultiDeclarationFallbacks();
            for (auto &scope : m_scopes)
                CoalesceAdjacentDeclarations(*scope.body);
            for (auto &scope : m_scopes)
                PredeclareRepeatConditionLocals(*scope.body);
            m_mentions.clear();
            m_closures.clear();
            m_effects = {};
            functions.insert(functions.end(), m_nestedFunctions.begin(), m_nestedFunctions.end());
        }
    }

  private:
    struct FunctionWork {
        std::vector<std::shared_ptr<Statement>> *body;
        std::unordered_set<std::string> capturedNames;
        // `function T:m()` binds `self` implicitly: a `self = ...` in the body assigns it, it never
        // opens a new local (a hoisted `local self` would shadow the receiver with nil).
        bool implicitSelf = false;
    };

    struct ScopeInfo {
        int parent;
        int depth;
        bool isLoopBody; // a while/repeat/for body: a decl here re-runs every iteration
        std::vector<std::shared_ptr<Statement>> *body;
        std::shared_ptr<Expression> until = nullptr;
        bool repeats = false; // the loop's own body, not a block within it
    };

    std::vector<ScopeInfo> m_scopes;
    // per scope, the id of its last descendant
    mutable std::vector<int> m_subtreeEnd;
    // per name, its binding scopes in id order and the furthest subtree end among each prefix of them
    struct BindingSpans {
        size_t bindings = 0, scopes = 0;
        std::vector<int> ids, reach;
    };
    mutable boost::unordered_flat_map<std::string, BindingSpans> m_bindingSpans;
    // what each queried statement mentions (StatementMentions); held by pointer so an entry never outlives its node
    struct MentionSet {
        NameSet names;
        bool everything = false;
        void Add(const std::string &name) { names.insert(name); }
    };
    // answers whether one name is among the mentions without collecting the set
    struct NameProbe {
        const std::string &name;
        bool everything = false;
        bool hit = false;
        void Add(const std::string &mentioned) { hit = hit || mentioned == name; }
        bool Found() const { return everything || hit; }
    };
    boost::unordered_node_map<std::shared_ptr<Statement>, MentionSet> m_mentions;
    ClosureCache m_closures;
    NameInterner m_interner;
    EffectCache m_effects;
    // name -> the set of scope ids in which it is read or written
    std::unordered_map<std::string, std::unordered_set<int>> m_access;
    // names that appear as the lhs of a bare `name = expr` assignment. Only these are safe to insert
    // an orphan `local name` for: their presence proves the lifter is naming the register `vN`
    // consistently (a debug-named local whose uses merely read as `vN` has no such bare assignment,
    // and inserting for it would spuriously double-declare).
    std::unordered_set<std::string> m_bareAssigned;
    std::unordered_map<std::string, std::unordered_set<int>> m_bareAssignmentScopes;
    // name -> number of `local name` declarations seen, and the scope id of the (single) one. M3
    // demotion only touches names with exactly one decl (multiple decls == deliberate shadowing).
    std::unordered_map<std::string, int> m_declCount;
    std::unordered_map<std::string, int> m_declScope;
    std::unordered_map<std::string, std::unordered_set<int>> m_scopedBindings;
    std::unordered_map<std::string, std::vector<std::pair<int, size_t>>> m_accessSites;
    std::unordered_map<std::string, std::vector<std::pair<int, size_t>>> m_readSites;
    std::unordered_map<std::string, std::vector<std::pair<int, size_t>>> m_writeSites;
    // the writes of variables closures share: the scope, and how many loops around it the variable outlives
    std::unordered_map<std::string, std::vector<std::pair<int, int>>> m_sharedWrites;
    std::unordered_map<std::string, std::vector<std::pair<int, size_t>>> m_declSites;
    // the last statement the walk saw declare each name
    std::unordered_map<std::string, std::shared_ptr<Statement>> m_declaredBy;
    // declarations `AssignResults` put in
    std::unordered_set<std::shared_ptr<Statement>> m_splitOff;
    bool m_recordingWrite{};
    std::vector<FunctionWork> m_nestedFunctions;
    std::unordered_set<std::string> m_excludedNames;
    // names InsertMissingDeclarations declared per independent arm; the walk's binding data predates those declarations
    std::unordered_set<std::string> m_splitNames;
    std::unordered_set<std::string> m_locallyCapturedNames;
    std::unordered_set<std::string> m_capturedNames;
    bool m_namedCaptureDiscovered{};
    // a walk that only collects the body's named captures; it still grows the iterated maps, whose bucket history orders them
    bool m_discovering{};
    size_t m_walkOrder{};
    size_t m_currentOrder{};

    static void SplitRecursiveInitializers(std::vector<std::shared_ptr<Statement>> &statements) {
        for (size_t i = 0; i < statements.size(); ++i) {
            const auto &statement = statements[i];
            if (statement && statement->nodeKind == ASTNodeKind::VariableDeclaration) {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
                const auto name = DeclName(declaration);
                const auto function = declaration->value && declaration->value->nodeKind == ASTNodeKind::FunctionDeclarationNode
                                          ? std::static_pointer_cast<FunctionDeclarationNode>(declaration->value)
                                          : nullptr;
                if (function && function->capturedNames.contains(name)) {
                    auto value = declaration->value;
                    declaration->value.reset();
                    statements.insert(
                        statements.begin() + static_cast<std::ptrdiff_t>(++i), Fission::MakeShared<AssignmentStatementNode>(declaration->identifier, value)
                    );
                }
                continue;
            }
            ForEachChildBlock(statement, SplitRecursiveInitializers);
        }
    }

    void RecordDecl(const std::shared_ptr<Statement> &statement, const std::string &name, int scopeId, bool nonGlobal = false) {
        if (IsTrackedBinding(name, nonGlobal)) {
            if (m_discovering) {
                m_declCount.try_emplace(name);
                return;
            }
            m_declCount[name]++;
            m_declScope[name] = scopeId;
            m_declSites[name].emplace_back(scopeId, m_currentOrder);
            m_declaredBy[name] = statement;
        }
    }

    void RecordScopedBinding(const std::string &name, int scopeId) {
        if (!m_discovering && IsTrackedBinding(name, true))
            m_scopedBindings[name].insert(scopeId);
    }

    int NewScope(int parent, bool isLoopBody, std::vector<std::shared_ptr<Statement>> *body) {
        const int depth = parent < 0 ? 0 : m_scopes[parent].depth + 1;
        m_scopes.push_back(ScopeInfo{parent, depth, isLoopBody, body});
        return static_cast<int>(m_scopes.size() - 1);
    }

    int NewLoopScope(int parent, std::vector<std::shared_ptr<Statement>> *body) {
        const int scope = NewScope(parent, /*isLoopBody*/ true, body);
        m_scopes[scope].repeats = true;
        return scope;
    }

    // A generated register local is `vN`, optionally with an upvalue-collision suffix (`vN_M`), a collision prefix (`_vN`),
    // or the reserved prefix of a debug name spelled like one.
    static bool IsRegisterName(std::string_view s) {
        if (s.starts_with(kReservedNamePrefix))
            s.remove_prefix(kReservedNamePrefix.size());
        while (!s.empty() && s[0] == '_')
            s.remove_prefix(1);
        if (s.size() < 2 || s[0] != 'v')
            return false;
        size_t i = 1;
        while (i < s.size() && s[i] >= '0' && s[i] <= '9')
            ++i;
        if (i == s.size())
            return true;
        if (s[i++] != '_' || i == s.size())
            return false;
        for (; i < s.size(); ++i)
            if (s[i] < '0' || s[i] > '9')
                return false;
        return true;
    }

    bool IsOwnedRegisterName(const std::string &name) const { return IsRegisterName(name) && !m_excludedNames.contains(name); }

    // Names the lifter/naming passes synthesize rather than take from source debug info.
    static bool IsSyntheticName(std::string_view s) {
        const auto digitsAfter = [&](std::string_view prefix) {
            return s.size() > prefix.size() && s.starts_with(prefix) && s[prefix.size()] >= '0' && s[prefix.size()] <= '9';
        };
        return IsRegisterName(s) || digitsAfter("captured") || digitsAfter("arg");
    }

    // A non-global identifier is a source binding even when its name is a real debug name rather than
    // a generated `vN`. Tracking it lets the missing-declaration pass recover `local name` for a write
    // whose declaration was inlined away. Genuine globals carry `bIsGlobal`, and synthetic names keep
    // their existing register handling; the closure a variable was named for may be gone.
    bool IsTrackedBinding(const std::string &name, bool nonGlobal = false) const {
        return !m_excludedNames.contains(name) &&
               ((nonGlobal && (!IsSyntheticName(name) || name.starts_with("captured"))) || IsRegisterName(name) || m_locallyCapturedNames.contains(name));
    }

    void RecordAccess(const std::string &name, int scopeId) {
        if (IsOwnedRegisterName(name)) {
            if (m_discovering) {
                m_access.try_emplace(name);
                return;
            }
            m_access[name].insert(scopeId);
            m_accessSites[name].emplace_back(scopeId, m_currentOrder);
            (m_recordingWrite ? m_writeSites : m_readSites)[name].emplace_back(scopeId, m_currentOrder);
        }
    }

    void RecordTrackedAccess(const std::string &name, int scopeId, bool nonGlobal = false) {
        if (IsTrackedBinding(name, nonGlobal)) {
            if (m_discovering) {
                m_access.try_emplace(name);
                return;
            }
            m_access[name].insert(scopeId);
            m_accessSites[name].emplace_back(scopeId, m_currentOrder);
            (m_recordingWrite ? m_writeSites : m_readSites)[name].emplace_back(scopeId, m_currentOrder);
        }
    }

    void CollectWriteTarget(const std::shared_ptr<Expression> &e, int scopeId) {
        m_recordingWrite = e && e->nodeKind == ASTNodeKind::IdentifierExpression;
        CollectExpr(e, scopeId);
        m_recordingWrite = false;
        if (const auto *id = NodeAs<IdentifierExpressionNode>(e); id && id->identifier && id->identifier->outlivedLoops >= 0 && !m_discovering)
            m_sharedWrites[id->identifier->name].emplace_back(scopeId, id->identifier->outlivedLoops);
    }

    static std::shared_ptr<Expression> LocalDeclCall(const std::shared_ptr<Statement> &stmt) {
        auto expression = NodeCast<ExpressionStatementNode>(stmt);
        if (!expression)
            return nullptr;
        if (auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration && !call->rets.empty())
            return call;
        if (auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration && !call->rets.empty())
            return call;
        return nullptr;
    }

    static std::string SingleRetName(const std::vector<std::shared_ptr<Expression>> &rets, bool &multi) {
        multi = rets.size() != 1;
        if (multi)
            return {};
        auto id = NodeCast<IdentifierExpressionNode>(rets.front());
        if (!id || !id->identifier) {
            multi = true;
            return {};
        }
        return id->identifier->name;
    }

    static void DemoteLocal(std::shared_ptr<Statement> &stmt) {
        if (auto expression = NodeCast<ExpressionStatementNode>(stmt)) {
            if (auto call = NodeCast<CallExpressionNode>(expression->expression))
                call->bIsLocalDeclaration = false;
            else if (auto call = NodeCast<NameCallExpressionNode>(expression->expression))
                call->bIsLocalDeclaration = false;
        }
    }

    static std::string NameOf(const std::shared_ptr<Expression> &result) {
        const auto *id = NodeAs<IdentifierExpressionNode>(result);
        return id && id->identifier ? id->identifier->name : std::string{};
    }

    // the results a call statement declares
    static const std::vector<std::shared_ptr<Expression>> *DeclaredResults(const std::shared_ptr<Statement> &stmt) {
        const auto call = LocalDeclCall(stmt);
        if (!call)
            return nullptr;
        return call->nodeKind == ASTNodeKind::CallExpression ? &static_cast<const CallExpressionNode *>(call.get())->rets
                                                             : &static_cast<const NameCallExpressionNode *>(call.get())->rets;
    }

    static bool DeclaresResult(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        const auto *results = DeclaredResults(stmt);
        return results && std::ranges::any_of(*results, [&](const auto &result) { return NameOf(result) == name; });
    }

    // `local name, other = f()` becomes `local other` and `name, other = f()`; how many statements went in ahead of the last one.
    // A call that reads the `other` before this one keeps its declaration: `local taken, other = f(other)` and `name = taken`
    size_t AssignResults(std::vector<std::shared_ptr<Statement>> &stmts, size_t at, const std::vector<std::string> &assigned) {
        auto &results = const_cast<std::vector<std::shared_ptr<Expression>> &>(*DeclaredResults(stmts[at]));
        std::vector<std::shared_ptr<Statement>> others;
        auto kept = std::exchange(results, {});
        bool shadows = false;
        for (const auto &result : kept)
            if (const auto other = NameOf(result); !other.empty() && std::ranges::find(assigned, other) == assigned.end()) {
                others.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(other)));
                shadows = shadows || Mentions(stmts[at], other);
            }
        results = std::move(kept);
        if (shadows) {
            std::vector<std::shared_ptr<Statement>> stores;
            int number = 0;
            for (auto &result : results) {
                if (std::ranges::find(assigned, NameOf(result)) == assigned.end())
                    continue;
                std::string taken;
                do
                    taken = std::format("v0_{}", ++number);
                while (std::ranges::any_of(stmts | std::views::drop(at), [&](const auto &stmt) { return Mentions(stmt, taken); }));
                stores.push_back(
                    Fission::MakeShared<AssignmentStatementNode>(
                        std::exchange(result, Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(taken))),
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(taken))
                    )
                );
            }
            stmts.insert(stmts.begin() + static_cast<ptrdiff_t>(at) + 1, stores.begin(), stores.end());
            return stores.size();
        }
        DemoteLocal(stmts[at]);
        m_splitOff.insert(others.begin(), others.end());
        stmts.insert(stmts.begin() + static_cast<ptrdiff_t>(at), others.begin(), others.end());
        return others.size();
    }

    // collect every identifier read inside an expression as an access in `scopeId`.
    void CollectExpr(const std::shared_ptr<Expression> &e, int scopeId) {
        if (!e)
            return;
        switch (e->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            if (auto *id = static_cast<IdentifierExpressionNode *>(e.get()); id->identifier && !id->identifier->bIsGlobal)
                RecordTrackedAccess(id->identifier->name, scopeId, true);
            break;
        case ASTNodeKind::Identifier:
            if (auto id = NodeAs<Identifier>(e))
                RecordAccess(id->name, scopeId);
            break;
        case ASTNodeKind::BinaryExpression:
        case ASTNodeKind::TableBinaryExpression: {
            auto *b = static_cast<BinaryExpressionNode *>(e.get());
            // `{key = v}`: the key names a field, not a binding
            if (e->nodeKind == ASTNodeKind::BinaryExpression && b->op == "=") {
                CollectExpr(b->right, scopeId);
                break;
            }
            CollectExpr(b->left, scopeId);
            CollectExpr(b->right, scopeId);
            break;
        }
        case ASTNodeKind::CompoundAssignment: {
            auto *b = static_cast<CompoundBinaryExpressionNode *>(e.get());
            CollectExpr(b->left, scopeId);
            CollectExpr(b->right, scopeId);
            break;
        }
        case ASTNodeKind::UnaryExpression:
            CollectExpr(std::static_pointer_cast<UnaryExpressionNode>(e)->operand, scopeId);
            break;
        case ASTNodeKind::IfExpression: {
            auto *conditional = static_cast<IfExpressionNode *>(e.get());
            CollectExpr(conditional->condition, scopeId);
            CollectExpr(conditional->thenExpr, scopeId);
            CollectExpr(conditional->elseExpr, scopeId);
            break;
        }
        case ASTNodeKind::IndexExpression: {
            auto *ix = static_cast<IndexExpressionNode *>(e.get());
            CollectExpr(ix->left, scopeId);
            CollectExpr(ix->right, scopeId);
            break;
        }
        case ASTNodeKind::MemberExpression: {
            auto *m = static_cast<MemberExpressionNode *>(e.get());
            CollectExpr(m->table, scopeId);
            CollectExpr(m->key, scopeId);
            break;
        }
        case ASTNodeKind::CallExpression: {
            auto *c = static_cast<CallExpressionNode *>(e.get());
            CollectExpr(c->callee, scopeId);
            for (const auto &a : c->arguments)
                CollectExpr(a, scopeId);
            for (const auto &r : c->rets)
                CollectWriteTarget(r, scopeId);
            break;
        }
        case ASTNodeKind::MethodCallExpression: {
            auto *c = static_cast<NameCallExpressionNode *>(e.get());
            CollectExpr(c->calledOn, scopeId);
            // callWhat is the method name, not a variable reference.
            for (const auto &a : c->arguments)
                CollectExpr(a, scopeId);
            for (const auto &r : c->rets)
                CollectWriteTarget(r, scopeId);
            break;
        }
        case ASTNodeKind::LiteralValue:
            // only table literals carry sub-expressions
            if (auto t = AsLiteral<TableLiteralNode>(e))
                for (const auto &el : t->expressions)
                    CollectExpr(el, scopeId);
            break;
        case ASTNodeKind::FunctionDeclarationNode: {
            auto *fn = static_cast<FunctionDeclarationNode *>(e.get());
            if (fn->lpFunctionBody) {
                for (const auto &name : fn->capturedNames) {
                    if (!IsRegisterName(name) && !m_excludedNames.contains(name)) {
                        m_locallyCapturedNames.insert(name);
                        m_namedCaptureDiscovered = true;
                    }
                    RecordTrackedAccess(name, scopeId);
                    m_capturedNames.insert(name);
                }
                if (!m_discovering)
                    m_nestedFunctions.push_back({&fn->lpFunctionBody->body, BoundOutsideBody(*fn), fn->functionName.find(':') != std::string::npos});
            }
            break;
        }
        default:
            break;
        }
    }

    // walk a real scope: record decls + accesses at scopeId, descend into child scopes.
    void WalkBlock(std::vector<std::shared_ptr<Statement>> &stmts, int scopeId) {
        for (auto &s : stmts) {
            Fission::CheckDecompileDeadline();
            WalkStmt(s, scopeId);
        }
    }

    void WalkStmt(const std::shared_ptr<Statement> &s, int scopeId) {
        if (!s)
            return;
        m_currentOrder = m_walkOrder++;

        switch (s->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto decl = std::static_pointer_cast<VariableDeclarationNode>(s);
            // the initializer is read ahead of the declaration: there the name is still an older variable's
            CollectExpr(decl->value, scopeId);
            m_currentOrder = m_walkOrder++;
            if (auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier) {
                RecordDecl(s, id->identifier->name, scopeId, true);
                m_recordingWrite = true;
                RecordTrackedAccess(id->identifier->name, scopeId, true);
                m_recordingWrite = false;
            }
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto asn = std::static_pointer_cast<AssignmentStatementNode>(s);
            if (auto id = NodeCast<IdentifierExpressionNode>(asn->left);
                id && id->identifier && !id->identifier->bIsGlobal && IsTrackedBinding(id->identifier->name, true)) {
                m_bareAssigned.insert(id->identifier->name);
                m_bareAssignmentScopes[id->identifier->name].insert(scopeId);
            }
            CollectWriteTarget(asn->left, scopeId);
            CollectExpr(asn->right, scopeId);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto compound = std::static_pointer_cast<CompoundBinaryExpressionNode>(s);
            if (auto id = NodeCast<IdentifierExpressionNode>(compound->left);
                id && id->identifier && !id->identifier->bIsGlobal && IsTrackedBinding(id->identifier->name, true)) {
                m_bareAssigned.insert(id->identifier->name);
                m_bareAssignmentScopes[id->identifier->name].insert(scopeId);
            }
            CollectExpr(compound, scopeId);
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto es = std::static_pointer_cast<ExpressionStatementNode>(s);
            const auto recordReturns = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool local) {
                for (const auto &ret : rets) {
                    const auto id = NodeCast<IdentifierExpressionNode>(ret);
                    if (!id || !id->identifier)
                        continue;
                    const auto &name = id->identifier->name;
                    if (local) {
                        RecordDecl(s, name, scopeId, /*nonGlobal*/ true);
                        RecordTrackedAccess(name, scopeId);
                    } else if (IsTrackedBinding(name)) {
                        m_bareAssigned.insert(name);
                        m_bareAssignmentScopes[name].insert(scopeId);
                    }
                }
            };
            const auto collect = [&](const auto &call, const std::shared_ptr<Expression> &receiver) {
                CollectExpr(receiver, scopeId);
                for (const auto &argument : call->arguments)
                    CollectExpr(argument, scopeId);
                m_currentOrder = m_walkOrder++;
                recordReturns(call->rets, call->bIsLocalDeclaration);
                for (const auto &ret : call->rets)
                    CollectWriteTarget(ret, scopeId);
            };
            if (auto call = NodeCast<CallExpressionNode>(es->expression))
                collect(call, call->callee);
            else if (auto call = NodeCast<NameCallExpressionNode>(es->expression))
                collect(call, call->calledOn);
            else
                CollectExpr(es->expression, scopeId);
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(s);
            for (const auto &v : ret->returnValues)
                CollectExpr(v, scopeId);
            return;
        }
        case ASTNodeKind::IfStatement: {
            const auto iff = std::static_pointer_cast<IfStatementNode>(s);
            CollectExpr(iff->condition, scopeId);
            if (iff->thenBranch) {
                const int c = NewScope(scopeId, m_scopes[scopeId].isLoopBody, &iff->thenBranch->body);
                WalkBlock(iff->thenBranch->body, c);
            }
            if (iff->elseBranch) {
                const int c = NewScope(scopeId, m_scopes[scopeId].isLoopBody, &iff->elseBranch->body);
                WalkBlock(iff->elseBranch->body, c);
            }
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto w = std::static_pointer_cast<WhileStatementNode>(s);
            CollectExpr(w->condition, scopeId);
            if (w->body) {
                const int c = NewLoopScope(scopeId, &w->body->body);
                WalkBlock(w->body->body, c);
            }
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto r = std::static_pointer_cast<RepeatStatementNode>(s);
            if (r->body) {
                const int c = NewLoopScope(scopeId, &r->body->body);
                m_scopes[c].until = r->condition;
                WalkBlock(r->body->body, c);
                CollectExpr(r->condition, c); // until-cond is inside the body scope (Luau)
            } else {
                CollectExpr(r->condition, scopeId);
            }
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto fn = std::static_pointer_cast<ForNumericNode>(s);
            CollectExpr(fn->startVariable, scopeId);
            CollectExpr(fn->increaseBy, scopeId);
            CollectExpr(fn->maxIncreased, scopeId);
            if (fn->lpLoopBody) {
                const int c = NewLoopScope(scopeId, &fn->lpLoopBody->body);
                if (auto lv = NodeCast<IdentifierExpressionNode>(fn->loopVariable); lv && lv->identifier)
                    RecordScopedBinding(lv->identifier->name, c);
                WalkBlock(fn->lpLoopBody->body, c);
            }
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto fg = std::static_pointer_cast<ForGeneralNode>(s);
            CollectExpr(fg->generator, scopeId);
            CollectExpr(fg->state, scopeId);
            CollectExpr(fg->index, scopeId);
            if (fg->body) {
                const int c = NewLoopScope(scopeId, &fg->body->body);
                for (const auto &lv : fg->loopVariables)
                    if (auto id = NodeCast<IdentifierExpressionNode>(lv); id && id->identifier)
                        RecordScopedBinding(id->identifier->name, c);
                WalkBlock(fg->body->body, c);
            }
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto fdn = std::static_pointer_cast<FunctionDeclarationNode>(s);
            // `local function vN()` declares vN in this scope (it is a FunctionDeclarationNode, not a
            // VariableDeclarationNode); record it so we never insert a duplicate decl for it.
            if (fdn->bIsLocalDeclaration && IsTrackedBinding(fdn->functionName, true)) {
                RecordDecl(s, fdn->functionName, scopeId, true);
                RecordTrackedAccess(fdn->functionName, scopeId);
            }
            if (fdn->lpFunctionBody) {
                for (const auto &name : fdn->capturedNames) {
                    if (!IsRegisterName(name) && !m_excludedNames.contains(name)) {
                        m_locallyCapturedNames.insert(name);
                        m_namedCaptureDiscovered = true;
                    }
                    RecordTrackedAccess(name, scopeId);
                    m_capturedNames.insert(name);
                }
                if (!m_discovering)
                    m_nestedFunctions.push_back({&fdn->lpFunctionBody->body, BoundOutsideBody(*fdn), fdn->functionName.find(':') != std::string::npos});
            }
            return;
        }
        case ASTNodeKind::ClassDeclaration: {
            const auto cls = std::static_pointer_cast<ClassDeclarationNode>(s);
            CollectExpr(cls->superclass, scopeId);
            for (const auto &method : cls->methods)
                if (method)
                    CollectExpr(method, scopeId);
            return;
        }
        case ASTNodeKind::BlockStatement: {
            const auto blk = std::static_pointer_cast<BlockStatementNode>(s);
            WalkBlock(blk->body, scopeId);
            return;
        }
        default:
            break;
        }
    }

    int LCA(int a, int b) const {
        while (a != b) {
            if (a < 0 || b < 0)
                return -1;
            if (m_scopes[a].depth > m_scopes[b].depth)
                a = m_scopes[a].parent;
            else if (m_scopes[b].depth > m_scopes[a].depth)
                b = m_scopes[b].parent;
            else {
                a = m_scopes[a].parent;
                b = m_scopes[b].parent;
            }
        }
        return a;
    }

    bool IsWithinScopedBinding(const std::string &name, int scopeId) const {
        const auto bindings = m_scopedBindings.find(name);
        if (bindings == m_scopedBindings.end())
            return false;
        // subtrees nest or stay apart, so one encloses `scopeId` exactly when some binding at or before it reaches it
        if (m_scopes.empty())
            return false;
        IsAncestorOrSelf(0, 0);
        auto &spans = m_bindingSpans[name];
        if (spans.bindings != bindings->second.size() || spans.scopes != m_scopes.size()) {
            spans.bindings = bindings->second.size();
            spans.scopes = m_scopes.size();
            spans.ids.clear();
            for (const int id : bindings->second)
                if (id >= 0 && static_cast<size_t>(id) < m_subtreeEnd.size())
                    spans.ids.push_back(id);
            std::ranges::sort(spans.ids);
            spans.reach.resize(spans.ids.size());
            int reach = -1;
            for (size_t at = 0; at < spans.ids.size(); ++at)
                spans.reach[at] = reach = (std::max)(reach, m_subtreeEnd[spans.ids[at]]);
        }
        const auto after = std::ranges::upper_bound(spans.ids, scopeId);
        return after != spans.ids.begin() && spans.reach[static_cast<size_t>(after - spans.ids.begin()) - 1] >= scopeId;
    }

    bool HasUnboundBareAssignment(const std::string &name) const {
        const auto assignments = m_bareAssignmentScopes.find(name);
        if (assignments == m_bareAssignmentScopes.end())
            return false;
        return std::any_of(assignments->second.begin(), assignments->second.end(), [&](int scopeId) { return !IsWithinScopedBinding(name, scopeId); });
    }

    // A nested `local function name` can be the lifter's rendering of `name = function ...` for an
    // assignment whose declaration was hoisted above it. Once the outer declaration exists, that nested
    // form would shadow the binding; rewrite it to an assignment.
    static void DemoteNestedLocalFunctions(std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
        for (auto &stmt : body) {
            if (!stmt)
                continue;
            if (auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && fn->functionName == name) {
                fn->bIsLocalDeclaration = false;
                fn->bAnonymousInline = true;
                fn->functionName.clear();
                stmt = Fission::MakeShared<AssignmentStatementNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)), fn);
                continue;
            }
            if (auto es = NodeCast<ExpressionStatementNode>(stmt)) {
                if (auto fn = NodeCast<FunctionDeclarationNode>(es->expression); fn && fn->bIsLocalDeclaration && fn->functionName == name) {
                    fn->bIsLocalDeclaration = false;
                    fn->bAnonymousInline = true;
                    fn->functionName.clear();
                    stmt =
                        Fission::MakeShared<AssignmentStatementNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)), fn);
                    continue;
                }
            }
            if (auto ifS = NodeCast<IfStatementNode>(stmt)) {
                if (ifS->thenBranch)
                    DemoteNestedLocalFunctions(ifS->thenBranch->body, name);
                if (ifS->elseBranch)
                    DemoteNestedLocalFunctions(ifS->elseBranch->body, name);
            } else if (auto w = NodeCast<WhileStatementNode>(stmt)) {
                if (w->body)
                    DemoteNestedLocalFunctions(w->body->body, name);
            } else if (auto r = NodeCast<RepeatStatementNode>(stmt)) {
                if (r->body)
                    DemoteNestedLocalFunctions(r->body->body, name);
            } else if (auto f = NodeCast<ForNumericNode>(stmt)) {
                if (f->lpLoopBody)
                    DemoteNestedLocalFunctions(f->lpLoopBody->body, name);
            } else if (auto g = NodeCast<ForGeneralNode>(stmt)) {
                if (g->body)
                    DemoteNestedLocalFunctions(g->body->body, name);
            } else if (auto b = NodeCast<BlockStatementNode>(stmt)) {
                DemoteNestedLocalFunctions(b->body, name);
            }
        }
    }

    static void InsertLeadingDeclaration(std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
        const auto position =
            std::find_if(body.begin(), body.end(), [](const auto &statement) { return !statement || statement->nodeKind != ASTNodeKind::Comment; });
        body.insert(position, Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(name)));
    }

    // the earliest order each scope declares a name at
    static boost::unordered_flat_map<int, size_t> EarliestDeclarations(const std::vector<std::pair<int, size_t>> &declarations) {
        boost::unordered_flat_map<int, size_t> earliest;
        for (const auto &[scope, order] : declarations)
            if (const auto [it, fresh] = earliest.try_emplace(scope, order); !fresh)
                it->second = (std::min)(it->second, order);
        return earliest;
    }

    // a declaration in `scope` or a scope around it comes no later than `order`
    bool DeclaredBy(const boost::unordered_flat_map<int, size_t> &earliest, int scope, size_t order) const {
        for (int at = scope; at >= 0 && at < static_cast<int>(m_scopes.size()); at = m_scopes[at].parent)
            if (const auto it = earliest.find(at); it != earliest.end() && it->second <= order)
                return true;
        return false;
    }

    bool AllAccessesCovered(const std::string &name) {
        const auto declarations = m_declSites.find(name);
        if (declarations == m_declSites.end())
            return false;
        const auto earliest = EarliestDeclarations(declarations->second);
        return std::all_of(m_accessSites[name].begin(), m_accessSites[name].end(), [&](const auto &access) {
            return IsWithinScopedBinding(name, access.first) || DeclaredBy(earliest, access.first, access.second);
        });
    }

    // Of the scopes that name `name`, leaves those no declaration covers where they set it before they read it: what a declaration
    // elsewhere covers is then another variable of the name.
    void LeaveOtherVariables(const std::string &name, std::unordered_set<int> &scopes) {
        const auto declarations = m_declSites.find(name);
        if (declarations == m_declSites.end())
            return;
        const auto earliest = EarliestDeclarations(declarations->second);
        std::unordered_set<int> uncovered;
        for (const auto &[scope, order] : m_accessSites[name])
            if (!IsWithinScopedBinding(name, scope) && !DeclaredBy(earliest, scope, order))
                uncovered.insert(scope);
        if (uncovered.empty() || uncovered.size() >= scopes.size())
            return;
        int around = *uncovered.begin();
        for (const int scope : uncovered)
            around = LCA(around, scope);
        bool assigned = false;
        if (around >= 0 && AssignedBeforeReadIn(m_scopes[around], name, assigned) && assigned)
            scopes = std::move(uncovered);
    }

    // a declaration below the hoisted one would shadow it from the uncovered access; nested shadows keep their own binding
    bool DemoteOutermostDeclarations(int target, const std::string &name) {
        if (m_capturedNames.contains(name))
            return false;
        const auto declarations = m_declSites.find(name);
        if (declarations == m_declSites.end())
            return false;
        const auto earliest = EarliestDeclarations(declarations->second);
        const auto covered = [&](const std::pair<int, size_t> &read) {
            return IsWithinScopedBinding(name, read.first) || DeclaredBy(earliest, read.first, read.second);
        };
        const auto &reads = m_readSites[name];
        const auto &writes = m_writeSites[name];
        // a write between them in an arm of its own leaves what the read sees on the other ways
        const auto killed = [&](int declared, size_t from, const std::pair<int, size_t> &read) {
            return std::any_of(writes.begin(), writes.end(), [&](const auto &write) {
                return write.second > from && write.second < read.second && write.first != declared && IsAncestorOrSelf(write.first, declared);
            });
        };
        const auto inLoopBelowTarget = [&](int scopeId) {
            for (int cursor = scopeId; cursor >= 0 && cursor != target; cursor = m_scopes[cursor].parent)
                if (m_scopes[cursor].isLoopBody)
                    return true;
            return false;
        };
        std::unordered_set<int> scopes;
        for (const auto &[scopeId, order] : declarations->second)
            if (IsAncestorOrSelf(target, scopeId) && inLoopBelowTarget(scopeId) &&
                std::none_of(
                    declarations->second.begin(), declarations->second.end(),
                    [&](const auto &other) { return other.first != scopeId && IsAncestorOrSelf(target, other.first) && IsAncestorOrSelf(other.first, scopeId); }
                ) &&
                std::any_of(reads.begin(), reads.end(), [&](const auto &read) {
                    return read.second > order && read.first != scopeId && IsAncestorOrSelf(read.first, scopeId) && !covered(read) &&
                           !killed(scopeId, order, read);
                }))
                scopes.insert(scopeId);
        for (const int scopeId : scopes)
            for (size_t at = 0; at < m_scopes[scopeId].body->size(); ++at) {
                auto &stmt = (*m_scopes[scopeId].body)[at];
                if (auto vd = NodeCast<VariableDeclarationNode>(stmt); vd && vd->value && DeclName(vd) == name) {
                    stmt = Fission::MakeShared<AssignmentStatementNode>(vd->identifier, vd->value);
                } else if (auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && fn->functionName == name) {
                    // `local function name` in a nested scope becomes an assignment to the declaration
                    // hoisted above it; a bare `function name` would bind a global instead.
                    fn->bIsLocalDeclaration = false;
                    fn->bAnonymousInline = true;
                    fn->functionName.clear();
                    stmt =
                        Fission::MakeShared<AssignmentStatementNode>(Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)), fn);
                } else if (DeclaresResult(stmt, name)) {
                    at += AssignResults(*m_scopes[scopeId].body, at, {name});
                }
            }
        return !scopes.empty();
    }

    // Walks `body` in order; false when `name` may be read before this walk assigned it. `assigned` is the state after the body;
    // a declaration of `name` shadows the rest of its block, and loops leave the state as they found it.
    // `leftUnassigned` collects whether a `break` or `continue` of the enclosing loop leaves before the assignment
    using Matters = std::function<bool(const std::shared_ptr<Statement> &)>;
    // `matters`, when given, names the statements that can change the walk; the rest are passed over
    static bool AssignedBeforeRead(const std::vector<std::shared_ptr<Statement>> &body, const std::string &name, bool &assigned, bool *leftUnassigned = nullptr,
                                   const Matters *matters = nullptr) {
        const auto reads = [&](const std::shared_ptr<Expression> &expression) { return !assigned && expression && ExpressionMentions(expression, name); };
        const auto loop = [&](const std::vector<std::shared_ptr<Statement>> &inner) {
            bool state = assigned;
            return AssignedBeforeRead(inner, name, state, nullptr, matters);
        };
        for (const auto &statement : body) {
            if (!statement || (matters && !(*matters)(statement)))
                continue;
            switch (statement->nodeKind) {
            case ASTNodeKind::Comment:
                break;
            case ASTNodeKind::VariableDeclaration: {
                const auto declaration = std::static_pointer_cast<VariableDeclarationNode>(statement);
                if (reads(declaration->value))
                    return false;
                if (DeclName(declaration) == name)
                    return true;
                break;
            }
            case ASTNodeKind::AssignmentStatement: {
                const auto assignment = std::static_pointer_cast<AssignmentStatementNode>(statement);
                if (reads(assignment->right))
                    return false;
                if (IsBareIdentifier(assignment->left, name))
                    assigned = true;
                else if (reads(assignment->left))
                    return false;
                break;
            }
            case ASTNodeKind::ExpressionStatement: {
                const auto expression = std::static_pointer_cast<ExpressionStatementNode>(statement)->expression;
                const auto call = [&](const auto &node, const std::shared_ptr<Expression> &receiver) {
                    if (reads(receiver) || std::ranges::any_of(node->arguments, reads))
                        return false;
                    for (const auto &ret : node->rets)
                        if (IsBareIdentifier(ret, name))
                            assigned = true;
                        else if (reads(ret))
                            return false;
                    return true;
                };
                if (auto plain = NodeCast<CallExpressionNode>(expression)) {
                    if (plain->bIsLocalDeclaration && std::ranges::any_of(plain->rets, [&](const auto &ret) { return IsBareIdentifier(ret, name); }))
                        return !reads(plain->callee) && std::ranges::none_of(plain->arguments, reads);
                    if (!call(plain, plain->callee))
                        return false;
                } else if (auto method = NodeCast<NameCallExpressionNode>(expression)) {
                    if (method->bIsLocalDeclaration && std::ranges::any_of(method->rets, [&](const auto &ret) { return IsBareIdentifier(ret, name); }))
                        return !reads(method->calledOn) && std::ranges::none_of(method->arguments, reads);
                    if (!call(method, method->calledOn))
                        return false;
                } else if (reads(expression)) {
                    return false;
                }
                break;
            }
            case ASTNodeKind::ReturnExpression:
                if (std::ranges::any_of(std::static_pointer_cast<ReturnStatementNode>(statement)->returnValues, reads))
                    return false;
                assigned = true;
                break;
            case ASTNodeKind::BreakStatement:
            case ASTNodeKind::ContinueStatement:
                if (leftUnassigned && !assigned)
                    *leftUnassigned = true;
                assigned = true;
                break;
            case ASTNodeKind::IfStatement: {
                const auto branch = std::static_pointer_cast<IfStatementNode>(statement);
                if (reads(branch->condition))
                    return false;
                bool thenAssigned = assigned, elseAssigned = assigned;
                if (branch->thenBranch && !AssignedBeforeRead(branch->thenBranch->body, name, thenAssigned, leftUnassigned, matters))
                    return false;
                if (branch->elseBranch && !AssignedBeforeRead(branch->elseBranch->body, name, elseAssigned, leftUnassigned, matters))
                    return false;
                assigned = thenAssigned && elseAssigned;
                break;
            }
            case ASTNodeKind::WhileStatement: {
                const auto whileLoop = std::static_pointer_cast<WhileStatementNode>(statement);
                if (reads(whileLoop->condition) || (whileLoop->body && !loop(whileLoop->body->body)))
                    return false;
                break;
            }
            case ASTNodeKind::RepeatStatement: {
                const auto repeatLoop = std::static_pointer_cast<RepeatStatementNode>(statement);
                bool state = assigned, left = false;
                if (repeatLoop->body && !AssignedBeforeRead(repeatLoop->body->body, name, state, &left, matters))
                    return false;
                if (!state && repeatLoop->condition && ExpressionMentions(repeatLoop->condition, name))
                    return false;
                // the body runs at least once
                if (repeatLoop->body && !left)
                    assigned = assigned || state;
                break;
            }
            case ASTNodeKind::ForNumeric: {
                const auto numeric = std::static_pointer_cast<ForNumericNode>(statement);
                if (reads(numeric->startVariable) || reads(numeric->maxIncreased) || reads(numeric->increaseBy))
                    return false;
                if (numeric->lpLoopBody && !IsBareIdentifier(numeric->loopVariable, name) && !loop(numeric->lpLoopBody->body))
                    return false;
                break;
            }
            case ASTNodeKind::ForGeneral: {
                const auto general = std::static_pointer_cast<ForGeneralNode>(statement);
                if (reads(general->generator) || reads(general->state) || reads(general->index))
                    return false;
                if (general->body && std::ranges::none_of(general->loopVariables, [&](const auto &variable) { return IsBareIdentifier(variable, name); }) &&
                    !loop(general->body->body))
                    return false;
                break;
            }
            case ASTNodeKind::BlockStatement: {
                bool state = assigned;
                if (!AssignedBeforeRead(std::static_pointer_cast<BlockStatementNode>(statement)->body, name, state, leftUnassigned, matters))
                    return false;
                assigned = state;
                break;
            }
            default:
                if (!assigned && Mentions(statement, name))
                    return false;
                break;
            }
        }
        return true;
    }

    // AssignedBeforeRead over a scope, the test that ends it included. Only the statements that can matter are walked: one
    // that neither mentions `name` nor holds an exit leaves the walk as it was
    bool AssignedBeforeReadIn(const ScopeInfo &scope, const std::string &name, bool &assigned) {
        const Matters matters = [&](const std::shared_ptr<Statement> &statement) { return HoldsExit(statement) || StatementMentions(statement, name); };
        bool left = false;
        return AssignedBeforeRead(*scope.body, name, assigned, &left, &matters) &&
               ((assigned && !left) || !scope.until || !ExpressionMentions(scope.until, name));
    }

    boost::unordered_flat_map<std::shared_ptr<Statement>, bool> m_holdsExit;
    bool HoldsExit(const std::shared_ptr<Statement> &statement) {
        if (const auto known = m_holdsExit.find(statement); known != m_holdsExit.end())
            return known->second;
        bool exits = statement->nodeKind == ASTNodeKind::ReturnExpression || statement->nodeKind == ASTNodeKind::BreakStatement ||
                     statement->nodeKind == ASTNodeKind::ContinueStatement;
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &inner) {
            for (const auto &child : inner)
                exits = exits || (child && HoldsExit(child));
        });
        return m_holdsExit.emplace(statement, exits).first->second;
    }

    // Accesses of a register name split across sibling scopes, each assigning before it reads, are separate locals that
    // happened to share a register: declare each group in its own scope instead of one local above all of them.
    bool DeclareIndependentArms(const std::string &name, const std::unordered_set<int> &unboundScopes, int target) {
        if (!IsOwnedRegisterName(name) || m_capturedNames.contains(name) || !SplitArms(name, {unboundScopes.begin(), unboundScopes.end()}, target))
            return false;
        m_splitNames.insert(name);
        return true;
    }

    // declares `name` once per independent child scope of `target`, recursing into each; false (nothing changed) when the accesses do not split
    bool SplitArms(const std::string &name, const std::vector<int> &scopes, int target) {
        std::unordered_map<int, std::vector<int>> groups;
        for (const int scopeId : scopes) {
            int child = scopeId;
            while (child >= 0 && m_scopes[child].parent != target)
                child = m_scopes[child].parent;
            if (child < 0)
                return false;
            groups[child].push_back(scopeId);
        }
        if (groups.size() < 2)
            return false;
        for (const auto &[child, members] : groups) {
            bool assigned = false;
            if (!AssignedBeforeReadIn(m_scopes[child], name, assigned))
                return false;
        }
        for (const auto &[child, members] : groups) {
            int scope = members.front();
            for (const int member : members)
                scope = LCA(scope, member);
            if (SplitArms(name, members, scope))
                continue;
            auto &body = *m_scopes[scope].body;
            const auto first = std::ranges::find_if(body, [&](const auto &statement) { return statement && Mentions(statement, name); });
            if (first != body.end())
                if (auto assignment = NodeCast<AssignmentStatementNode>(*first);
                    assignment && IsBareIdentifier(assignment->left, name) && !ExpressionMentions(assignment->right, name)) {
                    *first = Fission::MakeShared<VariableDeclarationNode>(assignment->left, assignment->right);
                    continue;
                }
            InsertLeadingDeclaration(body, name);
        }
        return true;
    }
    // for a name with no declaration anywhere, insert `local vN` at the lowest scope dominating all
    // its accesses, hoisted out of any loop body (a loop-carried value must be declared outside the
    // loop or it re-initialises each iteration).
    // the first statement of a body that may mention each name; a promotion keeps every position, any other edit drops the index
    struct FirstMentions {
        boost::unordered_flat_map<std::string, size_t> first;
        size_t everything = SIZE_MAX;
    };
    boost::unordered_flat_map<const std::vector<std::shared_ptr<Statement>> *, FirstMentions> m_firstMentions;

    const FirstMentions &FirstMentionsOf(const std::vector<std::shared_ptr<Statement>> &body) {
        auto [entry, fresh] = m_firstMentions.try_emplace(&body);
        if (fresh)
            for (size_t i = 0; i < body.size(); ++i) {
                if (!body[i])
                    continue;
                auto [mentions, computed] = m_mentions.try_emplace(body[i]);
                if (computed)
                    mentions->second = CollectCached(body[i]);
                if (mentions->second.everything && entry->second.everything == SIZE_MAX)
                    entry->second.everything = i;
                for (const auto &mentioned : mentions->second.names)
                    entry->second.first.try_emplace(mentioned, i);
            }
        return entry->second;
    }

    // Where the first statement of the body to mention the name assigns it, turns that into its declaration: one node with its value,
    // which the naming passes after this match on.
    bool Promote(std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
        const auto &mentions = FirstMentionsOf(body);
        size_t at = mentions.everything;
        if (const auto found = mentions.first.find(name); found != mentions.first.end())
            at = (std::min)(at, found->second);
        if (at >= body.size())
            return false;
        auto &stmt = body[at];
        const auto asn = NodeCast<AssignmentStatementNode>(stmt);
        if (!asn || !IsBareIdentifier(asn->left, name) || ExpressionMentions(asn->right, name))
            return false;
        stmt = Fission::MakeShared<VariableDeclarationNode>(asn->left, asn->right);
        return true;
    }

    // Declares the variables of this name that closures share where the bytecode makes them: within the innermost loop that ends them
    // each pass, above the loops they outlive. Drops the scopes they take; true once none is left.
    bool DeclareShared(const std::string &name, std::unordered_set<int> &unboundScopes) {
        const auto writes = m_sharedWrites.find(name);
        if (writes == m_sharedWrites.end())
            return false;
        std::set<int, std::greater<>> homes; // the inner ones first
        for (const auto &[scope, outlived] : writes->second) {
            if (!unboundScopes.contains(scope))
                continue;
            int home = scope;
            for (int left = outlived; m_scopes[home].parent >= 0 && !(m_scopes[home].repeats && left-- == 0);)
                home = m_scopes[home].parent;
            homes.insert(home);
        }
        for (const int home : homes) {
            int target = -1;
            for (const int scope : unboundScopes)
                if (IsAncestorOrSelf(home, scope))
                    target = target < 0 ? scope : LCA(target, scope);
            if (target < 0)
                continue;
            for (int at = target; at != home; at = m_scopes[at].parent)
                if (m_scopes[at].repeats)
                    target = m_scopes[at].parent;
            std::erase_if(unboundScopes, [&](const int scope) { return IsAncestorOrSelf(home, scope); });
            if (Promote(*m_scopes[target].body, name))
                continue;
            InsertLeadingDeclaration(*m_scopes[target].body, name);
            DemoteNestedLocalFunctions(*m_scopes[target].body, name);
            m_firstMentions.clear();
        }
        return unboundScopes.empty();
    }

    void InsertMissingDeclarations() {
        for (const auto &[name, scopeSet] : m_access) {
            if (scopeSet.empty())
                continue;

            std::unordered_set<int> unboundScopes;
            for (int scopeId : scopeSet)
                if (!IsWithinScopedBinding(name, scopeId))
                    unboundScopes.insert(scopeId);
            if (unboundScopes.empty())
                continue;

            if (AllAccessesCovered(name))
                continue;
            if (DeclareShared(name, unboundScopes))
                continue;
            LeaveOtherVariables(name, unboundScopes);

            int target = *unboundScopes.begin();
            for (int s : unboundScopes)
                target = LCA(target, s);
            if (target < 0)
                continue;

            if (!HasUnboundBareAssignment(name) && !m_declSites.contains(name))
                continue;

            if (DeclareIndependentArms(name, unboundScopes, target)) {
                m_firstMentions.clear();
                continue;
            }

            if (m_scopes[target].isLoopBody && !m_capturedNames.contains(name) && Promote(*m_scopes[target].body, name))
                continue;
            // a captured name set before any read in each iteration is that iteration's cell; above the loop all closures would share one
            if (bool assigned = false;
                m_scopes[target].isLoopBody && m_capturedNames.contains(name) && AssignedBeforeReadIn(m_scopes[target], name, assigned) && assigned) {
                InsertLeadingDeclaration(*m_scopes[target].body, name);
                m_firstMentions.clear();
                continue;
            }

            // hoist above every loop body: a decl inside a loop re-runs per iteration
            while (target >= 0 && m_scopes[target].isLoopBody && m_scopes[target].parent >= 0)
                target = m_scopes[target].parent;
            if (target < 0)
                continue;

            if (DemoteOutermostDeclarations(target, name))
                m_firstMentions.clear();
            else if (!HasUnboundBareAssignment(name))
                continue; // a local nothing writes would hide the misplaced declaration: DemoteDeepDeclarations moves it, or the source check reports it
            auto *body = m_scopes[target].body;
            const bool promoted = Promote(*body, name);

            // Otherwise the bare assignment lives in a deeper scope (e.g. a loop body while the value is
            // carried across iterations / read after the loop). Declare `local name` once at the target
            // scope so every use; including the deeper writes; binds to it instead of leaking a global.
            if (!promoted) {
                InsertLeadingDeclaration(*body, name);
                DemoteNestedLocalFunctions(*body, name);
                m_firstMentions.clear();
            }
        }
        m_firstMentions.clear();
    }

    // is `anc` an ancestor of (or equal to) scope `s` in the scope tree? The walk numbers scopes in preorder, so a
    // scope's subtree is the id range up to its last descendant.
    bool HasOuterDeclaration(const std::string &name, int scopeId) const {
        const auto declarations = m_declSites.find(name);
        if (declarations == m_declSites.end())
            return false;
        return std::any_of(declarations->second.begin(), declarations->second.end(), [&](const auto &declaration) {
            return declaration.first != scopeId && IsAncestorOrSelf(declaration.first, scopeId);
        });
    }

    bool HasOuterWrite(const std::string &name, int scopeId) const {
        const auto writes = m_writeSites.find(name);
        if (writes == m_writeSites.end())
            return false;
        return std::any_of(writes->second.begin(), writes->second.end(), [&](const auto &write) {
            return write.first != scopeId && IsAncestorOrSelf(write.first, scopeId);
        });
    }

    bool IsAncestorOrSelf(int anc, int s) const {
        if (m_subtreeEnd.size() != m_scopes.size()) {
            m_subtreeEnd.assign(m_scopes.size(), 0);
            for (int id = static_cast<int>(m_scopes.size()) - 1; id >= 0; --id) {
                m_subtreeEnd[id] = (std::max)(m_subtreeEnd[id], id);
                if (const int parent = m_scopes[id].parent; parent >= 0)
                    m_subtreeEnd[parent] = (std::max)(m_subtreeEnd[parent], m_subtreeEnd[id]);
            }
        }
        return anc >= 0 && s >= anc && s <= m_subtreeEnd[anc];
    }

    // whether the walk met a use of a name declared once before it met the declaration
    bool UsedBeforeDeclared(const std::string &name) const {
        const auto accesses = m_accessSites.find(name);
        const auto declarations = m_declSites.find(name);
        if (accesses == m_accessSites.end() || declarations == m_declSites.end())
            return false;
        const size_t declared = declarations->second.front().second;
        return std::ranges::any_of(accesses->second, [&](const auto &access) {
            return access.second < declared && !IsWithinScopedBinding(name, access.first);
        });
    }

    // M3: a name with exactly one `local name = expr` declaration whose scope does NOT dominate all of
    // its accesses is placed too deep (a use sits above or beside the decl and reads a global/nil).
    // Hoist it: declare `local name` once at the access LCA and turn the original into a plain
    // assignment. Conservative gates keep this off deliberate shadowing and the interim-name-mismatch
    // case: single decl only; multiple declarations can represent intentional shadowing.
    void DemoteDeepDeclarations() {
        enum class SiteKind : uint8_t { Variable, Function, Call };
        using Sites = std::unordered_map<std::string, std::vector<std::pair<int, SiteKind>>>;
        // a block is indexed once instead of rescanned per name
        std::unordered_map<const std::vector<std::shared_ptr<Statement>> *, Sites> sitesByBody;
        const auto sitesOf = [&](const std::vector<std::shared_ptr<Statement>> &body) -> const Sites & {
            auto [it, fresh] = sitesByBody.try_emplace(&body);
            for (int i = 0; fresh && i < static_cast<int>(body.size()); ++i) {
                    if (auto vd = NodeCast<VariableDeclarationNode>(body[i]))
                        it->second[DeclName(vd)].emplace_back(i, SiteKind::Variable);
                    else if (auto fdn = NodeCast<FunctionDeclarationNode>(body[i]); fdn && fdn->bIsLocalDeclaration)
                        it->second[fdn->functionName].emplace_back(i, SiteKind::Function);
                    else if (const auto *results = DeclaredResults(body[i]))
                        for (const auto &result : *results)
                            it->second[NameOf(result)].emplace_back(i, SiteKind::Call);
            }
            return it->second;
        };
        for (const auto &[name, count] : m_declCount) {
            if (count != 1)
                continue; // multiple decls -> intentional shadowing, leave it
            const auto scopeIt = m_declScope.find(name);
            const auto accIt = m_access.find(name);
            if (scopeIt == m_declScope.end() || accIt == m_access.end())
                continue;
            const int declScope = scopeIt->second;
            // earlier reads bind to the enclosing loop variable of the same name, not to this shadowing local
            if (IsWithinScopedBinding(name, declScope))
                continue;
            // A captured local declared in a loop body is already a per-iteration binding. Its closure
            // access is recorded in an outer scope, but demoting the declaration there would make every
            // iteration share it; leave the declaration where the binding is created.
            // a register name also read outside the loop carries the last iteration's value out
            if (m_capturedNames.contains(name) && m_scopes[declScope].isLoopBody && !HasOuterDeclaration(name, declScope) &&
                !HasOuterWrite(name, declScope) &&
                (!IsSyntheticName(name) || std::ranges::all_of(m_readSites[name], [&](const auto &read) {
                     return IsAncestorOrSelf(declScope, read.first) || IsWithinScopedBinding(name, read.first);
                 })))
                continue;

            // what a loop variable or parameter of the same name binds is no access of the local
            int lca = declScope;
            for (const int scope : accIt->second)
                if (!IsWithinScopedBinding(name, scope))
                    lca = LCA(lca, scope);
            if (lca < 0)
                continue;

            // if the decl scope already dominates every access, placement is fine unless a use precedes
            // the decl within that same block; both are handled by targeting the access LCA and, when it
            // equals the decl scope, checking statement order below.
            const int target = lca;
            if (!IsAncestorOrSelf(target, declScope))
                continue; // decl not inside the LCA subtree -> unusual shape, skip
            if (target == declScope && !UsedBeforeDeclared(name))
                continue;
            auto *declBody = m_scopes[declScope].body;
            // Find the declaration in its owning block.
            int declIdx = -1;
            bool callDecl = false;
            std::shared_ptr<FunctionDeclarationNode> functionDecl;
            const auto &sites = sitesOf(*declBody);
            if (const auto found = sites.find(name); found != sites.end())
                for (const auto &[i, kind] : found->second) {
                    if (kind == SiteKind::Function && lca == declScope)
                        continue;
                    declIdx = i;
                    callDecl = kind == SiteKind::Call;
                    if (kind == SiteKind::Function)
                        functionDecl = std::static_pointer_cast<FunctionDeclarationNode>((*declBody)[i]);
                    break;
                }
            if (declIdx < 0)
                continue;

            // a declaration put in since the walk already stands above every use
            if (target == declScope && (*declBody)[declIdx] != m_declaredBy[name])
                continue;

            // the target declares one of its own behind the block this one is in: they are two variables
            if (target != declScope) {
                const auto &own = sitesOf(*m_scopes[target].body);
                const auto found = own.find(name);
                const auto behind = [&](const auto &site) {
                    if (site.second != SiteKind::Variable)
                        return false;
                    std::vector<std::shared_ptr<Statement>> ahead(m_scopes[target].body->begin(), m_scopes[target].body->begin() + site.first);
                    bool holds = false;
                    auto look = [&](std::vector<std::shared_ptr<Statement>> &inner) { holds = holds || &inner == declBody; };
                    Fission::VisitEveryBlock(ahead, look);
                    return holds;
                };
                if (found != own.end() && std::ranges::any_of(found->second, behind))
                    continue;
            }

            // rewrite: `local name = expr` becomes `name = expr`; declare `local name` at target front
            if (functionDecl)
                functionDecl->bIsLocalDeclaration = false;
            else if (callDecl)
                AssignResults(*declBody, static_cast<size_t>(declIdx), {name});
            else if (m_splitOff.contains((*declBody)[declIdx]))
                declBody->erase(declBody->begin() + declIdx);
            else {
                auto vd = std::static_pointer_cast<VariableDeclarationNode>((*declBody)[declIdx]);
                (*declBody)[declIdx] =
                    Fission::MakeShared<AssignmentStatementNode>(vd->identifier, vd->value ? vd->value : Fission::MakeShared<NilLiteralNode>());
            }
            sitesByBody.erase(declBody);
            const auto &targetSites = sitesOf(*m_scopes[target].body);
            const auto targetFound = targetSites.find(name);
            const bool alreadyDeclared = targetFound != targetSites.end() && std::ranges::any_of(targetFound->second, [](const auto &site) {
                return site.second == SiteKind::Variable;
            });
            if (!alreadyDeclared) {
                InsertLeadingDeclaration(*m_scopes[target].body, name);
                DemoteNestedLocalFunctions(*m_scopes[target].body, name);
                sitesByBody.erase(m_scopes[target].body);
            }
        }
    }

    void InsertMultiDeclarationFallbacks() {
        auto *root = m_scopes.front().body;
        std::unordered_set<std::string> rootDeclarations;
        for (const auto &stmt : *root)
            if (auto decl = NodeCast<VariableDeclarationNode>(stmt))
                if (const auto name = DeclName(decl); IsRegisterName(name))
                    rootDeclarations.insert(name);

        for (const auto &name : m_bareAssigned) {
            if (m_splitNames.contains(name) || !HasUnboundBareAssignment(name) || m_declCount[name] <= 1 || rootDeclarations.contains(name) || AllAccessesCovered(name))
                continue;
            InsertLeadingDeclaration(*root, name);
            DemoteNestedLocalFunctions(*root, name);
            rootDeclarations.insert(name);
        }
    }

    static std::unordered_set<std::string> BoundOutsideBody(const FunctionDeclarationNode &fn) {
        auto names = fn.capturedNames;
        for (const auto &argument : fn.argumentsNames | std::views::values)
            if (auto id = argument ? NodeCast<IdentifierExpressionNode>(argument->argumentName) : nullptr; id && id->identifier)
                names.insert(id->identifier->name);
        return names;
    }

    static std::string DeclName(const std::shared_ptr<VariableDeclarationNode> &vd) {
        if (auto id = NodeCast<IdentifierExpressionNode>(vd->identifier); id && id->identifier)
            return id->identifier->name;
        return {};
    }

    static bool IsBareIdentifier(const std::shared_ptr<Expression> &e, const std::string &name) {
        if (auto id = NodeCast<IdentifierExpressionNode>(e); id && id->identifier)
            return id->identifier->name == name;
        return false;
    }

    MentionSet CollectCached(const std::shared_ptr<Statement> &s) {
        CachedMentionSet set{{}, false, &m_closures, &m_interner};
        CollectStatementMentions(s, set);
        MentionSet spelled{{}, set.everything};
        spelled.names.reserve(set.names.size());
        for (const auto id : set.names)
            spelled.names.insert(m_interner.Name(id));
        return spelled;
    }

    bool StatementMentions(const std::shared_ptr<Statement> &s, const std::string &name) {
        if (!s)
            return false;
        auto [entry, fresh] = m_mentions.try_emplace(s);
        if (fresh)
            entry->second = CollectCached(s);
        return entry->second.everything || entry->second.names.contains(name);
    }

    // Every name `s` may read or write, with `everything` for a node of unknown shape.
    template <class Out> static void CollectStatementMentions(const std::shared_ptr<Statement> &s, Out &out) {
        if (!s)
            return;
        if (auto fdn = NodeCast<FunctionDeclarationNode>(s)) {
            // `function t.f()` reads `t`
            if (!fdn->bIsLocalDeclaration && !fdn->functionName.empty())
                out.Add(fdn->functionName.substr(0, fdn->functionName.find_first_of(".:")));
            CollectFunctionMentions(fdn, out);
            return;
        }
        if (auto cls = NodeCast<ClassDeclarationNode>(s)) {
            out.Add(cls->className);
            CollectExprMentions(cls->superclass, out);
            for (const auto &method : cls->methods)
                if (method)
                    CollectFunctionMentions(method, out);
            return;
        }
        ForEachStatementExpression(s, [&](const std::shared_ptr<Expression> &e) { CollectExprMentions(e, out); });
        if (const auto expression = AsExpression(s))
            CollectExprMentions(expression, out);
        ForEachChildBlock(s, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &c : body)
                CollectStatementMentions(c, out);
        });
    }

    // Scoped name resolution for closure mentions: a read resolves to a binding declared in the
    // function (parameter, local, call result, loop variable, local function) when it is in scope at
    // the read. Only reads that stay unresolved reach an enclosing function or global.
    // per-frame declarations plus how many open frames declare each name, so a lookup is one probe at any depth
    struct ScopeChain {
        std::vector<boost::unordered_flat_set<std::string>> frames;
        boost::unordered_flat_map<std::string, uint32_t> active;
        explicit ScopeChain(size_t depth) : frames(depth) {}
        void Declare(const std::string &name) {
            if (frames.back().insert(name).second)
                ++active[name];
        }
        void Pop() {
            for (const auto &name : frames.back())
                if (const auto it = active.find(name); it != active.end() && --it->second == 0)
                    active.erase(it);
            frames.pop_back();
        }
    };

    // an inner scope lives exactly as long as its walk; outer scopes are never written while it is open
    struct ScopePush {
        ScopeChain &scopes;
        explicit ScopePush(ScopeChain &chain) : scopes(chain) { scopes.frames.emplace_back(); }
        ~ScopePush() { scopes.Pop(); }
    };

    static bool IsActive(const ScopeChain &scopes, const std::string &name) { return scopes.active.contains(name); }

    static void DeclareName(ScopeChain &scopes, const std::shared_ptr<Expression> &identifier) {
        if (auto *const id = NodeAs<IdentifierExpressionNode>(identifier); id && id->identifier)
            scopes.Declare(id->identifier->name);
    }

    static void DeclareFunctionArguments(const FunctionDeclarationNode &fn, ScopeChain &scopes) {
        for (const auto &argument : fn.argumentsNames | std::views::values)
            if (argument)
                DeclareName(scopes, argument->argumentName);
    }

    static const ClosureReads &InnerReads(const std::shared_ptr<FunctionDeclarationNode> &fn, CachedMentionSet &out) {
        if (const auto known = out.closures->find(fn); known != out.closures->end())
            return known->second;
        CachedMentionSet inner{{}, false, out.closures, out.interner};
        ScopeChain scopes(1);
        DeclareFunctionArguments(*fn, scopes);
        for (const auto &statement : fn->lpFunctionBody->body)
            WalkStmtOuterReads(statement, scopes, inner);
        return out.closures->insert_or_assign(fn, ClosureReads{std::move(inner.names), inner.everything}).first->second;
    }

    static void AddOuterReads(const ClosureReads &reads, const ScopeChain &scopes, CachedMentionSet &out) {
        for (const auto id : reads.names)
            if (!IsActive(scopes, out.interner->Name(id)))
                out.names.insert(id);
        out.everything = out.everything || reads.everything;
    }

    template <class Out> static void WalkExprOuterReads(const std::shared_ptr<Expression> &expression, ScopeChain &scopes, Out &out) {
        if (!expression)
            return;
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            if (auto *const id = static_cast<IdentifierExpressionNode *>(expression.get()); id->identifier && !IsActive(scopes, id->identifier->name))
                out.Add(id->identifier->name);
            return;
        case ASTNodeKind::MemberExpression: {
            auto *const member = static_cast<MemberExpressionNode *>(expression.get());
            WalkExprOuterReads(member->table, scopes, out); // `.key` is a field name, not a read
            return;
        }
        case ASTNodeKind::IndexExpression: {
            auto *const index = static_cast<IndexExpressionNode *>(expression.get());
            WalkExprOuterReads(index->left, scopes, out);
            WalkExprOuterReads(index->right, scopes, out);
            return;
        }
        case ASTNodeKind::TableBinaryExpression: {
            auto *const binary = static_cast<TableBinaryExpressionNode *>(expression.get());
            WalkExprOuterReads(binary->left, scopes, out);
            WalkExprOuterReads(binary->right, scopes, out);
            return;
        }
        case ASTNodeKind::BinaryExpression: {
            auto *const binary = static_cast<BinaryExpressionNode *>(expression.get());
            if (binary->op == "=") {
                WalkExprOuterReads(binary->right, scopes, out); // table entry key
                return;
            }
            WalkExprOuterReads(binary->left, scopes, out);
            WalkExprOuterReads(binary->right, scopes, out);
            return;
        }
        case ASTNodeKind::CallExpression: {
            auto *const call = static_cast<CallExpressionNode *>(expression.get());
            WalkExprOuterReads(call->callee, scopes, out);
            for (const auto &argument : call->arguments)
                WalkExprOuterReads(argument, scopes, out);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            auto *const call = static_cast<NameCallExpressionNode *>(expression.get());
            WalkExprOuterReads(call->calledOn, scopes, out);
            for (const auto &argument : call->arguments)
                WalkExprOuterReads(argument, scopes, out);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(expression);
            if constexpr (std::is_same_v<Out, CachedMentionSet>) {
                if (fn->lpFunctionBody)
                    AddOuterReads(InnerReads(fn, out), scopes, out);
                return;
            }
            if (fn->lpFunctionBody) {
                const ScopePush push{scopes};
                auto &inner = scopes;
                DeclareFunctionArguments(*fn, inner);
                for (const auto &statement : fn->lpFunctionBody->body)
                    WalkStmtOuterReads(statement, inner, out);
            }
            return;
        }
        default:
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExprOuterReads(child, scopes, out); });
            return;
        }
    }

    static void DeclareCallResults(const std::shared_ptr<Expression> &expression, ScopeChain &scopes) {
        if (auto *const call = NodeAs<CallExpressionNode>(expression); call && call->bIsLocalDeclaration)
            for (const auto &ret : call->rets)
                DeclareName(scopes, ret);
        else if (auto *const call = NodeAs<NameCallExpressionNode>(expression); call && call->bIsLocalDeclaration)
            for (const auto &ret : call->rets)
                DeclareName(scopes, ret);
    }

    template <class Out> static void WalkStmtOuterReads(const std::shared_ptr<Statement> &statement, ScopeChain &scopes, Out &out) {
        if (!statement)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            auto *const declaration = static_cast<VariableDeclarationNode *>(statement.get());
            WalkExprOuterReads(declaration->value, scopes, out);
            DeclareName(scopes, declaration->identifier);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            auto *const assignment = static_cast<AssignmentStatementNode *>(statement.get());
            if (auto *const id = NodeAs<IdentifierExpressionNode>(assignment->left); id && id->identifier) {
                if (!IsActive(scopes, id->identifier->name))
                    out.Add(id->identifier->name);
            } else {
                WalkExprOuterReads(assignment->left, scopes, out);
            }
            WalkExprOuterReads(assignment->right, scopes, out);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            auto *const compound = static_cast<CompoundBinaryExpressionNode *>(statement.get());
            WalkExprOuterReads(compound->left, scopes, out);
            WalkExprOuterReads(compound->right, scopes, out);
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            auto *const expression = static_cast<ExpressionStatementNode *>(statement.get());
            WalkExprOuterReads(expression->expression, scopes, out);
            DeclareCallResults(expression->expression, scopes);
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            auto *const ret = static_cast<ReturnStatementNode *>(statement.get());
            for (const auto &value : ret->returnValues)
                WalkExprOuterReads(value, scopes, out);
            return;
        }
        case ASTNodeKind::IfStatement: {
            auto *const branch = static_cast<IfStatementNode *>(statement.get());
            WalkExprOuterReads(branch->condition, scopes, out);
            if (branch->thenBranch) {
                const ScopePush push{scopes};
                auto &inner = scopes;
                for (const auto &child : branch->thenBranch->body)
                    WalkStmtOuterReads(child, inner, out);
            }
            if (branch->elseBranch) {
                const ScopePush push{scopes};
                auto &inner = scopes;
                for (const auto &child : branch->elseBranch->body)
                    WalkStmtOuterReads(child, inner, out);
            }
            return;
        }
        case ASTNodeKind::WhileStatement: {
            auto *const loop = static_cast<WhileStatementNode *>(statement.get());
            WalkExprOuterReads(loop->condition, scopes, out);
            if (loop->body) {
                const ScopePush push{scopes};
                auto &inner = scopes;
                for (const auto &child : loop->body->body)
                    WalkStmtOuterReads(child, inner, out);
            }
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            auto *const loop = static_cast<RepeatStatementNode *>(statement.get());
            const ScopePush push{scopes};
            auto &inner = scopes;
            if (loop->body)
                for (const auto &child : loop->body->body)
                    WalkStmtOuterReads(child, inner, out);
            WalkExprOuterReads(loop->condition, inner, out);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            auto *const loop = static_cast<ForNumericNode *>(statement.get());
            WalkExprOuterReads(loop->startVariable, scopes, out);
            WalkExprOuterReads(loop->increaseBy, scopes, out);
            WalkExprOuterReads(loop->maxIncreased, scopes, out);
            const ScopePush push{scopes};
            auto &inner = scopes;
            DeclareName(inner, loop->loopVariable);
            if (loop->lpLoopBody)
                for (const auto &child : loop->lpLoopBody->body)
                    WalkStmtOuterReads(child, inner, out);
            return;
        }
        case ASTNodeKind::ForGeneral: {
            auto *const loop = static_cast<ForGeneralNode *>(statement.get());
            WalkExprOuterReads(loop->generator, scopes, out);
            WalkExprOuterReads(loop->state, scopes, out);
            WalkExprOuterReads(loop->index, scopes, out);
            const ScopePush push{scopes};
            auto &inner = scopes;
            for (const auto &variable : loop->loopVariables)
                DeclareName(inner, variable);
            if (loop->body)
                for (const auto &child : loop->body->body)
                    WalkStmtOuterReads(child, inner, out);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode: {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(statement);
            if (fn->bIsLocalDeclaration) {
                if (!fn->functionName.empty())
                    scopes.Declare(fn->functionName);
            }
            if constexpr (std::is_same_v<Out, CachedMentionSet>) {
                if (fn->lpFunctionBody)
                    AddOuterReads(InnerReads(fn, out), scopes, out);
                return;
            }
            if (fn->lpFunctionBody) {
                const ScopePush push{scopes};
                auto &inner = scopes;
                DeclareFunctionArguments(*fn, inner);
                for (const auto &child : fn->lpFunctionBody->body)
                    WalkStmtOuterReads(child, inner, out);
            }
            return;
        }
        case ASTNodeKind::BlockStatement: {
            auto *const block = static_cast<BlockStatementNode *>(statement.get());
            const ScopePush push{scopes};
            auto &inner = scopes;
            for (const auto &child : block->body)
                WalkStmtOuterReads(child, inner, out);
            return;
        }
        case ASTNodeKind::Comment:
        case ASTNodeKind::BreakStatement:
        case ASTNodeKind::ContinueStatement:
            return;
        default:
            out.everything = true;
            return;
        }
    }

    // a closure reaches outer locals only through captures; its own same-named locals are not outer uses
    template <class Out> static void CollectFunctionMentions(const std::shared_ptr<FunctionDeclarationNode> &function, Out &out) {
        const auto &fn = *function;
        if (!fn.lpFunctionBody)
            return;
        if constexpr (std::is_same_v<Out, CachedMentionSet>) {
            const auto &reads = InnerReads(function, out);
            out.names.insert(reads.names.begin(), reads.names.end());
            out.everything = out.everything || reads.everything;
            for (const auto &name : fn.capturedNames)
                out.Add(name);
            return;
        }
        ScopeChain scopes(1);
        DeclareFunctionArguments(fn, scopes);
        for (const auto &c : fn.lpFunctionBody->body)
            WalkStmtOuterReads(c, scopes, out);
        for (const auto &name : fn.capturedNames)
            out.Add(name);
    }

    template <class Out> static void CollectExprMentions(const std::shared_ptr<Expression> &e, Out &out) {
        if (!e)
            return;
        switch (e->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            if (auto *id = static_cast<IdentifierExpressionNode *>(e.get()); id->identifier)
                out.Add(id->identifier->name);
            return;
        case ASTNodeKind::Identifier:
            if (auto id = NodeAs<Identifier>(e))
                out.Add(id->name);
            return;
        case ASTNodeKind::BinaryExpression:
        case ASTNodeKind::TableBinaryExpression: {
            auto *b = static_cast<BinaryExpressionNode *>(e.get());
            if (e->nodeKind == ASTNodeKind::BinaryExpression && b->op == "=") {
                CollectExprMentions(b->right, out);
                return;
            }
            CollectExprMentions(b->left, out);
            CollectExprMentions(b->right, out);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            auto *b = static_cast<CompoundBinaryExpressionNode *>(e.get());
            CollectExprMentions(b->left, out);
            CollectExprMentions(b->right, out);
            return;
        }
        case ASTNodeKind::UnaryExpression:
            CollectExprMentions(static_cast<UnaryExpressionNode *>(e.get())->operand, out);
            return;
        case ASTNodeKind::IfExpression: {
            auto *i = static_cast<IfExpressionNode *>(e.get());
            CollectExprMentions(i->condition, out);
            CollectExprMentions(i->thenExpr, out);
            CollectExprMentions(i->elseExpr, out);
            return;
        }
        case ASTNodeKind::IndexExpression: {
            auto *ix = static_cast<IndexExpressionNode *>(e.get());
            CollectExprMentions(ix->left, out);
            CollectExprMentions(ix->right, out);
            return;
        }
        case ASTNodeKind::MemberExpression: {
            auto *m = static_cast<MemberExpressionNode *>(e.get());
            CollectExprMentions(m->table, out);
            CollectExprMentions(m->key, out);
            return;
        }
        case ASTNodeKind::CallExpression: {
            auto *c = static_cast<CallExpressionNode *>(e.get());
            CollectExprMentions(c->callee, out);
            for (const auto &a : c->arguments)
                CollectExprMentions(a, out);
            for (const auto &r : c->rets)
                CollectExprMentions(r, out);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            auto *c = static_cast<NameCallExpressionNode *>(e.get());
            CollectExprMentions(c->calledOn, out);
            // callWhat is the method name, not a variable reference.
            for (const auto &a : c->arguments)
                CollectExprMentions(a, out);
            for (const auto &r : c->rets)
                CollectExprMentions(r, out);
            return;
        }
        case ASTNodeKind::LiteralValue:
            if (auto t = AsLiteral<TableLiteralNode>(e))
                for (const auto &el : t->expressions)
                    CollectExprMentions(el, out);
            return;
        case ASTNodeKind::FunctionDeclarationNode:
            CollectFunctionMentions(std::static_pointer_cast<FunctionDeclarationNode>(e), out);
            return;
        case ASTNodeKind::VarArgExpression:
        case ASTNodeKind::NoExpression:
        case ASTNodeKind::Comment:
            return;
        default:
            out.everything = true;
            return;
        }
    }

    static bool ContinuesLoop(const std::shared_ptr<Statement> &s) {
        if (!s)
            return false;
        if (s->nodeKind == ASTNodeKind::ContinueStatement)
            return true;
        const auto anyIn = [](const std::shared_ptr<BlockStatementNode> &block) { return block && std::ranges::any_of(block->body, ContinuesLoop); };
        if (auto iff = NodeCast<IfStatementNode>(s))
            return anyIn(iff->thenBranch) || anyIn(iff->elseBranch);
        if (auto blk = NodeCast<BlockStatementNode>(s))
            return anyIn(blk);
        return false; // nested loops own their continues; functions have their own bodies
    }

    // Luau rejects `continue` jumping over a local that the `until` condition reads. Declare such
    // locals ahead of the first continue; each iteration still starts them fresh.
    void PredeclareRepeatConditionLocals(std::vector<std::shared_ptr<Statement>> &stmts) {
        for (auto &stmt : stmts) {
            auto loop = NodeCast<RepeatStatementNode>(stmt);
            if (!loop || !loop->body)
                continue;
            auto &body = loop->body->body;
            const auto firstContinue = std::ranges::find_if(body, ContinuesLoop);
            if (firstContinue == body.end())
                continue;
            std::vector<std::string> names;
            for (auto it = firstContinue + 1; it != body.end(); ++it) {
                if (auto decl = NodeCast<VariableDeclarationNode>(*it)) {
                    const auto name = DeclName(decl);
                    if (name.empty() || !ExpressionMentions(loop->condition, name))
                        continue;
                    *it = Fission::MakeShared<AssignmentStatementNode>(decl->identifier, decl->value ? decl->value : Fission::MakeShared<NilLiteralNode>());
                    names.push_back(name);
                } else if (auto fn = NodeCast<FunctionDeclarationNode>(*it); fn && fn->bIsLocalDeclaration) {
                    if (!ExpressionMentions(loop->condition, fn->functionName))
                        continue;
                    fn->bIsLocalDeclaration = false;
                    names.push_back(fn->functionName);
                } else if (const auto *results = DeclaredResults(*it)) {
                    std::vector<std::string> read;
                    for (const auto &result : *results)
                        if (auto name = NameOf(result); !name.empty() && ExpressionMentions(loop->condition, name))
                            read.push_back(std::move(name));
                    if (read.empty())
                        continue;
                    const auto at = static_cast<size_t>(it - body.begin());
                    it = body.begin() + static_cast<ptrdiff_t>(at + AssignResults(body, at, read));
                    names.insert(names.end(), read.begin(), read.end());
                }
            }
            for (auto &s : body) {
                if (auto iff = NodeCast<IfStatementNode>(s)) {
                    AssignContinueDeclarations(iff->thenBranch, loop->condition);
                    AssignContinueDeclarations(iff->elseBranch, loop->condition);
                } else if (auto blk = NodeCast<BlockStatementNode>(s)) {
                    AssignContinueDeclarations(blk, loop->condition);
                }
            }
            for (auto name = names.rbegin(); name != names.rend(); ++name)
                body.insert(body.begin(), Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(*name)));
        }
    }

    // A latch duplicated ahead of `continue` redeclares the until-condition locals in a nested scope; assign them instead.
    void AssignContinueDeclarations(const std::shared_ptr<BlockStatementNode> &block, const std::shared_ptr<Expression> &condition) {
        if (!block || !std::ranges::any_of(block->body, ContinuesLoop))
            return;
        const bool continuesHere = std::ranges::any_of(block->body, [](const auto &s) { return s && s->nodeKind == ASTNodeKind::ContinueStatement; });
        const auto named = [&](const std::string &name) { return continuesHere && !name.empty() && ExpressionMentions(condition, name); };
        for (size_t at = 0; at < block->body.size(); ++at) {
            auto &s = block->body[at];
            if (auto decl = NodeCast<VariableDeclarationNode>(s)) {
                if (named(DeclName(decl)))
                    s = Fission::MakeShared<AssignmentStatementNode>(decl->identifier, decl->value ? decl->value : Fission::MakeShared<NilLiteralNode>());
            } else if (auto fn = NodeCast<FunctionDeclarationNode>(s); fn && fn->bIsLocalDeclaration) {
                if (named(fn->functionName))
                    fn->bIsLocalDeclaration = false;
            } else if (const auto *results = DeclaredResults(s)) {
                std::vector<std::string> read;
                for (const auto &result : *results)
                    if (auto name = NameOf(result); named(name))
                        read.push_back(std::move(name));
                if (!read.empty())
                    at += AssignResults(block->body, at, read);
            } else if (auto iff = NodeCast<IfStatementNode>(s)) {
                AssignContinueDeclarations(iff->thenBranch, condition);
                AssignContinueDeclarations(iff->elseBranch, condition);
            } else if (auto blk = NodeCast<BlockStatementNode>(s)) {
                AssignContinueDeclarations(blk, condition);
            }
        }
    }

    void CoalesceAdjacentDeclarations(std::vector<std::shared_ptr<Statement>> &stmts) {
        std::optional<ReferenceCaptureScan> scan;
        for (size_t i = 0; i + 1 < stmts.size(); ++i) {
            auto decl =
                stmts[i] && stmts[i]->nodeKind == ASTNodeKind::VariableDeclaration ? std::static_pointer_cast<VariableDeclarationNode>(stmts[i]) : nullptr;
            auto asn = stmts[i + 1] && stmts[i + 1]->nodeKind == ASTNodeKind::AssignmentStatement
                           ? std::static_pointer_cast<AssignmentStatementNode>(stmts[i + 1])
                           : nullptr;
            const auto name = decl ? DeclName(decl) : std::string{};
            if (const auto declared = decl ? NodeCast<IdentifierExpressionNode>(decl->identifier) : nullptr;
                declared && declared->identifier && declared->identifier->bHeldRegister)
                continue;
            auto lhs = asn && asn->left && asn->left->nodeKind == ASTNodeKind::IdentifierExpression
                           ? std::static_pointer_cast<IdentifierExpressionNode>(asn->left)
                           : nullptr;
            // `local f; f = function ... end` is what `local function f` means, self-references included
            if (auto fn = asn && asn->right && asn->right->nodeKind == ASTNodeKind::FunctionDeclarationNode
                              ? std::static_pointer_cast<FunctionDeclarationNode>(asn->right)
                              : nullptr;
                fn && fn->bAnonymousInline && !fn->bNewEachTime && decl && !decl->value && lhs && lhs->identifier && lhs->identifier->name == name) {
                fn->bCapturesSelf = fn->bCapturesSelf || ExpressionMentions(fn, name);
                fn->functionName = name;
                fn->bAnonymousInline = false;
                fn->bIsLocalDeclaration = true;
                stmts[i] = fn;
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1));
                if (scan)
                    scan->Erased();
                continue;
            }
            if (decl && !decl->value && !name.empty() && lhs && lhs->identifier && lhs->identifier->name == name && !ExpressionMentions(asn->right, name)) {
                if (!scan)
                    scan.emplace(stmts, m_effects);
                if (scan->Keeps(i + 2, name))
                    continue;
                decl->value = asn->right;
                stmts.erase(stmts.begin() + static_cast<std::ptrdiff_t>(i + 1));
                scan->Erased();
                --i;
            }
        }
    }
};
