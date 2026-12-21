// Applies detector-proposed names within lexical bindings while blocking collisions and shadows.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <cctype>
#include <functional>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ScopeAwareRenamer {
  public:
    // Returns (autoName, newName) candidates whose binding lives in `scope`.
    using Detector = std::function<std::vector<std::pair<std::string, std::string>>(const std::vector<std::shared_ptr<Statement>> &)>;

    // When `includeParams` is set, a candidate whose autoName is a parameter of the enclosing function is
    // eligible: the parameter counts as that scope's single binding and the rename reaches its declaration
    // in the argument list. Off by default so passes that name locals-after-a-store (reverse-field, global
    // assignment) never rewrite a caller-facing parameter; opt in only where naming the argument is wanted
    // (e.g. `obj:SetAttribute("Range", arg1)` -> `range`).
    // Shared across runs of one detector whose empty answers are final (renames never create a candidate):
    // a function body settled with everything nested in it is skipped by every later run.
    struct ScopeMemo {
        std::function<bool(const std::vector<std::shared_ptr<Statement>> &)> settled;
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> inert;
        // closures under each child block, in walk order; renames never add or remove a closure
        boost::unordered_node_map<const std::vector<std::shared_ptr<Statement>> *, std::vector<std::shared_ptr<FunctionDeclarationNode>>> nested;
    };

    // per closure, the names `FreeNames` collects
    using FreeNameMemo = std::unordered_map<const FunctionDeclarationNode *, std::pair<std::shared_ptr<FunctionDeclarationNode>, std::unordered_set<std::string>>>;

    // `usedNames`/`usedReady`: a caller already holding every name of `root` shares that set instead of a fresh walk
    static void
    Run(std::vector<std::shared_ptr<Statement>> &root, const Detector &detect, bool includeParams = false,
        const std::shared_ptr<FunctionDeclarationNode> &enclosingFn = nullptr, ScopeMemo *memo = nullptr,
        boost::unordered_flat_set<std::string> *usedNames = nullptr, bool *usedReady = nullptr) {
        const Pass pass{detect, includeParams};
        Run(root, std::span{&pass, 1}, enclosingFn, memo, usedNames, usedReady);
    }

    struct Pass {
        Detector detect;
        bool includeParams = false;
    };

    // Applies each pass in order to a scope before descending into its nested functions, so one walk serves them all.
    static void Run(
        std::vector<std::shared_ptr<Statement>> &root, std::span<const Pass> passes, const std::shared_ptr<FunctionDeclarationNode> &enclosingFn = nullptr,
        ScopeMemo *memo = nullptr, boost::unordered_flat_set<std::string> *sharedUsed = nullptr, bool *sharedReady = nullptr
    ) {
        bool usedReady = false;
        boost::unordered_flat_set<std::string> usedNames; // computed lazily: only if some scope has candidates
        FreeNameMemo free, touched;
        NameIndex index;
        if (sharedUsed && sharedReady)
            ProcessScope(root, root, passes, *sharedUsed, *sharedReady, enclosingFn, memo, false, free, touched, nullptr);
        else
            ProcessScope(root, root, passes, usedNames, usedReady, enclosingFn, memo, false, free, touched, &index);
    }

    static void PruneStaleRenameComments(std::vector<std::shared_ptr<Statement>> &root) { PruneStaleRenameCommentsInScope(root, nullptr); }

    // `v<reg>` names a register, so the locals one register holds share it; each binding after a function's first of such a
    // name takes a fresh one, so a pass renaming by name sees one binding per name. Returns each fresh name's original.
    static std::unordered_map<std::string, std::string> SplitRedeclaredRegisterNames(const std::vector<std::shared_ptr<Statement>> &root) {
        RedeclarationSplit split;
        for (const auto &statement : root)
            CollectIdentifierNames(statement, split.names);
        // a debug name spelled like a register name is held escaped until the end
        std::vector<std::string> escaped;
        for (const auto &name : split.names)
            if (name.starts_with(kReservedNamePrefix))
                escaped.push_back(name.substr(kReservedNamePrefix.size()));
        split.names.insert(escaped.begin(), escaped.end());
        // a closure binding a name it also captures reads two bindings by that name, which RenameExpr cannot tell apart
        std::function<void(const std::vector<std::shared_ptr<Statement>> &)> unsafe = [&](const std::vector<std::shared_ptr<Statement>> &body) {
            std::vector<std::shared_ptr<FunctionDeclarationNode>> fns;
            for (const auto &statement : body)
                CollectNestedFunctions(statement, fns);
            for (const auto &fn : fns) {
                std::unordered_map<std::string, std::string> captured;
                for (const auto &name : fn->capturedNames)
                    captured.emplace(name, name);
                for (const auto &name : FunctionBoundKeys(fn, captured))
                    split.unsafe.insert(name);
                if (fn->lpFunctionBody && !fn->lpFunctionBody->bHoldsNoFunction)
                    unsafe(fn->lpFunctionBody->body);
            }
        };
        unsafe(root);
        SplitFunction(root, nullptr, split);
        return std::move(split.originals);
    }

    // a split binding no pass named takes its register name back: later passes read a register's phases from repeated names
    static void RestoreSplitNames(const std::vector<std::shared_ptr<Statement>> &root, const std::unordered_map<std::string, std::string> &originals) {
        if (originals.empty())
            return;
        const auto restore = [&](const std::shared_ptr<Identifier> &id) {
            if (const auto found = id ? originals.find(id->name) : originals.end(); found != originals.end())
                id->name = found->second;
        };
        std::function<void(const std::vector<std::shared_ptr<Statement>> &)> functions = [&](const std::vector<std::shared_ptr<Statement>> &body) {
            std::vector<std::shared_ptr<FunctionDeclarationNode>> fns;
            for (const auto &statement : body)
                CollectNestedFunctions(statement, fns);
            for (const auto &fn : fns) {
                const std::string receiver = fn->functionName.substr(0, fn->functionName.find_first_of(".:"));
                if (const auto found = originals.find(receiver); found != originals.end())
                    fn->functionName.replace(0, receiver.size(), found->second);
                std::vector<std::string> restored;
                for (auto it = fn->capturedNames.begin(); it != fn->capturedNames.end();)
                    if (const auto found = originals.find(*it); found != originals.end()) {
                        restored.push_back(found->second);
                        it = fn->capturedNames.erase(it);
                    } else
                        ++it;
                fn->capturedNames.insert(restored.begin(), restored.end());
                if (fn->lpFunctionBody && !fn->lpFunctionBody->bHoldsNoFunction)
                    functions(fn->lpFunctionBody->body);
            }
        };
        for (const auto &statement : root)
            WalkStmt(statement, restore);
        functions(root);
    }

    // the lifter's name for a captured local with no debug name (`captured1_3_17`)
    static bool IsCapturedPlaceholder(const std::string &s) {
        return s.size() > 8 && s.starts_with("captured") && std::isdigit(static_cast<unsigned char>(s[8]));
    }

    // a constant-case name in camel case; "" unless `s` is one
    static std::string CamelFromConstant(const std::string &s) {
        if (s.empty() || !std::isupper(static_cast<unsigned char>(s[0])))
            return "";
        for (const char c : s)
            if (!std::isupper(static_cast<unsigned char>(c)) && !std::isdigit(static_cast<unsigned char>(c)) && c != '_')
                return "";
        std::string out;
        bool upper = false;
        for (const char c : s) {
            if (c == '_') {
                upper = !out.empty();
                continue;
            }
            out += upper ? c : static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
            upper = false;
        }
        return IsValidIdentifierKey(out) ? out : "";
    }

    // the singular of a plural name, lower-first; "" when `s` does not read as a plural
    static std::string Singular(const std::string &s) {
        std::string out;
        if (s == "children" || s == "Children")
            out = "child";
        else if (s.size() > 3 && s.ends_with("ies"))
            out = s.substr(0, s.size() - 3) + "y";
        else if (s.size() > 2 && s.ends_with('s') && !s.ends_with("ss") && !s.ends_with("us") && !s.ends_with("is"))
            out = s.substr(0, s.size() - 1);
        out = LowerFirst(out);
        return IsValidIdentifierKey(out) ? out : "";
    }

    static bool IsBareIdentifier(const std::string &s) {
        if (s.empty())
            return false;
        if (!(std::isalpha(static_cast<unsigned char>(s[0])) || s[0] == '_'))
            return false;
        for (char c : s)
            if (!(std::isalnum(static_cast<unsigned char>(c)) || c == '_'))
                return false;
        return true;
    }

    // Lower-case the first letter of a back-propagated name (`BlahBlah` -> `blahBlah`). A local named
    // after a source (a field, a global) must not match that source's casing: an upper-cased source
    // (`Health`, `BlahBlah`) becomes a distinct local, so it can never shadow the field/global it was
    // named from. A name that is already lower-first is returned unchanged.
    static std::string LowerFirst(const std::string &s) {
        if (s.empty())
            return s;
        std::string out = s;
        size_t upper = 0;
        while (upper < out.size() && std::isupper(static_cast<unsigned char>(out[upper])))
            ++upper;
        // a leading acronym lowers whole (`UI`, `HRP2`), except the capital that heads the next word (`HUDFrame`)
        const size_t lowered = upper > 1 && upper < out.size() && std::islower(static_cast<unsigned char>(out[upper])) ? upper - 1 : std::max<size_t>(upper, 1);
        for (size_t i = 0; i < lowered; ++i)
            out[i] = static_cast<char>(std::tolower(static_cast<unsigned char>(out[i])));
        return out;
    }

    // Rename references within one statement subtree while respecting closure shadowing.
    static void RenameInStatement(const std::shared_ptr<Statement> &stmt, const std::string &from, const std::string &to) {
        std::unordered_map<std::string, std::string> rename;
        rename.emplace(from, to);
        std::unordered_set<std::string> shadowed;
        RenameStmt(stmt, rename, shadowed);
    }

    static void RenameInExpression(const std::shared_ptr<Expression> &expr, const std::string &from, const std::string &to) {
        std::unordered_map<std::string, std::string> rename;
        rename.emplace(from, to);
        std::unordered_set<std::string> shadowed;
        RenameExpr(expr, rename, shadowed);
    }

    // every name RenameInStatement could rewrite in `stmt`, with each nested statement (closure bodies too) handed to
    // `child`; a statement without the old name among them stays as it was
    template <class Set, class Child> static void CollectRenamableNames(const std::shared_ptr<Statement> &stmt, Set &out, Child &&child) {
        ForEachPart(stmt, [&](const auto &s) { child(s); }, [&](const auto &e) { CollectRenamableNamesExpr(e, out, child); });
    }

    template <class Set, class Child> static void CollectRenamableNamesExpr(const std::shared_ptr<Expression> &expr, Set &out, Child &child) {
        if (!expr)
            return;
        if (expr->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (const auto &id = static_cast<IdentifierExpressionNode *>(expr.get())->identifier)
                out.insert(id->name);
            return;
        }
        if (expr->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            auto *const fn = static_cast<FunctionDeclarationNode *>(expr.get());
            out.insert(fn->functionName.substr(0, fn->functionName.find_first_of(".:")));
            out.insert(fn->capturedNames.begin(), fn->capturedNames.end());
            for (const auto &[idx, arg] : fn->argumentsNames)
                if (arg)
                    CollectRenamableNamesExpr(arg->argumentName, out, child);
            child(fn->lpFunctionBody);
            return;
        }
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &sub) { CollectRenamableNamesExpr(sub, out, child); });
    }

    // Collect every identifier name appearing in a statement subtree (used for collision checks).
    template <class Set> static void CollectIdentifierNames(const std::shared_ptr<Statement> &stmt, Set &out) {
        auto collect = [&](const std::shared_ptr<Identifier> &id) {
            if (id)
                out.insert(id->name);
        };
        WalkStmt(stmt, collect);
    }

    static void CollectGlobalNames(const std::shared_ptr<Statement> &stmt, std::unordered_set<std::string> &out) {
        auto collect = [&](const std::shared_ptr<Identifier> &id) {
            if (id && id->bIsGlobal)
                out.insert(id->name);
        };
        WalkStmt(stmt, collect);
    }

    // Closures reachable from `stmt` without entering another closure; each is a scope of its own.
    static void CollectNestedFunctions(const std::shared_ptr<Statement> &stmt, std::vector<std::shared_ptr<FunctionDeclarationNode>> &out) {
        ForEachPart(stmt, [&](const auto &s) { CollectNestedFunctions(s, out); }, [&](const auto &e) { CollectNestedFunctionsExpr(e, out); });
    }

    // as above, each child block's closures taken from `memo` once collected
    static void
    CollectNestedFunctions(const std::shared_ptr<Statement> &stmt, std::vector<std::shared_ptr<FunctionDeclarationNode>> &out, ScopeMemo &memo) {
        if (!stmt)
            return;
        if (stmt->nodeKind == ASTNodeKind::ExpressionStatement || AsExpression(stmt) || stmt->nodeKind == ASTNodeKind::FunctionArgument) {
            CollectNestedFunctions(stmt, out);
            return;
        }
        const auto expression = [&](const std::shared_ptr<Expression> &e) { CollectNestedFunctionsExpr(e, out); };
        ForEachLoopBinding(stmt, expression);
        ForEachStatementExpression(stmt, expression);
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            auto found = memo.nested.find(&body);
            if (found == memo.nested.end()) {
                std::vector<std::shared_ptr<FunctionDeclarationNode>> inner;
                for (const auto &child : body)
                    CollectNestedFunctions(child, inner, memo);
                found = memo.nested.emplace(&body, std::move(inner)).first;
            }
            out.insert(out.end(), found->second.begin(), found->second.end());
        });
    }

  private:
    friend class PatternRenamer;
    // where each name is mentioned, by function: a name is free for a binding in one function unless that function, one nested
    // in it or one enclosing it mentions it
    struct NameIndex {
        static constexpr uint32_t kNone = UINT32_MAX;
        struct Scope {
            uint32_t parent, end;
            std::vector<uint32_t> starts; // per statement of the body, the first function nested at or after it
        };
        std::vector<Scope> scopes; // pre-order: the functions nested in scope i are (i, end)
        boost::unordered_flat_map<const std::vector<std::shared_ptr<Statement>> *, uint32_t> ofBody;
        boost::unordered_flat_map<std::string, std::vector<uint32_t>> mentions; // sorted scope ids

        void Build(const std::vector<std::shared_ptr<Statement>> &root) {
            Enter(root, kNone, {});
            for (auto &[name, at] : mentions) {
                std::ranges::sort(at);
                at.erase(std::unique(at.begin(), at.end()), at.end());
            }
        }

        // `statement`: the body statement binding the name, `inner` when in a block of it; a function outside the binding's
        // reach cannot see it
        bool Taken(const std::string &name, uint32_t scope, size_t statement = 0, bool inner = false) const {
            const auto found = mentions.find(name);
            if (found == mentions.end())
                return false;
            const auto &at = found->second;
            if (std::ranges::binary_search(at, scope))
                return true;
            const auto &starts = scopes[scope].starts;
            const uint32_t from = statement < starts.size() ? starts[statement] : scopes[scope].end;
            const uint32_t to = inner && statement + 1 < starts.size() ? starts[statement + 1] : scopes[scope].end;
            if (const auto first = std::ranges::lower_bound(at, from); first != at.end() && *first < to)
                return true;
            for (uint32_t up = scopes[scope].parent; up != kNone; up = scopes[up].parent)
                if (std::ranges::binary_search(at, up))
                    return true;
            return false;
        }

        void Claim(const std::string &name, uint32_t scope) {
            auto &at = mentions[name];
            if (const auto where = std::ranges::lower_bound(at, scope); where == at.end() || *where != scope)
                at.insert(where, scope);
        }

      private:
        uint32_t Enter(const std::vector<std::shared_ptr<Statement>> &body, uint32_t parent, const FunctionDeclarationNode *fn) {
            const auto scope = static_cast<uint32_t>(scopes.size());
            scopes.push_back({parent, 0, {}});
            scopes[scope].starts.reserve(body.size());
            ofBody.emplace(&body, scope);
            if (fn)
                for (const auto &[index, argument] : fn->argumentsNames)
                    if (argument)
                        Expression(argument->argumentName, scope);
            for (const auto &statement : body) {
                scopes[scope].starts.push_back(static_cast<uint32_t>(scopes.size()));
                Statement(statement, scope);
            }
            scopes[scope].end = static_cast<uint32_t>(scopes.size());
            return scope;
        }
        void Mention(const std::string &name, uint32_t scope) {
            auto &at = mentions[name];
            if (at.empty() || at.back() != scope)
                at.push_back(scope);
        }
        void Statement(const std::shared_ptr<::Statement> &statement, uint32_t scope) {
            ForEachPart(statement, [&](const auto &inner) { Statement(inner, scope); }, [&](const auto &expression) { Expression(expression, scope); });
        }
        void Expression(const std::shared_ptr<::Expression> &expression, uint32_t scope) {
            if (!expression)
                return;
            if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
                if (const auto &id = static_cast<IdentifierExpressionNode *>(expression.get())->identifier)
                    Mention(id->name, scope);
                return;
            }
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto *fn = static_cast<FunctionDeclarationNode *>(expression.get());
                Mention(fn->functionName.substr(0, fn->functionName.find_first_of(".:")), scope);
                if (fn->lpFunctionBody)
                    Enter(fn->lpFunctionBody->body, scope, fn);
                return;
            }
            if (const auto table = AsLiteral<TableLiteralNode>(expression)) {
                for (const auto &element : table->expressions)
                    if (element && element->nodeKind == ASTNodeKind::BinaryExpression && static_cast<BinaryExpressionNode *>(element.get())->op == "=")
                        Expression(static_cast<BinaryExpressionNode *>(element.get())->right, scope);
                    else
                        Expression(element, scope);
                return;
            }
            ForEachSubExpression(expression, [&](const std::shared_ptr<::Expression> &sub) { Expression(sub, scope); });
        }
    };

    struct RedeclarationSplit {
        boost::unordered_flat_set<std::string> names;
        std::unordered_map<std::string, std::string> originals;
        std::unordered_set<std::string> unsafe;
        FreeNameMemo touched;
        size_t next = 0;
        std::string Fresh() {
            std::string name;
            do
                name = "v" + std::to_string(next++);
            while (names.contains(name));
            names.insert(name);
            return name;
        }
    };
    using Renames = std::unordered_map<std::string, std::string>;

    static bool IsRegisterName(const std::string &name) {
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        return std::ranges::all_of(name.begin() + 1, name.end(), [](char c) { return c == '_' || std::isdigit(static_cast<unsigned char>(c)); });
    }

    static void SplitFunction(const std::vector<std::shared_ptr<Statement>> &body, const FunctionDeclarationNode *fn, RedeclarationSplit &split) {
        std::unordered_set<std::string> seen;
        if (fn)
            for (const auto &[index, argument] : fn->argumentsNames)
                if (const auto id = argument ? NodeCast<IdentifierExpressionNode>(argument->argumentName) : nullptr; id && id->identifier)
                    seen.insert(id->identifier->name);
        SplitBlock(body, {}, seen, split);
        if (fn && fn->lpFunctionBody->bHoldsNoFunction)
            return;
        std::vector<std::shared_ptr<FunctionDeclarationNode>> fns;
        for (const auto &statement : body)
            CollectNestedFunctions(statement, fns);
        for (const auto &inner : fns)
            if (inner->lpFunctionBody)
                SplitFunction(inner->lpFunctionBody->body, inner.get(), split);
    }

    // the names `statement` itself declares in its block
    template <class Visit> static void ForEachDeclarationTarget(const std::shared_ptr<Statement> &statement, Visit &&visit) {
        const auto target = [&](const std::shared_ptr<Expression> &expression) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(expression); id && id->identifier)
                visit(*id);
        };
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            target(declaration->identifier);
            for (const auto &extra : declaration->extraIdentifiers)
                target(extra);
        } else if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                for (const auto &ret : call->rets)
                    target(ret);
            if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                for (const auto &ret : call->rets)
                    target(ret);
        }
    }

    // renames the reads in `block` to the bindings `renames` holds, giving each redeclared register name a fresh one; returns the
    // renames in force at the block's end
    static Renames SplitBlock(const std::vector<std::shared_ptr<Statement>> &block, Renames renames, std::unordered_set<std::string> &seen, RedeclarationSplit &split) {
        static const std::unordered_set<std::string> none;
        const auto rename = [&](const Renames &in, const std::shared_ptr<Expression> &expression) {
            if (!in.empty())
                RenameExpr(expression, in, none, &split.touched);
        };
        const auto bind = [&](Renames &in, IdentifierExpressionNode &id, const std::string &original) {
            if (!IsRegisterName(original) || split.unsafe.contains(original) || seen.insert(original).second)
                return;
            auto renamed = Fission::MakeShared<Identifier>(*id.identifier);
            renamed->name = split.Fresh();
            split.originals.emplace(renamed->name, original);
            in[original] = renamed->name;
            id.identifier = std::move(renamed);
        };
        for (const auto &statement : block) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::RepeatStatement) {
                // `until` reads the body's bindings
                const auto *repeat = static_cast<RepeatStatementNode *>(statement.get());
                const Renames inner = repeat->body ? SplitBlock(repeat->body->body, renames, seen, split) : renames;
                rename(inner, repeat->condition);
                continue;
            }
            std::vector<std::pair<IdentifierExpressionNode *, std::string>> targets, loop;
            ForEachDeclarationTarget(statement, [&](IdentifierExpressionNode &id) { targets.emplace_back(&id, id.identifier->name); });
            ForEachLoopBinding(statement, [&](const std::shared_ptr<Expression> &binding) {
                if (const auto id = NodeCast<IdentifierExpressionNode>(binding); id && id->identifier)
                    loop.emplace_back(id.get(), id->identifier->name);
            });
            ForEachPart(statement, [](const auto &) {}, [&](const std::shared_ptr<Expression> &expression) { rename(renames, expression); });
            for (const auto &[id, original] : targets)
                bind(renames, *id, original);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
                Renames inner = renames;
                for (const auto &[id, original] : loop)
                    bind(inner, *id, original);
                SplitBlock(body, std::move(inner), seen, split);
            });
        }
        return renames;
    }

    static void PruneStaleRenameCommentsInScope(std::vector<std::shared_ptr<Statement>> &scope, const std::shared_ptr<FunctionDeclarationNode> &enclosingFn) {
        std::unordered_map<std::string, int> bindings;
        for (const auto &statement : scope)
            CountScopeDecls(statement, bindings);
        if (enclosingFn)
            for (const auto &[_, argument] : enclosingFn->argumentsNames)
                if (argument)
                    CountDeclName(argument->argumentName, bindings);

        static constexpr std::string_view prefix = "Fission: INFO: binding '";
        std::erase_if(scope, [&](const std::shared_ptr<Statement> &statement) {
            const auto comment = NodeCast<CommentNode>(statement);
            if (!comment || !comment->bIsInformational || !comment->comment.starts_with(prefix))
                return false;
            const auto end = comment->comment.find('\'', prefix.size());
            return end != std::string::npos && !bindings.contains(comment->comment.substr(prefix.size(), end - prefix.size()));
        });

        std::vector<std::shared_ptr<FunctionDeclarationNode>> functions;
        for (const auto &statement : scope)
            CollectNestedFunctions(statement, functions);
        for (const auto &function : functions)
            if (function->lpFunctionBody)
                PruneStaleRenameCommentsInScope(function->lpFunctionBody->body, function);
    }

    // Returns whether the scope and every function nested in it are settled.
    static bool ProcessScope(
        std::vector<std::shared_ptr<Statement>> &scope, std::vector<std::shared_ptr<Statement>> &root, std::span<const Pass> passes,
        boost::unordered_flat_set<std::string> &usedNames, bool &usedReady, const std::shared_ptr<FunctionDeclarationNode> &enclosingFn, ScopeMemo *memo,
        bool functionBody, FreeNameMemo &free, FreeNameMemo &touched, NameIndex *index
    ) {
        // only a function body: a root block may carry statements appended for this run alone
        if (functionBody && memo && memo->inert.contains(&scope))
            return true;
        for (const auto &pass : passes)
            ApplyPass(scope, root, pass.detect, usedNames, usedReady, pass.includeParams, enclosingFn, free, touched, index);
        bool settled = memo && memo->settled(scope);

        // Recurse into each nested function as its own scope.
        std::vector<std::shared_ptr<FunctionDeclarationNode>> fns;
        for (const auto &s : functionBody && enclosingFn->lpFunctionBody->bHoldsNoFunction ? std::span(scope).first(0) : std::span(scope))
            if (memo)
                CollectNestedFunctions(s, fns, *memo);
            else
                CollectNestedFunctions(s, fns);
        for (const auto &fn : fns)
            if (fn->lpFunctionBody && !ProcessScope(fn->lpFunctionBody->body, root, passes, usedNames, usedReady, fn, memo, true, free, touched, index))
                settled = false;
        if (functionBody && settled)
            memo->inert.insert(&scope);
        return settled;
    }

    static void ApplyPass(
        std::vector<std::shared_ptr<Statement>> &scope, std::vector<std::shared_ptr<Statement>> &root, const Detector &detect,
        boost::unordered_flat_set<std::string> &usedNames, bool &usedReady, bool includeParams, const std::shared_ptr<FunctionDeclarationNode> &enclosingFn,
        FreeNameMemo &free, FreeNameMemo &touched, NameIndex *index
    ) {
        auto candidates = detect(scope);
        if (!candidates.empty()) {
            if (!usedReady) { // first scope with candidates: collect every identifier name once
                if (index)
                    index->Build(root);
                else {
                    auto collect = [&](const std::shared_ptr<Identifier> &id) {
                        if (id)
                            usedNames.insert(id->name);
                    };
                    for (const auto &s : root)
                        WalkStmt(s, collect);
                }
                usedReady = true;
            }
            const uint32_t here = index ? index->ofBody.at(&scope) : 0;

            std::unordered_map<std::string, int> scopeDecls;
            for (const auto &s : scope)
                CountScopeDecls(s, scopeDecls);
            // A parameter binds its name once for this scope. Counting it lets a candidate whose autoName is
            // a parameter pass the "bound exactly once" gate; the rename below also rewrites its declaration.
            if (includeParams && enclosingFn)
                for (const auto &[idx, arg] : enclosingFn->argumentsNames)
                    if (arg)
                        if (auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName); id && id->identifier)
                            scopeDecls[id->identifier->name]++;

            // `local x = x * 10` shadows an outer x its initializer still reads; renaming would retarget that read
            std::unordered_set<std::string> selfShadowing;
            for (const auto &s : scope)
                if (const auto decl = NodeCast<VariableDeclarationNode>(s); decl && decl->value)
                    if (const auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier) {
                        bool reads = false;
                        auto check = [&](const std::shared_ptr<Identifier> &read) { reads = reads || (read && read->name == id->identifier->name); };
                        WalkExpr(decl->value, check);
                        if (reads)
                            selfShadowing.insert(id->identifier->name);
                    }
            for (const auto &s : scope)
                if (const auto statement = NodeCast<ExpressionStatementNode>(s); statement && statement->expression) {
                    std::unordered_map<std::string, int> bound;
                    CountDeclExpr(statement->expression, bound);
                    if (bound.empty())
                        continue;
                    auto check = [&](const std::shared_ptr<Identifier> &read) {
                        if (read && bound.contains(read->name))
                            selfShadowing.insert(read->name);
                    };
                    if (const auto call = NodeCast<CallExpressionNode>(statement->expression)) {
                        WalkExpr(call->callee, check);
                        for (const auto &argument : call->arguments)
                            WalkExpr(argument, check);
                    } else if (const auto method = NodeCast<NameCallExpressionNode>(statement->expression)) {
                        WalkExpr(method->calledOn, check);
                        for (const auto &argument : method->arguments)
                            WalkExpr(argument, check);
                    }
                }
            // a mention before the binding's statement reads an outer binding of the same name
            std::unordered_map<std::string, std::pair<size_t, bool>> declaredAt; // statement, and whether in a block of it
            {
                std::unordered_map<std::string, std::string> pending;
                for (const auto &[var, leaf] : candidates)
                    pending.emplace(var, var);
                if (includeParams && enclosingFn)
                    for (const auto &[idx, arg] : enclosingFn->argumentsNames)
                        if (arg)
                            if (auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName); id && id->identifier)
                                pending.erase(id->identifier->name);
                for (size_t at = 0; at < scope.size(); ++at) {
                    const auto &s = scope[at];
                    if (pending.empty())
                        break;
                    std::unordered_map<std::string, int> declared;
                    CountScopeDecls(s, declared);
                    for (const auto &[name, count] : declared)
                        if (pending.erase(name) != 0)
                            declaredAt.emplace(
                                name, std::pair{at, s->nodeKind != ASTNodeKind::ExpressionStatement && s->nodeKind != ASTNodeKind::VariableDeclaration &&
                                                        s->nodeKind != ASTNodeKind::FunctionDeclarationNode}
                            );
                    if (pending.empty())
                        continue;
                    std::unordered_set<std::string> mentioned;
                    FreeMentions(s, pending, mentioned, &free);
                    for (const auto &name : mentioned) {
                        selfShadowing.insert(name);
                        pending.erase(name);
                    }
                }
            }

            // a declaration nested in one block does not bind the same name in a sibling block or after it
            {
                std::unordered_map<std::string, std::string> keys;
                for (const auto &[var, leaf] : candidates)
                    keys.emplace(var, var);
                std::unordered_set<std::string> bound, unbound;
                if (includeParams && enclosingFn)
                    for (const auto &[idx, arg] : enclosingFn->argumentsNames)
                        if (arg)
                            if (auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName); id && id->identifier)
                                bound.insert(id->identifier->name);
                if (!keys.empty())
                    CollectUnboundMentions(scope, keys, bound, unbound, free);
                selfShadowing.insert(unbound.begin(), unbound.end());
            }

            // bindings after one name are numbered in declaration order
            if (std::unordered_set<std::string> leaves; std::ranges::any_of(candidates, [&](const auto &candidate) { return !leaves.insert(candidate.second).second; })) {
                std::unordered_map<std::string, size_t> order;
                for (const auto &s : scope)
                    OrderScopeDecls(s, order);
                std::ranges::stable_sort(candidates, {}, [&](const auto &candidate) {
                    const auto at = order.find(candidate.first);
                    return std::pair(at == order.end() ? 0 : at->second + 1, candidate.first);
                });
            }

            std::unordered_map<std::string, std::string> rename;
            for (const auto &[var, leaf] : candidates) {
                if (rename.contains(var))
                    continue;
                if (!IsValidIdentifierKey(leaf))
                    continue;
                if (IsBuiltinGlobal(leaf))
                    continue;
                if (scopeDecls[var] != 1 || selfShadowing.contains(var))
                    continue;
                const auto declared = declaredAt.find(var);
                const auto taken = [&](const std::string &name) {
                    return index ? index->Taken(name, here, declared == declaredAt.end() ? 0 : declared->second.first, declared != declaredAt.end() && declared->second.second)
                                 : usedNames.contains(name);
                };
                std::string name = leaf;
                for (int number = 2; number <= kNumberedNames && taken(name); ++number)
                    name = leaf + (std::isdigit(static_cast<unsigned char>(leaf.back())) ? "_" : "") + std::to_string(number);
                if (taken(name))
                    continue;
                rename[var] = name;
                if (index)
                    index->Claim(name, here);
                else
                    usedNames.insert(name); // claim it so later scopes don't reuse
            }
            if (!rename.empty()) {
                std::unordered_set<std::string> shadowed;
                for (const auto &s : scope)
                    RenameStmt(s, rename, shadowed, &touched);
                // a leaf is fresh in this scope and every closure under it: only a closure that had a renamed name changes
                for (auto *names : {&free, &touched})
                    std::erase_if(*names, [&](const auto &entry) {
                        return std::ranges::any_of(rename, [&](const auto &pair) { return entry.second.second.contains(pair.first); });
                    });
                // Rename the enclosing function's parameter declarations too (their body references were
                // handled by the scope walk above).
                if (includeParams && enclosingFn)
                    for (const auto &[idx, arg] : enclosingFn->argumentsNames)
                        if (arg)
                            RenameExpr(arg->argumentName, rename, shadowed);
            }
        }
    }

    // Adds to `out` each of `keys` that a statement of `block` mentions where no declaration before it, in this block or an
    // enclosing one, binds it.
    static void CollectUnboundMentions(
        const std::vector<std::shared_ptr<Statement>> &block, const std::unordered_map<std::string, std::string> &keys, std::unordered_set<std::string> &bound,
        std::unordered_set<std::string> &out, FreeNameMemo &free
    ) {
        // `bound` is shared down the walk; each level undoes the names it added
        std::vector<std::string> boundHere;
        std::unordered_map<std::string, int> declared;
        std::unordered_set<std::string> hits;
        const auto bind = [&](const std::string &name, std::vector<std::string> &undo) {
            if (keys.contains(name) && bound.insert(name).second)
                undo.push_back(name);
        };
        for (const auto &s : block) {
            if (out.size() >= keys.size())
                break;
            if (!s)
                continue;
            if (!declared.empty())
                declared.clear();
            if (s->nodeKind == ASTNodeKind::VariableDeclaration || s->nodeKind == ASTNodeKind::ExpressionStatement ||
                s->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                CountScopeDecls(s, declared);
            const auto open = [&](const std::string &name) { return !bound.contains(name) && !out.contains(name) && !declared.contains(name); };
            bool hasBlocks = false;
            ForEachChildBlock(s, [&](const std::vector<std::shared_ptr<Statement>> &) { hasBlocks = true; });
            if (std::ranges::any_of(keys, [&](const auto &key) { return open(key.first); })) {
                if (!hits.empty())
                    hits.clear();
                if (!hasBlocks)
                    FreeMentions(s, keys, hits, &free);
                else
                    ForEachStatementExpression(s, [&](const std::shared_ptr<Expression> &e) {
                        if (e)
                            FreeMentions(Fission::MakeShared<ExpressionStatementNode>(e), keys, hits, &free);
                    });
                for (const auto &name : hits)
                    if (open(name))
                        out.insert(name);
            }
            if (hasBlocks) {
                std::vector<std::string> loopBound;
                ForEachLoopBinding(s, [&](const std::shared_ptr<Expression> &binding) {
                    if (const auto id = NodeCast<IdentifierExpressionNode>(binding); id && id->identifier)
                        bind(id->identifier->name, loopBound);
                });
                ForEachChildBlock(s, [&](const std::vector<std::shared_ptr<Statement>> &body) { CollectUnboundMentions(body, keys, bound, out, free); });
                for (const auto &name : loopBound)
                    bound.erase(name);
            }
            for (const auto &[name, count] : declared)
                bind(name, boundHere);
        }
        for (const auto &name : boundHere)
            bound.erase(name);
    }

    // every name a closure's body reads that neither its parameters nor its body's declarations bind, closures inside included:
    // FreeMentions over a closure is its keys among these

    static const std::unordered_set<std::string> &FreeNames(const std::shared_ptr<FunctionDeclarationNode> &fn, FreeNameMemo &free) {
        if (const auto found = free.find(fn.get()); found != free.end())
            return found->second.second;
        std::unordered_set<std::string> names;
        std::function<void(const std::shared_ptr<Expression> &)> expression;
        std::function<void(const std::shared_ptr<Statement> &)> statement = [&](const std::shared_ptr<Statement> &s) { ForEachPart(s, statement, expression); };
        expression = [&](const std::shared_ptr<Expression> &e) {
            if (!e)
                return;
            if (e->nodeKind == ASTNodeKind::IdentifierExpression) {
                if (auto *const id = static_cast<IdentifierExpressionNode *>(e.get()); id->identifier)
                    names.insert(id->identifier->name);
                return;
            }
            if (e->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto &inner = FreeNames(std::static_pointer_cast<FunctionDeclarationNode>(e), free);
                names.insert(inner.begin(), inner.end());
                return;
            }
            ForEachSubExpression(e, expression);
        };
        statement(fn->lpFunctionBody);
        for (const auto &[idx, arg] : fn->argumentsNames)
            if (arg)
                if (auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName); id && id->identifier)
                    names.erase(id->identifier->name);
        std::unordered_map<std::string, int> bodyDecls;
        CountScopeDecls(fn->lpFunctionBody, bodyDecls);
        for (const auto &[name, _] : bodyDecls)
            names.erase(name);
        return free.try_emplace(fn.get(), fn, std::move(names)).first->second.second;
    }

    // Adds each of `keys` the statement reads where no closure on the way down rebinds it; one walk for every key.
    static void FreeMentions(
        const std::shared_ptr<Statement> &stmt, const std::unordered_map<std::string, std::string> &keys, std::unordered_set<std::string> &found,
        FreeNameMemo *free = nullptr
    ) {
        std::function<void(const std::shared_ptr<Expression> &)> expression;
        std::function<void(const std::shared_ptr<Statement> &)> statement = [&](const std::shared_ptr<Statement> &s) { ForEachPart(s, statement, expression); };
        expression = [&](const std::shared_ptr<Expression> &e) {
            if (!e)
                return;
            if (e->nodeKind == ASTNodeKind::IdentifierExpression) {
                if (auto *const id = static_cast<IdentifierExpressionNode *>(e.get()); id->identifier && keys.contains(id->identifier->name))
                    found.insert(id->identifier->name);
                return;
            }
            if (e->nodeKind == ASTNodeKind::FunctionDeclarationNode && free) {
                const auto &names = FreeNames(std::static_pointer_cast<FunctionDeclarationNode>(e), *free);
                if (names.size() < keys.size()) {
                    for (const auto &name : names)
                        if (keys.contains(name))
                            found.insert(name);
                    return;
                }
                for (const auto &[key, _] : keys)
                    if (names.contains(key))
                        found.insert(key);
                return;
            }
            if (e->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(e);
                const auto bound = FunctionBoundKeys(fn, keys);
                if (bound.empty()) {
                    statement(fn->lpFunctionBody);
                    return;
                }
                auto inner = keys;
                for (const auto &name : bound)
                    inner.erase(name);
                if (!inner.empty())
                    FreeMentions(fn->lpFunctionBody, inner, found);
                return;
            }
            ForEachSubExpression(e, expression);
        };
        statement(stmt);
    }

    // A read of `name` not bound by a closure on the way down.
    static bool MentionsFree(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        bool found = false;
        const std::unordered_map<std::string, std::string> key{{name, name}};
        std::function<void(const std::shared_ptr<Expression> &)> expression;
        std::function<void(const std::shared_ptr<Statement> &)> statement = [&](const std::shared_ptr<Statement> &s) {
            if (!found)
                ForEachPart(s, statement, expression);
        };
        expression = [&](const std::shared_ptr<Expression> &e) {
            if (found || !e)
                return;
            if (e->nodeKind == ASTNodeKind::IdentifierExpression) {
                auto *const id = static_cast<IdentifierExpressionNode *>(e.get());
                found = id->identifier && id->identifier->name == name;
                return;
            }
            if (e->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(e);
                if (FunctionBoundKeys(fn, key).empty())
                    statement(fn->lpFunctionBody);
                return;
            }
            ForEachSubExpression(e, expression);
        };
        statement(stmt);
        return found;
    }

    template <typename Visit> static void ForEachLoopBinding(const std::shared_ptr<Statement> &stmt, Visit &&visit) {
        if (stmt->nodeKind == ASTNodeKind::ForNumeric)
            visit(static_cast<ForNumericNode *>(stmt.get())->loopVariable);
        else if (stmt->nodeKind == ASTNodeKind::ForGeneral)
            for (const auto &lv : static_cast<ForGeneralNode *>(stmt.get())->loopVariables)
                visit(lv);
    }

    // Visits every expression `stmt` owns, loop bindings included, then each statement nested in its blocks.
    template <class OnStatement, class OnExpression>
    static void ForEachPart(const std::shared_ptr<Statement> &stmt, OnStatement &&onStatement, OnExpression &&onExpression) {
        if (!stmt)
            return;
        if (stmt->nodeKind == ASTNodeKind::ExpressionStatement) {
            auto *const es = static_cast<ExpressionStatementNode *>(stmt.get());
            onExpression(es->expression);
            return;
        }
        if (auto e = AsExpression(stmt)) {
            onExpression(e);
            return;
        }
        if (stmt->nodeKind == ASTNodeKind::FunctionArgument) {
            auto *const fa = static_cast<FunctionArgumentExpression *>(stmt.get());
            onExpression(fa->argumentName);
            return;
        }
        ForEachLoopBinding(stmt, onExpression);
        ForEachStatementExpression(stmt, onExpression);
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &s : body)
                onStatement(s);
        });
    }

    static void CollectNestedFunctionsExpr(const std::shared_ptr<Expression> &expr, std::vector<std::shared_ptr<FunctionDeclarationNode>> &out) {
        if (expr && expr->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            out.push_back(std::static_pointer_cast<FunctionDeclarationNode>(expr)); // a new scope; do NOT descend (recursion handles it)
        else if (expr)
            ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { CollectNestedFunctionsExpr(child, out); });
    }

    static constexpr int kNumberedNames = 64;

    // numbers what a scope's statements declare, blocks inside included, in source order
    static void OrderScopeDecls(const std::shared_ptr<Statement> &stmt, std::unordered_map<std::string, size_t> &order) {
        if (!stmt)
            return;
        const auto number = [&](const std::shared_ptr<Expression> &binding) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(binding); id && id->identifier)
                order.try_emplace(id->identifier->name, order.size());
        };
        ForEachDeclarationTarget(stmt, [&](const IdentifierExpressionNode &id) { order.try_emplace(id.identifier->name, order.size()); });
        ForEachLoopBinding(stmt, number);
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                OrderScopeDecls(inner, order);
        });
    }

    static void CountScopeDecls(const std::shared_ptr<Statement> &stmt, std::unordered_map<std::string, int> &out) {
        if (!stmt)
            return;
        if (stmt->nodeKind == ASTNodeKind::ExpressionStatement) {
            auto *const es = static_cast<ExpressionStatementNode *>(stmt.get());
            CountDeclExpr(es->expression, out);
            return;
        }
        if (stmt->nodeKind == ASTNodeKind::VariableDeclaration) {
            auto *const decl = static_cast<VariableDeclarationNode *>(stmt.get());
            CountDeclName(decl->identifier, out);
            return;
        }
        if (stmt->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            auto *const fn = static_cast<FunctionDeclarationNode *>(stmt.get());
            if (fn->bIsLocalDeclaration && IsBareIdentifier(fn->functionName))
                out[fn->functionName]++;
            return; // do NOT descend into the function body
        }
        ForEachLoopBinding(stmt, [&](const std::shared_ptr<Expression> &binding) { CountDeclName(binding, out); });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &s : body)
                CountScopeDecls(s, out);
        });
    }

    static void CountDeclExpr(const std::shared_ptr<Expression> &expr, std::unordered_map<std::string, int> &out) {
        if (!expr)
            return;
        if (expr->nodeKind == ASTNodeKind::CallExpression) {
            auto *const call = static_cast<CallExpressionNode *>(expr.get());
            if (!call->bIsLocalDeclaration)
                return;
            for (const auto &r : call->rets)
                CountDeclName(r, out);
        } else if (expr->nodeKind == ASTNodeKind::MethodCallExpression) {
            auto *const nc = static_cast<NameCallExpressionNode *>(expr.get());
            if (!nc->bIsLocalDeclaration)
                return;
            for (const auto &r : nc->rets)
                CountDeclName(r, out);
        }
    }

    static void CountDeclName(const std::shared_ptr<Expression> &e, std::unordered_map<std::string, int> &out) {
        if (e && e->nodeKind == ASTNodeKind::IdentifierExpression) {
            auto *const id = static_cast<IdentifierExpressionNode *>(e.get());
            if (id->identifier)
                out[id->identifier->name]++;
        }
    }

    static std::unordered_set<std::string>
    FunctionBoundKeys(const std::shared_ptr<FunctionDeclarationNode> &fn, const std::unordered_map<std::string, std::string> &keys) {
        std::unordered_set<std::string> bound;
        for (const auto &[idx, arg] : fn->argumentsNames) {
            if (!arg)
                continue;
            if (auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName); id && id->identifier)
                if (keys.contains(id->identifier->name))
                    bound.insert(id->identifier->name);
        }
        std::unordered_map<std::string, int> bodyDecls;
        CountScopeDecls(fn->lpFunctionBody, bodyDecls);
        for (const auto &[name, n] : bodyDecls)
            if (keys.contains(name))
                bound.insert(name);
        return bound;
    }

    // `touched`: per closure, the names a rename from outside it can rewrite, so one that holds none of the renamed names is passed by
    static void RenameStmt(
        const std::shared_ptr<Statement> &stmt, const std::unordered_map<std::string, std::string> &rename, const std::unordered_set<std::string> &shadowed,
        FreeNameMemo *touched = nullptr
    ) {
        ForEachPart(stmt, [&](const auto &s) { RenameStmt(s, rename, shadowed, touched); }, [&](const auto &e) { RenameExpr(e, rename, shadowed, touched); });
    }

    // what RenameExpr can rewrite inside `fn` when renaming from outside it: its names but those its parameters and locals bind
    static const std::unordered_set<std::string> &Touched(const std::shared_ptr<FunctionDeclarationNode> &fn, FreeNameMemo &memo) {
        if (const auto found = memo.find(fn.get()); found != memo.end())
            return found->second.second;
        std::unordered_set<std::string> names(fn->capturedNames.begin(), fn->capturedNames.end());
        std::function<void(const std::shared_ptr<Expression> &)> expression;
        std::function<void(const std::shared_ptr<Statement> &)> statement = [&](const std::shared_ptr<Statement> &s) { ForEachPart(s, statement, expression); };
        expression = [&](const std::shared_ptr<Expression> &e) {
            if (!e)
                return;
            if (e->nodeKind == ASTNodeKind::IdentifierExpression) {
                if (auto *const id = static_cast<IdentifierExpressionNode *>(e.get()); id->identifier)
                    names.insert(id->identifier->name);
                return;
            }
            if (e->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto inner = std::static_pointer_cast<FunctionDeclarationNode>(e);
                names.insert(inner->functionName.substr(0, inner->functionName.find_first_of(".:")));
                const auto &reached = Touched(inner, memo);
                names.insert(reached.begin(), reached.end());
                return;
            }
            ForEachSubExpression(e, expression);
        };
        statement(fn->lpFunctionBody);
        for (const auto &[idx, arg] : fn->argumentsNames)
            if (arg)
                if (auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName); id && id->identifier)
                    names.erase(id->identifier->name);
        std::unordered_map<std::string, int> bodyDecls;
        CountScopeDecls(fn->lpFunctionBody, bodyDecls);
        for (const auto &[name, _] : bodyDecls)
            names.erase(name);
        return memo.try_emplace(fn.get(), fn, std::move(names)).first->second.second;
    }

    static void RenameExpr(
        const std::shared_ptr<Expression> &expr, const std::unordered_map<std::string, std::string> &rename, const std::unordered_set<std::string> &shadowed,
        FreeNameMemo *touched = nullptr
    ) {
        if (!expr)
            return;
        if (expr->nodeKind == ASTNodeKind::IdentifierExpression) {
            auto *const id = static_cast<IdentifierExpressionNode *>(expr.get());
            if (id->identifier && !shadowed.contains(id->identifier->name)) {
                auto it = rename.find(id->identifier->name);
                if (it != rename.end()) {
                    // the lifter shares one Identifier between same-named bindings in sibling scopes
                    auto renamed = Fission::MakeShared<Identifier>(*id->identifier);
                    const auto &old = renamed->name;
                    renamed->bSynthetic = renamed->bSynthetic || (old.size() > 1 && old[0] == 'v' && std::isdigit(static_cast<unsigned char>(old[1])));
                    renamed->name = it->second;
                    id->identifier = std::move(renamed);
                }
            }
            return;
        }
        if (expr->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(expr);
            const size_t separator = fn->functionName.find_first_of(".:");
            const std::string receiver = fn->functionName.substr(0, separator);
            if (!shadowed.contains(receiver)) {
                auto it = rename.find(receiver);
                if (it != rename.end())
                    fn->functionName.replace(0, receiver.size(), it->second);
            }
            if (touched && std::ranges::none_of(rename, [&, &reached = Touched(fn, *touched)](const auto &pair) { return reached.contains(pair.first); }))
                return;
            const std::unordered_set<std::string> bound = FunctionBoundKeys(fn, rename);
            const std::unordered_set<std::string> *use = &shadowed;
            std::unordered_set<std::string> merged;
            if (!bound.empty()) {
                merged = shadowed;
                merged.insert(bound.begin(), bound.end());
                use = &merged;
            }
            std::unordered_set<std::string> renamedCaptures;
            for (const auto &name : fn->capturedNames) {
                const auto replacement = rename.find(name);
                renamedCaptures.insert(replacement != rename.end() && !use->contains(name) ? replacement->second : name);
            }
            fn->capturedNames = std::move(renamedCaptures);
            for (const auto &[idx, arg] : fn->argumentsNames)
                if (arg)
                    RenameExpr(arg->argumentName, rename, *use, touched);
            RenameStmt(fn->lpFunctionBody, rename, *use, touched);
            return;
        }
        if (expr->nodeKind == ASTNodeKind::LiteralValue) {
            auto *const literal = static_cast<LiteralNode *>(expr.get());
            if (literal->bIsTableLiteral) {
                // A constructor field's key is a literal name (`{y = 2}`), not a reference to a binding
                // named `y`; renaming a local must never rewrite it. Only a computed key
                // (`{[k] = 2}`, a TableBinaryExpression) holds a real expression. A plain element that
                // happens to be a binary expression (`{a .. b}`) is not a field and is renamed whole.
                auto *const table = static_cast<TableLiteralNode *>(expr.get());
                for (const auto &element : table->expressions) {
                    if (element && element->nodeKind == ASTNodeKind::BinaryExpression && static_cast<BinaryExpressionNode *>(element.get())->op == "=") {
                        auto *const field = static_cast<BinaryExpressionNode *>(element.get());
                        RenameExpr(field->right, rename, shadowed, touched);
                        continue;
                    }
                    RenameExpr(element, rename, shadowed, touched);
                }
                return;
            }
        }
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { RenameExpr(child, rename, shadowed, touched); });
    }

    template <class F> static void WalkStmt(const std::shared_ptr<Statement> &stmt, F &f) {
        ForEachPart(stmt, [&](const auto &s) { WalkStmt(s, f); }, [&](const auto &e) { WalkExpr(e, f); });
    }

    template <class F> static void WalkExpr(const std::shared_ptr<Expression> &expr, F &f) {
        if (!expr)
            return;
        if (expr->nodeKind == ASTNodeKind::IdentifierExpression) {
            auto *const id = static_cast<IdentifierExpressionNode *>(expr.get());
            f(id->identifier);
            return;
        }
        if (expr->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            auto *const fn = static_cast<FunctionDeclarationNode *>(expr.get());
            for (const auto &[idx, arg] : fn->argumentsNames)
                if (arg)
                    WalkExpr(arg->argumentName, f);
            WalkStmt(fn->lpFunctionBody, f);
            return;
        }
        // a constructor field's key names a field, not a binding (see RenameExpr)
        if (const auto table = AsLiteral<TableLiteralNode>(expr)) {
            for (const auto &element : table->expressions)
                if (element && element->nodeKind == ASTNodeKind::BinaryExpression && static_cast<BinaryExpressionNode *>(element.get())->op == "=")
                    WalkExpr(static_cast<BinaryExpressionNode *>(element.get())->right, f);
                else
                    WalkExpr(element, f);
            return;
        }
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { WalkExpr(child, f); });
    }

    static bool IsValidIdentifierKey(const std::string &s) {
        if (!IsBareIdentifier(s))
            return false;
        static const std::unordered_set<std::string> kw = {"and",   "break", "do",  "else", "elseif", "end",    "false", "for",  "function", "if",   "in",
                                                           "local", "nil",   "not", "or",   "repeat", "return", "then",  "true", "until",    "while"};
        return !kw.contains(s);
    }

    // Renaming a local to one of these would shadow a built-in, so it is always
    // refused -- even a getter-derived name that would read nicely (a module
    // named `GetStats` keeps its auto-name rather than shadowing the `stats`
    // global). Covers the Luau base library + standard library tables, plus the
    // Roblox runtime globals and datatype constructors a ModuleScript relies on.
    static bool IsBuiltinGlobal(const std::string &s) {
        static const std::unordered_set<std::string> globals = {
            // Luau base library
            "_G", "_VERSION", "assert", "collectgarbage", "error", "gcinfo", "getfenv", "getmetatable", "ipairs", "loadstring", "newproxy", "next", "pairs",
            "pcall", "print", "rawequal", "rawget", "rawlen", "rawset", "require", "select", "setfenv", "setmetatable", "tonumber", "tostring", "type",
            "typeof", "unpack", "xpcall",
            // Luau standard library tables
            "bit32", "buffer", "coroutine", "debug", "math", "os", "string", "table", "task", "utf8", "vector",
            // Roblox runtime globals (incl. deprecated/function globals)
            "game", "workspace", "script", "shared", "plugin", "Enum", "delay", "spawn", "tick", "time", "wait", "warn", "settings", "stats", "version",
            "elapsedTime", "UserSettings", "PluginManager", "DebuggerManager", "random", "ypcall", "printidentity",
            // Roblox datatype constructors
            "Instance", "Vector3", "Vector3int16", "Vector2", "Vector2int16", "CFrame", "Color3", "ColorSequence", "ColorSequenceKeypoint", "BrickColor",
            "UDim", "UDim2", "Ray", "Rect", "Region3", "Region3int16", "TweenInfo", "NumberRange", "NumberSequence", "NumberSequenceKeypoint",
            "PhysicalProperties", "Faces", "Axes", "DateTime", "Random", "Font", "OverlapParams", "RaycastParams", "PathWaypoint", "Content"
        };
        return globals.contains(s);
    }
};
