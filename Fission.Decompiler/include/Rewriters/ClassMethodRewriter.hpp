// Rewrites class and module field closures as method declarations when ownership is unambiguous.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <cctype>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ClassMethodRewriter : public ASTRewriter {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements)
            CollectMethodCalls(statement);
        ASTRewriter::Run(statements);
    }

  private:
    // `table:key` pairs some call site invokes with `:`; `function T:m` and `function T.m(self)` compile alike, so the call sites pick the sugar
    std::unordered_set<std::string> m_methodCalls;

    void CollectMethodCallsIn(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto call = NodeCast<NameCallExpressionNode>(expression))
            if (const auto receiver = NodeCast<IdentifierExpressionNode>(call->calledOn); receiver && receiver->identifier)
                if (const auto id = NodeCast<IdentifierExpressionNode>(call->callWhat); id && id->identifier)
                    m_methodCalls.insert(receiver->identifier->name + ":" + id->identifier->name);
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody)
            for (const auto &statement : function->lpFunctionBody->body)
                CollectMethodCalls(statement);
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectMethodCallsIn(child); });
    }

    void CollectMethodCalls(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        if (const auto expression = AsExpression(statement))
            CollectMethodCallsIn(expression);
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectMethodCallsIn(expression); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &nested : body)
                CollectMethodCalls(nested);
        });
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        std::unordered_set<std::string> classes;
        std::unordered_set<std::string> moduleTables;
        for (const auto &stmt : stmts) {
            CollectClassesFromStatement(stmt, classes);
            CollectModuleTableFromStatement(stmt, moduleTables);
        }

        // Single forward sweep. For each statement, optionally take the
        // closure from its RHS (literal) or from a prior statement in the
        // same block (named decl / register assignment) and rewrite the
        // current statement into a method declaration. Tombstoned statements
        // are nulled out and filtered at the end.
        std::vector<bool> removed(stmts.size(), false);
        std::optional<std::vector<size_t>> bindingSites;
        const auto findSource = [&](size_t before, const std::string &name) {
            if (!bindingSites) {
                bindingSites.emplace();
                for (size_t j = 0; j < stmts.size(); ++j)
                    if (stmts[j] && (stmts[j]->nodeKind == ASTNodeKind::FunctionDeclarationNode || stmts[j]->nodeKind == ASTNodeKind::VariableDeclaration ||
                                     stmts[j]->nodeKind == ASTNodeKind::AssignmentStatement || stmts[j]->nodeKind == ASTNodeKind::CompoundAssignment))
                        bindingSites->push_back(j);
            }
            return FindClosureSource(stmts, removed, *bindingSites, before, name);
        };
        const auto receivers = InstanceMethods(stmts, classes, moduleTables, findSource);
        // name -> statements mentioning it: a superset of those that can stop a read scan
        std::unordered_map<std::string, std::vector<size_t>> mentionIndex;
        bool mentionIndexBuilt = false;
        for (size_t i = 0; i < stmts.size(); ++i) {
            if (removed[i])
                continue;
            auto asn =
                stmts[i] && stmts[i]->nodeKind == ASTNodeKind::AssignmentStatement ? std::static_pointer_cast<AssignmentStatementNode>(stmts[i]) : nullptr;
            if (!asn)
                continue;
            auto mem = asn->left && asn->left->nodeKind == ASTNodeKind::MemberExpression ? std::static_pointer_cast<MemberExpressionNode>(asn->left) : nullptr;
            if (!mem || !mem->table || !mem->key)
                continue;
            auto tblId = mem->table->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(mem->table) : nullptr;
            if (!tblId || !tblId->identifier)
                continue;
            const bool isClass = classes.contains(tblId->identifier->name);
            const bool isModule = moduleTables.contains(tblId->identifier->name);
            auto keyStr = AsLiteral<StringLiteralNode>(mem->key);
            if (!keyStr)
                continue;
            // only `function T.key` names its prototype `key`
            const auto named = NodeCast<FunctionDeclarationNode>(asn->right);
            if (!isClass && !isModule && (!named || named->bAnonymousInSource || named->functionName != keyStr->value))
                continue;
            // a metamethod keeps dot syntax, and only where its prototype carries the key's name
            const bool metamethod = keyStr->value.size() >= 2 && keyStr->value[0] == '_' && keyStr->value[1] == '_';
            if (metamethod && (!named || named->bAnonymousInSource || named->functionName != keyStr->value))
                continue;
            // both `function T.key` and `function T:key` print the key bare
            if (!IsValidIdentifierKey(keyStr->value))
                continue;

            std::shared_ptr<FunctionDeclarationNode> fn;
            std::optional<size_t> sourceIndex;
            std::string sourceName;

            if (auto direct = asn->right && asn->right->nodeKind == ASTNodeKind::FunctionDeclarationNode
                                  ? std::static_pointer_cast<FunctionDeclarationNode>(asn->right)
                                  : nullptr) {
                fn = direct;
            } else if (auto rhsId = NodeCast<IdentifierExpressionNode>(asn->right); rhsId && rhsId->identifier) {
                sourceName = rhsId->identifier->name;
                if (!mentionIndexBuilt) {
                    mentionIndexBuilt = true;
                    for (size_t j = 0; j < stmts.size(); ++j)
                        IndexStatementMentions(mentionIndex, j, stmts[j]);
                }
                auto found = findSource(i, sourceName);
                if (!found.has_value())
                    continue;
                sourceIndex = found->first;
                fn = found->second;
                // A closure that reaches itself through the local's name needs that binding: splicing
                // the declaration away would turn the recursive call into a global lookup.
                if (fn && fn->capturedNames.contains(sourceName))
                    continue;
                // Bail out if the same identifier is read again after this
                // assignment; we can't safely splice the only definition.
                if (IsIdentifierReadAfter(stmts, removed, mentionIndex, i, sourceName))
                    continue;
                // Also bail if anything between the closure declaration and this
                // assignment reads the identifier (e.g. an earlier closure that
                // captures it) -- splicing the decl away would leave it unbound.
                if (IsIdentifierReadBetween(stmts, removed, mentionIndex, *sourceIndex, i, sourceName))
                    continue;
                // An earlier closure that reads the name runs after the splice and would see the unassigned local.
                if (IsIdentifierReadBefore(stmts, removed, *sourceIndex, sourceName))
                    continue;
            } else {
                continue;
            }

            if (!fn || !fn->lpFunctionBody || fn->bAnonymousInSource)
                continue;

            // A class-table field is always a method (`function T:m`). A module-table field is a method
            // only when its first parameter is used as a receiver (`p.field` / `p:m()` / `p[k]`); then it
            // also becomes a colon method with `self`. A free function (first param used otherwise) stays
            // dot syntax with its parameters intact. The `:`/`.` definition style is pure sugar, so the
            // conversion is semantically identical and recompilable regardless of call sites.
            bool useColon = false;
            if ((isClass || isModule) && !metamethod && fn->argumentCount >= 1) {
                std::string firstArgName = ExtractArgName(fn->argumentsNames, 0);
                // A shared/hoisted declaration can be built before the receiver register is named
                // `self`, so the body reads `self` while the parameter keeps its generated name.
                // When that parameter is unused in the body, it is the receiver: treat it as
                // `self` so the colon conversion binds the body's reference.
                if (!firstArgName.empty() && firstArgName != "self" && !NameBoundElsewhere(fn, "self", true) && !ReadsOuterSelf(fn) &&
                    BlockReadsIdentifier(fn->lpFunctionBody, "self") && !BlockReadsIdentifier(fn->lpFunctionBody, firstArgName))
                    firstArgName = "self";
                // on a class table an unread first parameter is a receiver the method ignores
                const bool ignoredReceiver = isClass && !BlockReadsIdentifier(fn->lpFunctionBody, firstArgName);
                const bool receiver = firstArgName == "self" || receivers.contains(fn.get()) ||
                                      (m_methodCalls.contains(tblId->identifier->name + ":" + keyStr->value) &&
                                       (ignoredReceiver || FirstParamIsReceiver(fn->lpFunctionBody, firstArgName)));
                if (!firstArgName.empty() && receiver && ColonConversionIsSafe(fn, firstArgName))
                    useColon = true;
            }

            if (useColon) {
                // colon method: needs a first param to become `self`.
                if (fn->argumentCount < 1)
                    continue;
                const std::string firstArgName = ExtractArgName(fn->argumentsNames, 0);
                if (firstArgName.empty())
                    continue;
                RenameIdentifiersInBlock(fn->lpFunctionBody, firstArgName, "self");

                std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> shifted;
                for (int32_t k = 1; k < fn->argumentCount; ++k) {
                    auto it = fn->argumentsNames.find(k);
                    if (it != fn->argumentsNames.end())
                        shifted[k - 1] = it->second;
                }
                if (fn->bIsVarArg) {
                    auto vit = fn->argumentsNames.find(fn->argumentCount);
                    if (vit != fn->argumentsNames.end())
                        shifted[fn->argumentCount - 1] = vit->second;
                }
                fn->argumentsNames = std::move(shifted);
                fn->argumentCount -= 1;
                fn->functionName = tblId->identifier->name + ":" + keyStr->value;
            } else {
                // module table: dot declaration, params untouched.
                fn->functionName = tblId->identifier->name + "." + keyStr->value;
            }
            fn->bIsLocalDeclaration = false;
            fn->bAnonymousInline = false;

            stmts[i] = fn;
            if (mentionIndexBuilt)
                IndexStatementMentions(mentionIndex, i, fn);
            if (sourceIndex.has_value())
                removed[*sourceIndex] = true;
        }

        // Compact tombstoned slots.
        std::vector<std::shared_ptr<Statement>> filtered;
        filtered.reserve(stmts.size());
        for (size_t i = 0; i < stmts.size(); ++i)
            if (!removed[i])
                filtered.push_back(std::move(stmts[i]));
        stmts = std::move(filtered);
    }

  private:
    // how one function body uses names as tables
    struct TableUse {
        std::unordered_map<std::string, std::unordered_set<std::string>> read, written, called; // by table name, the keys
        std::vector<std::pair<std::shared_ptr<Expression>, std::string>> instances;             // setmetatable(value, name)
    };

    static std::string NameOf(const std::shared_ptr<Expression> &expression) {
        const auto id = NodeCast<IdentifierExpressionNode>(expression);
        return id && id->identifier ? id->identifier->name : std::string{};
    }

    static std::optional<std::pair<std::string, std::string>> NamedField(const std::shared_ptr<Expression> &expression) {
        const auto member = NodeCast<MemberExpressionNode>(expression);
        const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        std::string table = key ? NameOf(member->table) : std::string{};
        if (table.empty())
            return std::nullopt;
        return std::pair(std::move(table), key->value);
    }

    static void AddFields(const std::shared_ptr<Expression> &value, std::unordered_set<std::string> &keys) {
        if (const auto table = AsLiteral<TableLiteralNode>(value))
            for (const auto &element : table->expressions)
                if (const auto field = NodeCast<BinaryExpressionNode>(element); field && field->op == "=")
                    if (const std::string key = NameOf(field->left); !key.empty())
                        keys.insert(key);
    }

    static void CollectTableUse(const std::shared_ptr<Expression> &expression, TableUse &use) {
        if (!expression)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                for (const auto &statement : function->lpFunctionBody->body)
                    CollectTableUse(statement, use);
            return;
        }
        if (const auto field = NamedField(expression))
            use.read[field->first].insert(field->second);
        if (const auto call = NodeCast<NameCallExpressionNode>(expression))
            if (const std::string table = NameOf(call->calledOn), key = NameOf(call->callWhat); !table.empty() && !key.empty())
                use.called[table].insert(key);
        if (const auto call = NodeCast<CallExpressionNode>(expression); call && call->arguments.size() == 2 && NameOf(call->callee) == "setmetatable")
            if (const std::string metatable = NameOf(call->arguments[1]); !metatable.empty()) {
                use.instances.emplace_back(call->arguments[0], metatable);
                for (const auto &result : call->rets)
                    use.instances.emplace_back(result, metatable);
            }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectTableUse(child, use); });
    }

    static void CollectTableUse(const std::shared_ptr<Statement> &statement, TableUse &use) {
        if (!statement)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            CollectTableUse(std::static_pointer_cast<Expression>(function), use);
            return;
        }
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (const std::string name = NameOf(declaration->identifier); !name.empty()) {
                AddFields(declaration->value, use.written[name]);
                NoteInstance(declaration->value, declaration->identifier, use);
            }
        } else if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            if (const auto field = NamedField(assignment->left))
                use.written[field->first].insert(field->second);
            else
                NoteInstance(assignment->right, assignment->left, use);
        }
        ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectTableUse(expression, use); });
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                CollectTableUse(child, use);
        });
    }

    static void NoteInstance(const std::shared_ptr<Expression> &value, const std::shared_ptr<Expression> &target, TableUse &use) {
        if (const auto call = NodeCast<CallExpressionNode>(value); call && call->arguments.size() == 2 && NameOf(call->callee) == "setmetatable")
            if (const std::string metatable = NameOf(call->arguments[1]); !metatable.empty())
                use.instances.emplace_back(target, metatable);
    }

    // the functions stored on a class or module table whose first parameter is an instance of it: they touch a key only its
    // instances have (a field its constructors or other methods set, or one of its functions)
    template <typename FindSource>
    static std::unordered_set<const FunctionDeclarationNode *> InstanceMethods(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::unordered_set<std::string> &classes, const std::unordered_set<std::string> &moduleTables,
        FindSource &&findSource
    ) {
        struct Method {
            std::shared_ptr<FunctionDeclarationNode> function;
            std::string table, key, receiver;
            TableUse use;
            bool constructs = false, isMethod = false;
        };
        std::vector<Method> methods;
        for (size_t index = 0; index < stmts.size(); ++index) {
            const auto assignment = NodeCast<AssignmentStatementNode>(stmts[index]);
            const auto field = assignment ? NamedField(assignment->left) : std::nullopt;
            if (!field || (!classes.contains(field->first) && !moduleTables.contains(field->first)))
                continue;
            auto function = NodeCast<FunctionDeclarationNode>(assignment->right);
            if (const std::string name = NameOf(assignment->right); !function && !name.empty())
                if (const auto found = findSource(index, name))
                    function = found->second;
            if (function && function->lpFunctionBody)
                methods.push_back({function, field->first, field->second, function->argumentCount > 0 ? ExtractArgName(function->argumentsNames, 0) : std::string{}, {}});
        }
        std::unordered_set<const FunctionDeclarationNode *> found;
        if (methods.empty())
            return found;
        std::unordered_map<std::string, std::unordered_set<std::string>> functions, fields;
        for (auto &method : methods) {
            functions[method.table].insert(method.key);
            for (const auto &statement : method.function->lpFunctionBody->body)
                CollectTableUse(statement, method.use);
            for (const auto &[instance, metatable] : method.use.instances) {
                method.constructs = method.constructs || metatable == method.table;
                auto &keys = fields[metatable];
                AddFields(instance, keys);
                if (const auto written = method.use.written.find(NameOf(instance)); written != method.use.written.end())
                    keys.insert(written->second.begin(), written->second.end());
            }
        }
        const auto touches = [](const auto &uses, const std::string &receiver, const std::unordered_set<std::string> &keys) {
            const auto of = uses.find(receiver);
            return of != uses.end() && std::ranges::any_of(of->second, [&](const std::string &key) { return keys.contains(key); });
        };
        for (bool changed = true; changed;) {
            changed = false;
            for (auto &method : methods) {
                if (method.isMethod || method.constructs || method.receiver.empty())
                    continue;
                const auto &own = functions[method.table];
                auto &instance = fields[method.table];
                method.isMethod = touches(method.use.called, method.receiver, own) ||
                                  (classes.contains(method.table) && (touches(method.use.read, method.receiver, instance) || touches(method.use.written, method.receiver, instance) ||
                                                                      touches(method.use.called, method.receiver, instance)));
                if (!method.isMethod)
                    continue;
                changed = true;
                found.insert(method.function.get());
                if (const auto written = method.use.written.find(method.receiver); written != method.use.written.end())
                    instance.insert(written->second.begin(), written->second.end());
            }
        }
        return found;
    }

    static void CollectClassesFromStatement(const std::shared_ptr<Statement> &stmt, std::unordered_set<std::string> &out) {
        if (!stmt)
            return;
        auto asn = stmt->nodeKind == ASTNodeKind::AssignmentStatement ? std::static_pointer_cast<AssignmentStatementNode>(stmt) : nullptr;
        if (!asn)
            return;
        auto mem = asn->left && asn->left->nodeKind == ASTNodeKind::MemberExpression ? std::static_pointer_cast<MemberExpressionNode>(asn->left) : nullptr;
        if (!mem || !mem->table || !mem->key)
            return;
        auto key = AsLiteral<StringLiteralNode>(mem->key);
        if (!key || key->value != "__index")
            return;
        auto lhsId = mem->table->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(mem->table) : nullptr;
        auto rhsId =
            asn->right && asn->right->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(asn->right) : nullptr;
        if (!lhsId || !rhsId || !lhsId->identifier || !rhsId->identifier)
            return;
        if (lhsId->identifier->name == rhsId->identifier->name)
            out.insert(lhsId->identifier->name);
    }

    // A `local X = {...}` / `X = {...}` table-literal bind marks `X` as a module
    // table eligible for dot-declaration sugar (`function X.fn`). Constructed
    // tables only -- random globals receiving a closure are left untouched.
    static void CollectModuleTableFromStatement(const std::shared_ptr<Statement> &stmt, std::unordered_set<std::string> &out) {
        if (!stmt)
            return;
        if (auto decl = stmt->nodeKind == ASTNodeKind::VariableDeclaration ? std::static_pointer_cast<VariableDeclarationNode>(stmt) : nullptr) {
            auto id = decl->identifier && decl->identifier->nodeKind == ASTNodeKind::IdentifierExpression
                          ? std::static_pointer_cast<IdentifierExpressionNode>(decl->identifier)
                          : nullptr;
            if (id && id->identifier && AsLiteral<TableLiteralNode>(decl->value))
                out.insert(id->identifier->name);
            return;
        }
        if (auto asn = stmt->nodeKind == ASTNodeKind::AssignmentStatement ? std::static_pointer_cast<AssignmentStatementNode>(stmt) : nullptr) {
            auto id =
                asn->left && asn->left->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(asn->left) : nullptr;
            if (id && id->identifier && AsLiteral<TableLiteralNode>(asn->right))
                out.insert(id->identifier->name);
            return;
        }
    }

    // True if `s` is a bare Luau identifier (so `function T.s` parses) and not a
    // reserved word. Conservative: a non-identifier key stays an assignment.
    static bool IsValidIdentifierKey(const std::string &s) {
        if (s.empty())
            return false;
        if (!(std::isalpha(static_cast<unsigned char>(s[0])) || s[0] == '_'))
            return false;
        for (char c : s)
            if (!(std::isalnum(static_cast<unsigned char>(c)) || c == '_'))
                return false;
        static const std::unordered_set<std::string> kw = {"and",   "break", "do",  "else", "elseif", "end",    "false", "for",  "function", "if",   "in",
                                                           "local", "nil",   "not", "or",   "repeat", "return", "then",  "true", "until",    "while"};
        return !kw.contains(s);
    }

    // Walk backwards from `before` (exclusive). Returns (index, fnDecl) of
    // the nearest statement that defines `name` as a function literal.
    // Recognised shapes:
    //   `local function name(...) end`          -> FunctionDeclarationNode
    //   `local name = function(...) end`        -> VariableDeclarationNode
    //   `name = function(...) end`              -> AssignmentStatementNode
    static std::optional<std::pair<size_t, std::shared_ptr<FunctionDeclarationNode>>> FindClosureSource(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::vector<bool> &removed, const std::vector<size_t> &bindingSites, size_t before,
        const std::string &name
    ) {
        auto site = std::ranges::lower_bound(bindingSites, before);
        while (site != bindingSites.begin()) {
            const size_t j = *--site;
            if (removed[j])
                continue;
            const auto &s = stmts[j];
            if (auto fn = NodeCast<FunctionDeclarationNode>(s); fn && fn->bIsLocalDeclaration && fn->functionName == name)
                return std::make_pair(j, fn);
            if (auto decl = NodeCast<VariableDeclarationNode>(s)) {
                auto id = NodeCast<IdentifierExpressionNode>(decl->identifier);
                if (id && id->identifier && id->identifier->name == name)
                    if (auto fn = NodeCast<FunctionDeclarationNode>(decl->value))
                        return std::make_pair(j, fn);
            }
            if (auto asn = NodeCast<AssignmentStatementNode>(s)) {
                auto id = NodeCast<IdentifierExpressionNode>(asn->left);
                if (id && id->identifier && id->identifier->name == name)
                    if (auto fn = NodeCast<FunctionDeclarationNode>(asn->right))
                        return std::make_pair(j, fn);
            }
            // the nearest binding is not a closure; an older closure is no longer the value read
            if (StatementRedefinesIdentifier(s, name))
                return std::nullopt;
        }
        return std::nullopt;
    }

    // True if `name` is read anywhere after `from` (exclusive), up to (but
    // not including) the next statement that redefines `name`. A redefinition
    // creates a fresh binding -- later reads no longer alias the source we
    // are about to consume, so they shouldn't block the rewrite. Reads on
    // the current statement's RHS don't count -- that's the use we're
    // consuming.
    static bool IsIdentifierReadAfter(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::vector<bool> &removed,
        const std::unordered_map<std::string, std::vector<size_t>> &mentions, size_t from, const std::string &name
    ) {
        return ScanForRead(stmts, removed, mentions, from, stmts.size(), name);
    }

    // True if `name` is read in the statements strictly between `after` and `before`
    // (exclusive on both ends) -- e.g. an earlier closure that captures the source we
    // are about to splice away. A redefinition in that window rebinds the name, so
    // reads past it no longer alias our source and stop blocking the rewrite.
    static bool IsIdentifierReadBetween(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::vector<bool> &removed,
        const std::unordered_map<std::string, std::vector<size_t>> &mentions, size_t after, size_t before, const std::string &name
    ) {
        return ScanForRead(stmts, removed, mentions, after, std::min(before, stmts.size()), name);
    }

    // True if `name` is read in the statements before `before`, back to the nearest local declaration of it.
    static bool IsIdentifierReadBefore(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::vector<bool> &removed, size_t before, const std::string &name
    ) {
        for (size_t j = std::min(before, stmts.size()); j-- > 0;) {
            if (removed[j])
                continue;
            if (StatementReadsIdentifier(stmts[j], name))
                return true;
            if (StatementDeclaresLocal(stmts[j], name))
                return false;
        }
        return false;
    }

    static bool StatementDeclaresLocal(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && fn->functionName == name)
            return true;
        if (const auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            const auto id = NodeCast<IdentifierExpressionNode>(decl->identifier);
            return id && id->identifier && id->identifier->name == name;
        }
        return false;
    }

    static bool ScanForRead(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::vector<bool> &removed,
        const std::unordered_map<std::string, std::vector<size_t>> &mentions, size_t from, size_t limit, const std::string &name
    ) {
        const auto found = mentions.find(name);
        if (found == mentions.end())
            return false;
        const auto &indices = found->second;
        for (auto it = std::lower_bound(indices.begin(), indices.end(), from + 1); it != indices.end() && *it < limit; ++it) {
            const size_t j = *it;
            if (removed[j])
                continue;
            if (StatementReadsIdentifier(stmts[j], name))
                return true;
            if (StatementRedefinesIdentifier(stmts[j], name))
                return false;
        }
        return false;
    }

    // The one name `StatementRedefinesIdentifier` can match for `stmt`.
    static std::optional<std::string> RedefinedName(const std::shared_ptr<Statement> &stmt) {
        if (!stmt)
            return std::nullopt;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration)
            return fn->functionName;
        const auto target = [](const std::shared_ptr<Expression> &expr) -> std::optional<std::string> {
            const auto id = NodeCast<IdentifierExpressionNode>(expr);
            if (id && id->identifier)
                return id->identifier->name;
            return std::nullopt;
        };
        if (const auto decl = NodeCast<VariableDeclarationNode>(stmt))
            return target(decl->identifier);
        if (const auto asn = NodeCast<AssignmentStatementNode>(stmt))
            return target(asn->left);
        if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(stmt))
            return target(compound->left);
        return std::nullopt;
    }

    static void IndexStatementMentions(std::unordered_map<std::string, std::vector<size_t>> &mentions, size_t index, const std::shared_ptr<Statement> &stmt) {
        std::unordered_set<std::string> names;
        ScopeAwareRenamer::CollectIdentifierNames(stmt, names);
        if (const auto redefined = RedefinedName(stmt))
            names.insert(*redefined);
        for (const auto &name : names) {
            auto &indices = mentions[name];
            const auto position = std::lower_bound(indices.begin(), indices.end(), index);
            if (position == indices.end() || *position != index)
                indices.insert(position, index);
        }
    }

    static bool StatementRedefinesIdentifier(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (!stmt)
            return false;
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && fn->functionName == name)
            return true;
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            auto id = NodeCast<IdentifierExpressionNode>(decl->identifier);
            return id && id->identifier && id->identifier->name == name;
        }
        if (auto asn = NodeCast<AssignmentStatementNode>(stmt)) {
            auto id = NodeCast<IdentifierExpressionNode>(asn->left);
            return id && id->identifier && id->identifier->name == name;
        }
        if (auto compound = NodeCast<CompoundBinaryExpressionNode>(stmt)) {
            auto id = NodeCast<IdentifierExpressionNode>(compound->left);
            return id && id->identifier && id->identifier->name == name;
        }
        return false;
    }

    static bool StatementReadsIdentifier(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (!stmt)
            return false;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt))
            return !HasArgNamed(fn->argumentsNames, name) && BlockReadsIdentifier(fn->lpFunctionBody, name);
        bool found = false;
        const auto reads = [&](const std::shared_ptr<Expression> &expression) { found = found || ExpressionReadsIdentifier(expression, name); };
        // a bare name on the left is written, not read
        const auto target = [&](const std::shared_ptr<Expression> &expression) {
            if (expression && expression->nodeKind != ASTNodeKind::IdentifierExpression)
                reads(expression);
        };
        if (const auto assignment = NodeCast<AssignmentStatementNode>(stmt)) {
            target(assignment->left);
            for (const auto &left : assignment->extraLeft)
                target(left);
            reads(assignment->right);
            for (const auto &right : assignment->extraRight)
                reads(right);
        } else if (const auto declaration = NodeCast<VariableDeclarationNode>(stmt)) {
            reads(declaration->value);
            for (const auto &value : declaration->extraValues)
                reads(value);
        } else if (const auto expression = AsExpression(stmt)) {
            reads(expression);
        } else {
            ForEachStatementExpression(stmt, reads);
        }
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || StatementReadsIdentifier(child, name);
        });
        return found;
    }

    static bool BlockReadsIdentifier(const std::shared_ptr<BlockStatementNode> &block, const std::string &name) {
        return block && std::ranges::any_of(block->body, [&](const std::shared_ptr<Statement> &s) { return StatementReadsIdentifier(s, name); });
    }

    static bool ExpressionReadsIdentifier(const std::shared_ptr<Expression> &expr, const std::string &name) {
        if (!expr)
            return false;
        if (const auto id = NodeCast<IdentifierExpressionNode>(expr))
            return id->identifier && id->identifier->name == name;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(expr))
            return !HasArgNamed(fn->argumentsNames, name) && BlockReadsIdentifier(fn->lpFunctionBody, name);
        bool found = false;
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { found = found || ExpressionReadsIdentifier(child, name); });
        return found;
    }

    static std::string ExtractArgName(const std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> &args, int32_t index) {
        auto it = args.find(index);
        if (it == args.end() || !it->second)
            return "";
        auto ident = NodeCast<IdentifierExpressionNode>(it->second->argumentName);
        if (!ident || !ident->identifier)
            return "";
        return ident->identifier->name;
    }

    static void RenameIdentifiersInBlock(const std::shared_ptr<BlockStatementNode> &block, const std::string &from, const std::string &to) {
        if (block)
            for (const auto &s : block->body)
                ScopeAwareRenamer::RenameInStatement(s, from, to);
    }

    // True if `name` is used as a receiver in the body: the base of a member access (`name.field`), an
    // index (`name[k]`), or a method call (`name:m()`). That marks the first parameter as `self`.
    static bool FirstParamIsReceiver(const std::shared_ptr<BlockStatementNode> &block, const std::string &name) { return BlockUsesAsReceiver(block, name); }

    static bool IsIdent(const std::shared_ptr<Expression> &e, const std::string &name) {
        auto id = NodeCast<IdentifierExpressionNode>(e);
        return id && id->identifier && id->identifier->name == name;
    }

    // Rewriting `name` to `self` below is a textual rename, so it is only sound while the function binds
    // `name` once (the receiver) and binds nothing called `self`: any other binding spelled the same way
    // would have its uses redirected to the receiver. The lifter can hand a parameter the name of another
    // binding -- an inlined callee's parameter reuses the caller's argument register and keeps its own
    // debug name -- so the conversion has to prove the rename cannot touch a second binding.
    static bool ColonConversionIsSafe(const std::shared_ptr<FunctionDeclarationNode> &fn, const std::string &receiverName) {
        // `self` -> `self` rewrites nothing, so every binding keeps its meaning
        if (receiverName == "self")
            return true;
        // The rename does not enter a closure that takes the renamed name itself, so only bindings the
        // rename can reach have to be counted; the target name `self` is counted everywhere.
        // a nested colon method binds its own `self`, which would capture the renamed reads
        return !NameBoundElsewhere(fn, receiverName, false) && !NameBoundElsewhere(fn, "self", true) && !ReadsOuterSelf(fn) &&
               !BlockHasColonMethodReading(fn->lpFunctionBody, receiverName);
    }

    // a `self` the body takes from outside (an upvalue or a global) would become the receiver
    static bool ReadsOuterSelf(const std::shared_ptr<FunctionDeclarationNode> &fn) {
        return fn->capturedNames.contains("self") || BlockMentionsGlobalSelf(fn->lpFunctionBody);
    }

    static bool BlockMentionsGlobalSelf(const std::shared_ptr<BlockStatementNode> &block) {
        return block && std::ranges::any_of(block->body, [](const std::shared_ptr<Statement> &stmt) { return StatementMentionsGlobalSelf(stmt); });
    }

    static bool StatementMentionsGlobalSelf(const std::shared_ptr<Statement> &stmt) {
        if (!stmt)
            return false;
        if (const auto nested = NodeCast<FunctionDeclarationNode>(stmt))
            return BlockMentionsGlobalSelf(nested->lpFunctionBody);
        bool found = false;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expression) { found = found || ExpressionMentionsGlobalSelf(expression); });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || StatementMentionsGlobalSelf(child);
        });
        return found;
    }

    static bool ExpressionMentionsGlobalSelf(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return false;
        if (const auto id = NodeCast<IdentifierExpressionNode>(expression))
            return id->identifier && id->identifier->bIsGlobal && id->identifier->name == "self";
        if (const auto nested = NodeCast<FunctionDeclarationNode>(expression))
            return BlockMentionsGlobalSelf(nested->lpFunctionBody);
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || ExpressionMentionsGlobalSelf(child); });
        return found;
    }

    static bool BlockHasColonMethodReading(const std::shared_ptr<BlockStatementNode> &block, const std::string &name) {
        return block && std::ranges::any_of(block->body, [&](const std::shared_ptr<Statement> &stmt) { return StatementHasColonMethodReading(stmt, name); });
    }

    static bool StatementHasColonMethodReading(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (!stmt)
            return false;
        if (const auto nested = NodeCast<FunctionDeclarationNode>(stmt))
            return (nested->functionName.find(':') != std::string::npos && BlockReadsIdentifier(nested->lpFunctionBody, name)) ||
                   BlockHasColonMethodReading(nested->lpFunctionBody, name);
        bool found = false;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expression) {
            found = found || ExpressionHasColonMethodReading(expression, name);
        });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || StatementHasColonMethodReading(child, name);
        });
        return found;
    }

    static bool ExpressionHasColonMethodReading(const std::shared_ptr<Expression> &expression, const std::string &name) {
        if (!expression)
            return false;
        if (const auto nested = NodeCast<FunctionDeclarationNode>(expression))
            return BlockHasColonMethodReading(nested->lpFunctionBody, name);
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { found = found || ExpressionHasColonMethodReading(child, name); });
        return found;
    }

    // True if `name` is bound anywhere inside `fn` other than its first parameter. `nestedParameters`
    // also counts a closure's own parameters, which a rename into that closure would capture.
    static bool NameBoundElsewhere(const std::shared_ptr<FunctionDeclarationNode> &fn, const std::string &name, bool nestedParameters) {
        for (const auto &[index, arg] : fn->argumentsNames)
            if (index != 0 && arg && IsIdent(arg->argumentName, name))
                return true;
        return BlockBindsName(fn->lpFunctionBody, name, nestedParameters);
    }

    static bool BlockBindsName(const std::shared_ptr<BlockStatementNode> &block, const std::string &name, bool nestedParameters) {
        if (!block)
            return false;
        for (const auto &stmt : block->body)
            if (StatementBindsName(stmt, name, nestedParameters))
                return true;
        return false;
    }

    static bool StatementBindsName(const std::shared_ptr<Statement> &stmt, const std::string &name, bool nestedParameters) {
        if (!stmt)
            return false;
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt); decl && IsIdent(decl->identifier, name))
            return true;
        if (auto fnum = NodeCast<ForNumericNode>(stmt); fnum && IsIdent(fnum->loopVariable, name))
            return true;
        if (auto fgen = NodeCast<ForGeneralNode>(stmt))
            for (const auto &loopVariable : fgen->loopVariables)
                if (IsIdent(loopVariable, name))
                    return true;
        if (auto nested = NodeCast<FunctionDeclarationNode>(stmt)) {
            if (nested->bIsLocalDeclaration && nested->functionName == name)
                return true;
            // a closure taking `name` is skipped by the rename itself, unless its own parameter is the
            // captured one
            if (HasArgNamed(nested->argumentsNames, name))
                return nestedParameters;
            if (BlockBindsName(nested->lpFunctionBody, name, nestedParameters))
                return true;
            return false;
        }
        bool found = false;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expression) {
            found = found || ExpressionBindsName(expression, name, nestedParameters);
        });
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                found = found || StatementBindsName(child, name, nestedParameters);
        });
        return found;
    }

    static bool ExpressionBindsName(const std::shared_ptr<Expression> &expression, const std::string &name, bool nestedParameters) {
        if (!expression)
            return false;
        if (auto nested = NodeCast<FunctionDeclarationNode>(expression)) {
            if (HasArgNamed(nested->argumentsNames, name))
                return nestedParameters;
            return BlockBindsName(nested->lpFunctionBody, name, nestedParameters);
        }
        bool found = false;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
            found = found || ExpressionBindsName(child, name, nestedParameters);
        });
        return found;
    }

    static bool ExprUsesAsReceiver(const std::shared_ptr<Expression> &expr, const std::string &name) {
        if (!expr)
            return false;
        if (auto mem = NodeCast<MemberExpressionNode>(expr)) {
            if (IsIdent(mem->table, name))
                return true;
            return ExprUsesAsReceiver(mem->table, name) || ExprUsesAsReceiver(mem->key, name);
        }
        if (auto idx = NodeCast<IndexExpressionNode>(expr)) {
            if (IsIdent(idx->left, name))
                return true;
            return ExprUsesAsReceiver(idx->left, name) || ExprUsesAsReceiver(idx->right, name);
        }
        if (auto nc = NodeCast<NameCallExpressionNode>(expr)) {
            if (IsIdent(nc->calledOn, name))
                return true;
            if (ExprUsesAsReceiver(nc->calledOn, name))
                return true;
            for (const auto &a : nc->arguments)
                if (ExprUsesAsReceiver(a, name))
                    return true;
            return false;
        }
        if (auto call = NodeCast<CallExpressionNode>(expr)) {
            if (ExprUsesAsReceiver(call->callee, name))
                return true;
            for (const auto &a : call->arguments)
                if (ExprUsesAsReceiver(a, name))
                    return true;
            return false;
        }
        if (auto bin = NodeCast<BinaryExpressionNode>(expr))
            return ExprUsesAsReceiver(bin->left, name) || ExprUsesAsReceiver(bin->right, name);
        if (auto compound = NodeCast<CompoundBinaryExpressionNode>(expr))
            return ExprUsesAsReceiver(compound->left, name) || ExprUsesAsReceiver(compound->right, name);
        if (auto un = NodeCast<UnaryExpressionNode>(expr))
            return ExprUsesAsReceiver(un->operand, name);
        if (auto tbl = AsLiteral<TableLiteralNode>(expr)) {
            for (const auto &e : tbl->expressions)
                if (ExprUsesAsReceiver(e, name))
                    return true;
            return false;
        }
        if (auto fn = NodeCast<FunctionDeclarationNode>(expr)) {
            if (HasArgNamed(fn->argumentsNames, name))
                return false; // shadowed by a nested function's own parameter
            return BlockUsesAsReceiver(fn->lpFunctionBody, name);
        }
        return false;
    }

    static bool StmtUsesAsReceiver(const std::shared_ptr<Statement> &stmt, const std::string &name) {
        if (!stmt)
            return false;
        if (auto ifS = NodeCast<IfStatementNode>(stmt))
            return ExprUsesAsReceiver(ifS->condition, name) || BlockUsesAsReceiver(ifS->thenBranch, name) || BlockUsesAsReceiver(ifS->elseBranch, name);
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt)) {
            if (HasArgNamed(fn->argumentsNames, name))
                return false;
            return BlockUsesAsReceiver(fn->lpFunctionBody, name);
        }
        if (auto w = NodeCast<WhileStatementNode>(stmt))
            return ExprUsesAsReceiver(w->condition, name) || BlockUsesAsReceiver(w->body, name);
        if (auto r = NodeCast<RepeatStatementNode>(stmt))
            return ExprUsesAsReceiver(r->condition, name) || BlockUsesAsReceiver(r->body, name);
        if (auto fnum = NodeCast<ForNumericNode>(stmt))
            return ExprUsesAsReceiver(fnum->startVariable, name) || ExprUsesAsReceiver(fnum->maxIncreased, name) ||
                   ExprUsesAsReceiver(fnum->increaseBy, name) || BlockUsesAsReceiver(fnum->lpLoopBody, name);
        if (auto fgen = NodeCast<ForGeneralNode>(stmt))
            return ExprUsesAsReceiver(fgen->generator, name) || ExprUsesAsReceiver(fgen->state, name) || ExprUsesAsReceiver(fgen->index, name) ||
                   BlockUsesAsReceiver(fgen->body, name);
        if (auto asn = NodeCast<AssignmentStatementNode>(stmt))
            return ExprUsesAsReceiver(asn->left, name) || ExprUsesAsReceiver(asn->right, name);
        // `self.field += n` is the commonest method body of all: the receiver lives in a compound
        // assignment, not a plain one.
        if (auto compound = NodeCast<CompoundBinaryExpressionNode>(stmt))
            return ExprUsesAsReceiver(compound->left, name) || ExprUsesAsReceiver(compound->right, name);
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt))
            return ExprUsesAsReceiver(decl->value, name);
        if (auto es = NodeCast<ExpressionStatementNode>(stmt))
            return ExprUsesAsReceiver(es->expression, name);
        if (auto blk = NodeCast<BlockStatementNode>(stmt))
            return BlockUsesAsReceiver(blk, name);
        if (auto ret = NodeCast<ReturnStatementNode>(stmt)) {
            for (const auto &v : ret->returnValues)
                if (ExprUsesAsReceiver(v, name))
                    return true;
            return false;
        }
        return false;
    }

    static bool BlockUsesAsReceiver(const std::shared_ptr<BlockStatementNode> &block, const std::string &name) {
        if (!block)
            return false;
        for (const auto &s : block->body)
            if (StmtUsesAsReceiver(s, name))
                return true;
        return false;
    }

    static bool HasArgNamed(const std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> &args, const std::string &name) {
        for (const auto &[_, arg] : args) {
            if (!arg)
                continue;
            auto id = NodeCast<IdentifierExpressionNode>(arg->argumentName);
            if (id && id->identifier && id->identifier->name == name)
                return true;
        }
        return false;
    }
};
