// Rewrites class and module field closures as method declarations when ownership is unambiguous.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "LuauIdentifiers.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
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
        m_map.emplace(ScopeAwareRenamer::Resolve(statements));
        for (const auto &statement : statements)
            CollectMethodCalls(statement);
        ASTRewriter::Run(statements);
        // a receiver renamed after its functions were declared
        for (const auto &method : m_methods)
            method.function->functionName = method.table->identifier->name + method.member;
        m_methods.clear();
        m_replaced.clear();
        m_map.reset();
    }

  private:
    using Statements = std::vector<std::shared_ptr<Statement>>;

    // Taken before the first change; a function only moves inside one statement of each block still to visit, so it stays true there.
    std::optional<Fission::ScopeMap> m_map;
    // nodes no longer in the tree; the map knows nodes by address
    std::vector<std::shared_ptr<ASTNode>> m_replaced;

    struct Method {
        std::shared_ptr<FunctionDeclarationNode> function;
        std::shared_ptr<IdentifierExpressionNode> table;
        std::string member; // with the `.` or `:` before it
    };
    std::vector<Method> m_methods;

    // `table:key` pairs some call site invokes with `:`; `function T:m` and `function T.m(self)` compile alike, so the call sites pick the sugar
    std::unordered_set<std::string> m_methodCalls;
    // the names a method is called on
    std::unordered_set<std::string> m_dotCalls;
    // the names called with a colon on anything
    std::unordered_set<std::string> m_calledKeys;
    std::unordered_set<const ASTNode *> m_calledOn;

    void CollectMethodCallsIn(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto call = NodeCast<NameCallExpressionNode>(expression)) {
            const std::string key = NameOf(call->callWhat);
            m_calledKeys.insert(key);
            if (const std::string receiver = NameOf(call->calledOn); !receiver.empty()) {
                m_calledOn.insert(call->calledOn.get());
                m_methodCalls.insert(receiver + ":" + key);
            }
        }
        if (const auto *call = NodeAs<CallExpressionNode>(expression))
            if (const auto field = NamedField(call->callee))
                m_dotCalls.insert(field->first + "." + field->second);
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody)
            for (const auto &statement : function->lpFunctionBody->body)
                CollectMethodCalls(statement);
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectMethodCallsIn(child); });
    }

    void CollectMethodCalls(const std::shared_ptr<Statement> &statement) {
        ScopeAwareRenamer::ForEachPart(
            statement, [&](const std::shared_ptr<Statement> &nested) { CollectMethodCalls(nested); },
            [&](const std::shared_ptr<Expression> &expression) { CollectMethodCallsIn(expression); }
        );
    }

    // the statement of the block that gives a variable the closure one of its reads takes
    struct Source {
        std::shared_ptr<FunctionDeclarationNode> function;
        size_t at = 0;
        // the variable is named again after the read, first by the plain assignment at `rebinding` if there is one
        bool goesOn = false;
        std::optional<size_t> rebinding;
    };
    using Positions = std::unordered_map<const Statement *, size_t>;

    // the variable a chain of plain fields starts at; `path` gets the fields, each with its `.`
    static std::shared_ptr<IdentifierExpressionNode> RootOf(const std::shared_ptr<Expression> &table, std::string &path) {
        const auto field = NodeCast<MemberExpressionNode>(table);
        if (!field)
            return NodeCast<IdentifierExpressionNode>(table);
        const auto *key = AsLiteral<StringLiteralNode>(field->key).get();
        if (!key || !Fission::IsValidLuauIdentifier(key->value))
            return nullptr;
        const auto root = RootOf(field->table, path);
        path += "." + key->value;
        return root;
    }

    static bool IsPlainAssignment(const std::shared_ptr<Statement> &statement) {
        const auto *assignment = NodeAs<AssignmentStatementNode>(statement);
        return assignment && assignment->extraLeft.empty() && assignment->extraRight.empty();
    }

    static std::shared_ptr<FunctionDeclarationNode> ClosureOf(const std::shared_ptr<Statement> &statement) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration ? function : nullptr;
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement))
            return declaration->extraIdentifiers.empty() && declaration->extraValues.empty() ? NodeCast<FunctionDeclarationNode>(declaration->value) : nullptr;
        return IsPlainAssignment(statement) ? NodeCast<FunctionDeclarationNode>(static_cast<const AssignmentStatementNode &>(*statement).right) : nullptr;
    }

    // The closure the assignment at `at` stores by name, when nothing else can read it from the variable and it means the same made there.
    [[nodiscard]] std::optional<Source> SourceOf(const Statements &stmts, const Positions &positions, size_t at) const {
        using Access = Fission::ScopeMap::Access;
        const auto &occurrences = m_map->Occurrences();
        const auto *read = m_map->Find(static_cast<const AssignmentStatementNode &>(*stmts[at]).right.get());
        const auto here = m_map->SpanOf(stmts[at].get());
        if (!read || read->binding == Fission::ScopeMap::kNone || !here)
            return std::nullopt;
        const auto &variable = m_map->Bindings()[read->binding];
        if (variable.uncertain || variable.exported || variable.function != read->function)
            return std::nullopt;
        const auto &all = variable.occurrences;
        const auto own = std::ranges::lower_bound(all, read->at, {}, [&](uint32_t index) { return occurrences[index].at; });
        if (own == all.begin() || own == all.end())
            return std::nullopt;

        const auto &store = occurrences[*std::prev(own)];
        const auto from = positions.find(store.statement);
        if ((store.access != Access::Declare && store.access != Access::Write) || store.function != variable.function || from == positions.end())
            return std::nullopt;
        Source source{ClosureOf(stmts[from->second]), from->second, false, std::nullopt};
        if (!source.function)
            return std::nullopt;

        // past a later store in this block nothing sees the closure; before it, or without one, this must be the one read
        bool overwritten = false;
        const auto next = std::next(own);
        if (next != all.end()) {
            source.goesOn = true;
            const auto &after = occurrences[*next];
            const auto to = positions.find(after.statement);
            overwritten = after.access == Access::Write && after.function == variable.function && to != positions.end() && variable.loop == read->loop;
            if (overwritten && IsPlainAssignment(stmts[to->second]) && static_cast<const AssignmentStatementNode &>(*stmts[to->second]).left.get() == after.node)
                source.rebinding = to->second;
        }
        if (!overwritten && (variable.reads != 1 || variable.captured))
            return std::nullopt;
        if (std::any_of(all.begin(), next, [&](uint32_t index) { return occurrences[index].function != variable.function; }))
            return std::nullopt;

        const auto function = m_map->FunctionOf(source.function.get());
        if (!function || !m_map->MeansTheSameAt(Fission::ScopeMap::Span{m_map->Functions()[*function].begin, m_map->Functions()[*function].end}, here->begin))
            return std::nullopt;
        return source;
    }

    static std::shared_ptr<Statement> Declare(const std::shared_ptr<Expression> &name, const std::shared_ptr<Expression> &value, const Statement &from) {
        auto declaration = Fission::MakeShared<VariableDeclarationNode>(name, value);
        declaration->originPc = from.originPc;
        declaration->inlineSource = from.inlineSource;
        declaration->sourceLine = from.sourceLine;
        return declaration;
    }

    // Takes the closure out of its variable; what is left of the variable stays declared.
    void Consume(Statements &stmts, const Source &source, std::vector<bool> &removed) {
        const auto statement = stmts[source.at];
        m_replaced.push_back(statement);
        if (source.goesOn && !IsPlainAssignment(statement)) {
            if (!source.rebinding) {
                std::shared_ptr<Expression> name;
                if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement))
                    name = declaration->identifier;
                else
                    name = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(source.function->functionName));
                stmts[source.at] = Declare(name, nullptr, *statement);
                return;
            }
            const auto store = std::static_pointer_cast<AssignmentStatementNode>(stmts[*source.rebinding]);
            m_replaced.push_back(store);
            stmts[*source.rebinding] = Declare(store->left, store->right, *store);
        }
        removed[source.at] = true;
    }

    // how a method declaration may take the first parameter as its receiver
    enum class Receiver { None, Named, Renamed };

    [[nodiscard]] bool IsReceiver(const Fission::ScopeMap::Occurrence &place) const {
        return place.use == Fission::ScopeMap::Use::FieldRead || place.use == Fission::ScopeMap::Use::FieldWrite || m_calledOn.contains(place.node);
    }

    // how often a function that does nothing with its first parameter but look into it does so
    [[nodiscard]] std::optional<uint32_t> ReadsOfReceiver(const FunctionDeclarationNode &function) const {
        const auto first = function.argumentsNames.find(0);
        const uint32_t parameter = first == function.argumentsNames.end() || !first->second ? Fission::ScopeMap::kNone : m_map->Of(first->second->argumentName);
        if (parameter == Fission::ScopeMap::kNone || !std::ranges::all_of(m_map->Bindings()[parameter].occurrences, [&](uint32_t index) {
                const auto &place = m_map->Occurrences()[index];
                return place.access == Fission::ScopeMap::Access::Declare || (place.access == Fission::ScopeMap::Access::Read && IsReceiver(place));
            }))
            return std::nullopt;
        return m_map->Bindings()[parameter].reads;
    }

    [[nodiscard]] Receiver ReceiverOf(const FunctionDeclarationNode &function, bool isInstanceMethod, bool isClass, bool isCalledAsMethod) const {
        const auto first = function.argumentsNames.find(0);
        const auto id = m_map->FunctionOf(&function);
        if (function.argumentCount < 1 || first == function.argumentsNames.end() || !first->second || !id)
            return Receiver::None;
        const uint32_t parameter = m_map->Of(first->second->argumentName);
        if (parameter == Fission::ScopeMap::kNone)
            return Receiver::None;
        const auto &variable = m_map->Bindings()[parameter];
        if (variable.name == "self")
            return Receiver::Named;
        // A shared/hoisted declaration can be built before the receiver register is named `self`, so the body reads `self` while the
        // parameter keeps its generated name and goes unread.
        const auto &whole = m_map->Functions()[*id];
        if (variable.occurrences.size() == 1 && !function.capturedNames.contains("self") && m_map->Spells("self", {whole.begin, whole.end}) &&
            !m_map->AnyNamed("self", {whole.begin, whole.end}, [&](const Fission::ScopeMap::Occurrence &occurrence) {
                return occurrence.global ||
                       (occurrence.binding != Fission::ScopeMap::kNone && m_map->WithinFunction(m_map->Bindings()[occurrence.binding].function, *id));
            }))
            return Receiver::Named;
        const auto isReceiver = [&](uint32_t index) { return IsReceiver(m_map->Occurrences()[index]); };
        // on a class table an unread first parameter is a receiver the method ignores
        if (!isInstanceMethod && !(isCalledAsMethod && ((isClass && variable.reads == 0) || std::ranges::any_of(variable.occurrences, isReceiver))))
            return Receiver::None;
        return m_map->CanRename(parameter, "self", /*mayHide=*/true) ? Receiver::Renamed : Receiver::None;
    }

    void DropReceiver(FunctionDeclarationNode &function, Receiver receiver) {
        const auto first = function.argumentsNames.at(0);
        if (receiver == Receiver::Renamed)
            m_map->Rename(m_map->Of(first->argumentName), "self", /*mayHide=*/true);
        m_replaced.push_back(first);
        std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> shifted;
        for (int32_t k = 1; k < function.argumentCount + (function.bIsVarArg ? 1 : 0); ++k)
            if (const auto argument = function.argumentsNames.find(k); argument != function.argumentsNames.end())
                shifted[k - 1] = argument->second;
        function.argumentsNames = std::move(shifted);
        --function.argumentCount;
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
        // current statement into a method declaration.
        std::vector<bool> removed(stmts.size(), false);
        std::optional<Positions> positions;
        const auto findSource = [&](size_t at) {
            if (!positions) {
                positions.emplace();
                for (size_t index = 0; index < stmts.size(); ++index)
                    if (stmts[index])
                        positions->emplace(stmts[index].get(), index);
            }
            return SourceOf(stmts, *positions, at);
        };
        const auto receivers = InstanceMethods(stmts, classes, moduleTables, findSource);
        for (size_t i = 0; i < stmts.size(); ++i) {
            if (removed[i] || !IsPlainAssignment(stmts[i]))
                continue;
            const auto asn = std::static_pointer_cast<AssignmentStatementNode>(stmts[i]);
            const auto mem = NodeCast<MemberExpressionNode>(asn->left);
            std::string path;
            const auto tblId = mem ? RootOf(mem->table, path) : nullptr;
            const auto keyStr = mem ? AsLiteral<StringLiteralNode>(mem->key) : nullptr;
            if (!tblId || !tblId->identifier || !keyStr)
                continue;
            const bool isClass = path.empty() && classes.contains(tblId->identifier->name);
            const bool isModule = path.empty() && moduleTables.contains(tblId->identifier->name);
            // only `function T.key` names its prototype `key`
            const auto named = NodeCast<FunctionDeclarationNode>(asn->right);
            const auto source = named ? std::nullopt : findSource(i);
            // `function M.a.key` makes the closure, then reads the table; `M.a.key = function` reads the table first
            const bool madeFirst = source && source->at + 1 == i && (!path.empty() || tblId->identifier->bIsGlobal) && !source->goesOn &&
                                   source->function->bIsLocalDeclaration &&
                                   (source->function->functionName == keyStr->value || source->function->functionName.starts_with("anon_"));
            if (!isClass && !isModule && !madeFirst && (!path.empty() || !named || named->bAnonymousInSource || named->functionName != keyStr->value))
                continue;
            // a metamethod keeps dot syntax, and only where its prototype carries the key's name
            const bool metamethod = keyStr->value.starts_with("__");
            if (metamethod && !madeFirst && (!named || named->bAnonymousInSource || named->functionName != keyStr->value))
                continue;
            // both `function T.key` and `function T:key` print the key bare
            if (!Fission::IsValidLuauIdentifier(keyStr->value))
                continue;
            // the declaration spells the table by name alone
            const auto here = m_map->SpanOf(asn.get());
            const uint32_t table = m_map->Of(tblId.get());
            if (!here || m_map->ResolveAt(tblId->identifier->name, here->begin) != table)
                continue;
            // the template names the field, so the constructor held the function
            const auto literal = table != Fission::ScopeMap::kNone ? AsLiteral<TableLiteralNode>(m_map->Bindings()[table].value) : nullptr;
            if (literal && literal->unfilled.contains(keyStr->value))
                continue;

            const auto fn = source ? source->function : named;
            if (!fn || !fn->lpFunctionBody || fn->bAnonymousInSource)
                continue;

            // A class-table field is always a method (`function T:m`). A module-table field is a method
            // only when its first parameter is used as a receiver (`p.field` / `p:m()` / `p[k]`); then it
            // also becomes a colon method with `self`. A free function (first param used otherwise) stays
            // dot syntax with its parameters intact. The `:`/`.` definition style is pure sugar, so the
            // conversion is semantically identical and recompilable regardless of call sites.
            const Receiver receiver = !metamethod ? ReceiverOf(
                                                        *fn, receivers.contains(fn.get()), isClass,
                                                        path.empty() && m_methodCalls.contains(tblId->identifier->name + ":" + keyStr->value)
                                                    )
                                                  : Receiver::None;
            if (source)
                Consume(stmts, *source, removed);
            if (receiver != Receiver::None)
                DropReceiver(*fn, receiver);
            const std::string member = path + (receiver != Receiver::None ? ":" : ".") + keyStr->value;
            fn->functionName = tblId->identifier->name + member;
            fn->bIsLocalDeclaration = false;
            fn->bAnonymousInline = false;
            m_methods.push_back({fn, tblId, member});
            m_replaced.push_back(asn);
            stmts[i] = fn;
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
    // instances have (a field its constructors or other methods set, or one of its functions), or only look into it and share the name
    // of something called with a colon. Beside such a method, or on a class, one that only looks into its first parameter or ignores it
    // is a method too, unless something calls it with a dot.
    template <typename FindSource>
    std::unordered_set<const FunctionDeclarationNode *> InstanceMethods(
        const std::vector<std::shared_ptr<Statement>> &stmts, const std::unordered_set<std::string> &classes,
        const std::unordered_set<std::string> &moduleTables, FindSource &&findSource
    ) const {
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
            if (!field)
                continue;
            auto function = NodeCast<FunctionDeclarationNode>(assignment->right);
            const bool declared = function && !function->bAnonymousInSource && function->functionName == field->second;
            if (!declared && !classes.contains(field->first) && !moduleTables.contains(field->first))
                continue;
            if (!function)
                if (const auto source = findSource(index))
                    function = source->function;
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
        std::unordered_set<std::string> withMethods = classes;
        std::vector<const Method *> looking;
        for (const auto &method : methods) {
            const auto reads = method.constructs || m_dotCalls.contains(method.table + "." + method.key) ? std::nullopt : ReadsOfReceiver(*method.function);
            if (reads)
                looking.push_back(&method);
            if (method.isMethod || method.receiver == "self" || (reads.value_or(0) > 0 && m_calledKeys.contains(method.key)))
                withMethods.insert(method.table);
        }
        for (const auto *method : looking)
            if (withMethods.contains(method->table))
                found.insert(method->function.get());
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

    static bool MakesTable(const std::shared_ptr<Expression> &value) {
        const auto *call = NodeAs<CallExpressionNode>(value);
        return AsLiteral<TableLiteralNode>(value) || (call && NameOf(call->callee) == "setmetatable");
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
            if (id && id->identifier && MakesTable(decl->value))
                out.insert(id->identifier->name);
            return;
        }
        if (auto asn = stmt->nodeKind == ASTNodeKind::AssignmentStatement ? std::static_pointer_cast<AssignmentStatementNode>(stmt) : nullptr) {
            auto id =
                asn->left && asn->left->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(asn->left) : nullptr;
            if (id && id->identifier && MakesTable(asn->right))
                out.insert(id->identifier->name);
            return;
        }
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
};
