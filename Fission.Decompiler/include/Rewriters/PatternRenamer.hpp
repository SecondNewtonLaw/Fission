//
// Created by Dottik on 20/12/2026.
//

// Names locals from the shape of the one value they hold or the one place they are read.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ChildLookupRenamer.hpp"
#include "Rewriters/PropertyRenamer.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class PatternRenamer {
  public:
    using Statements = std::vector<std::shared_ptr<Statement>>;
    using Candidates = std::vector<std::pair<std::string, std::string>>;

    // `root` is the chunk: only the table the chunk itself returns is its module
    static ScopeAwareRenamer::Detector For(const Statements &root) {
        return [&root](const Statements &scope) { return Detect(scope, &scope == &root); };
    }

    static Candidates Detect(const Statements &scope, bool chunk) {
        Sources sources;
        for (const auto &statement : scope)
            CountSources(statement, sources);
        Candidates candidates;
        if (chunk)
            ModuleTable(scope, sources, candidates);
        ClassTables(scope, sources, candidates);
        for (auto &named : ScopeAwareRenamer::FromValues(scope, FromValue, /*sole=*/true))
            candidates.push_back(std::move(named));
        for (const auto &statement : scope)
            if (const auto expression = NodeCast<ExpressionStatementNode>(statement))
                if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && !call->bIsLocalDeclaration && IsInstanceCall(*call))
                    if (const auto id = NodeCast<IdentifierExpressionNode>(call->arguments[0]); id && id->identifier && IsAutoName(id->identifier->name))
                        candidates.emplace_back(id->identifier->name, "self");
        FieldParameters(scope, candidates);
        return candidates;
    }

    // a `table.sort` comparator's two parameters are `a` and `b`
    static void NameComparators(Statements &root) {
        if (Comparators(root).empty())
            return;
        auto map = ScopeAwareRenamer::Resolve(root);
        for (const auto *comparator : Comparators(root))
            NameComparator(map, *comparator);
    }

    // Roblox handlers: parameters as the engine API names what is passed, a generated function connected to one event `on<Event>`
    static void NameEventHandlers(Statements &root) {
        auto map = ScopeAwareRenamer::Resolve(root);
        // a handler's variable, or the name itself where nothing declares it
        const auto handlerOf = [&](const ASTNode *node, const std::string &name) {
            const uint32_t binding = map.Of(node);
            return binding == Fission::ScopeMap::kNone ? name : std::to_string(binding);
        };
        std::vector<std::pair<std::string, uint32_t>> order;
        std::unordered_map<std::string, std::optional<Connection>> connected; // nullopt once two connections disagree
        std::unordered_map<std::string, std::vector<FunctionDeclarationNode *>> declared;
        std::unordered_set<std::string> used;
        const auto connect = [&](const std::shared_ptr<Expression> &argument, const Connection &connection) {
            if (const auto handler = NodeCast<FunctionDeclarationNode>(argument)) {
                NameParameters(map, *handler, connection.parameters);
                return;
            }
            const auto id = NodeCast<IdentifierExpressionNode>(argument);
            if (!id || !id->identifier)
                return;
            const std::string named = handlerOf(id.get(), id->identifier->name);
            const auto [entry, fresh] = connected.try_emplace(named, connection);
            if (fresh)
                order.emplace_back(named, map.Of(id.get()));
            else if (entry->second && (entry->second->handler != connection.handler || entry->second->parameters != connection.parameters))
                entry->second.reset();
        };
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (!node)
                return;
            if (const auto method = NodeCast<NameCallExpressionNode>(node))
                if (const auto site = CallbackOf(*method))
                    connect(method->arguments[site->first], site->second);
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                used.insert(function->functionName.substr(0, function->functionName.find_first_of(".:")));
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
            }
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) {
            if (!node)
                return;
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                const size_t separator = function->functionName.find_first_of(".:");
                if (separator == std::string::npos)
                    declared[handlerOf(function.get(), function->functionName)].push_back(function.get());
                used.insert(function->functionName.substr(0, separator));
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
            }
            if (const auto declaration = NodeCast<VariableDeclarationNode>(node))
                if (const auto id = NodeCast<IdentifierExpressionNode>(declaration->identifier); id && id->identifier)
                    if (const auto function = NodeCast<FunctionDeclarationNode>(declaration->value))
                        declared[handlerOf(id.get(), id->identifier->name)].push_back(function.get());
            if (const auto assignment = NodeCast<AssignmentStatementNode>(node))
                if (const auto member = NodeCast<MemberExpressionNode>(assignment->left); member && Key(member->key) == "OnServerInvoke")
                    if (const auto callback = NodeCast<FunctionDeclarationNode>(assignment->right)) {
                        static const std::vector<std::string_view> kInvoker = {"player"};
                        NameParameters(map, *callback, &kInvoker);
                    }
            ForEachStatementExpression(node, expression);
            ForEachChildBlock(node, [&](const Statements &body) {
                for (const auto &inner : body)
                    statement(inner);
            });
        };
        for (const auto &node : root)
            statement(node);
        for (const auto &node : root)
            ScopeAwareRenamer::CollectIdentifierNames(node, used);
        for (const auto &[handler, binding] : order) {
            const auto &connection = connected.at(handler);
            const auto found = declared.find(handler);
            if (!connection || found == declared.end() || found->second.size() != 1)
                continue;
            NameParameters(map, *found->second.front(), connection->parameters);
            if (binding == Fission::ScopeMap::kNone || !map.Bindings()[binding].name.starts_with("anon_") || connection->handler.empty() ||
                used.contains(connection->handler))
                continue;
            if (map.Rename(binding, connection->handler))
                used.insert(connection->handler);
        }
    }

    // names cross the calls of a function declared once, both ways, until neither way names anything new: a parameter takes the
    // name every call passing a named value passes it, and a local or parameter only ever passed on takes the parameter's name
    static void PropagateCallNames(Statements &root) {
        auto map = ScopeAwareRenamer::Resolve(root);
        const CallIndex calls = IndexCalls(root);
        std::unordered_set<std::string> proposed;
        for (int round = 0; round < kCallNameRounds; ++round) {
            CallUses uses = CollectCallUses(root, calls);
            const bool named = NameParametersFromCalls(map, uses);
            const auto candidates = PassedOnCandidates(uses.bodies, proposed);
            if (!candidates.empty()) {
                const ScopeAwareRenamer::Pass pass{
                    [&candidates](const Statements &scope) {
                        const auto found = candidates.find(&scope);
                        return found == candidates.end() ? Candidates{} : found->second;
                    },
                    true
                };
                ScopeAwareRenamer::Run(root, map, std::span{&pass, 1});
            }
            if (!named && candidates.empty())
                break;
        }
    }

    // a local or parameter nothing else named takes the name of what the program does with it, where every telling use agrees
    static void NameFromUses(Statements &root) {
        std::unordered_map<const Statements *, ScopeUses> scopes;
        std::vector<std::pair<const FunctionDeclarationNode *, ScopeUses *>> functions{{nullptr, &scopes[&root]}};
        const auto use = [&](const std::shared_ptr<Expression> &node) -> NameUse * {
            const auto id = NodeCast<IdentifierExpressionNode>(node);
            if (!id || !id->identifier || (!IsAutoName(id->identifier->name) && !ScopeAwareRenamer::IsGeneratedArgument(id->identifier->name)))
                return nullptr;
            const std::string &name = id->identifier->name;
            size_t binder = functions.size() - 1;
            while (binder > 0 && functions[binder].first->capturedNames.contains(name))
                --binder;
            ScopeUses &scope = *functions[binder].second;
            const auto [entry, fresh] = scope.uses.try_emplace(name);
            if (fresh)
                scope.order.push_back(name);
            return &entry->second;
        };
        std::vector<std::pair<const NameUse *, NameUse *>> differences;
        std::set<std::string> spelled;
        const auto tell = [&](const std::shared_ptr<Expression> &node, std::string_view leaf) {
            if (NameUse *found = use(node))
                found->Tell(leaf);
        };
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (!node)
                return;
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                if (function->lpFunctionBody) {
                    functions.emplace_back(function.get(), &scopes[&function->lpFunctionBody->body]);
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
                    functions.pop_back();
                }
                return;
            }
            if (const auto method = NodeCast<NameCallExpressionNode>(node)) {
                if (const auto name = NodeCast<IdentifierExpressionNode>(method->callWhat); name && name->identifier && name->identifier->name == "Disconnect")
                    tell(method->calledOn, "connection");
            } else if (const auto call = NodeCast<CallExpressionNode>(node)) {
                if (const auto id = NodeCast<IdentifierExpressionNode>(call->callee);
                    id && id->identifier && ScopeAwareRenamer::IsGeneratedArgument(id->identifier->name))
                    tell(call->callee, "callback");
                else if (const std::string function = LibraryFunction(call->callee); !function.empty())
                    for (const auto &[library, at, count, leaf] : kArgumentNames)
                        if (function == library && call->arguments.size() == count)
                            tell(call->arguments[at], leaf);
            } else if (const auto step = NodeCast<CompoundBinaryExpressionNode>(node)) {
                if (NameUse *found = use(step->left))
                    found->Add(step->op.starts_with('+') ? PropertyRenamer::Leaf(step->right) : "");
            } else if (const auto member = NodeCast<MemberExpressionNode>(node)) {
                if (const std::string *key = KeyOf(member->key); key && (*key == "UserInputType" || *key == "UserInputState" || *key == "KeyCode"))
                    tell(member->table, "input");
            } else if (const auto binary = NodeCast<BinaryExpressionNode>(node); binary && (binary->op == "==" || binary->op == "~=")) {
                // what is looked for among the fields of that name
                for (const auto &[field, sought] : {std::pair{binary->left, binary->right}, std::pair{binary->right, binary->left}})
                    if (const auto member = NodeCast<MemberExpressionNode>(field))
                        if (const std::string *key = KeyOf(member->key); key && ScopeAwareRenamer::IsBareIdentifier(*key))
                            if (NameUse *found = use(sought))
                                found->Tell(*spelled.insert(ScopeAwareRenamer::LowerFirst(*key)).first);
            } else if (binary && binary->op == "-") {
                if (NameUse *from = use(binary->right)) {
                    if (IsClockReading(binary->left))
                        from->elapsedFrom = true;
                    else if (const NameUse *to = use(binary->left))
                        differences.emplace_back(to, from);
                }
            }
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) {
            if (const auto declaration = NodeCast<VariableDeclarationNode>(node); declaration && IsClockReading(declaration->value)) {
                if (NameUse *found = use(declaration->identifier))
                    found->clock = true;
            } else if (declaration && IsZero(declaration->value)) {
                if (NameUse *found = use(declaration->identifier))
                    found->zeroed = true;
            } else if (const auto assignment = NodeCast<AssignmentStatementNode>(node)) {
                if (NameUse *found = use(assignment->left)) {
                    found->rewritten = true;
                    found->replaced |= !IsZero(assignment->right);
                }
            } else if (const auto held = NodeCast<ExpressionStatementNode>(node); held && IsClockReading(held->expression)) {
                const auto &rets = NodeCast<CallExpressionNode>(held->expression) ? NodeCast<CallExpressionNode>(held->expression)->rets
                                                                                 : NodeCast<NameCallExpressionNode>(held->expression)->rets;
                if (NameUse *found = rets.size() == 1 ? use(rets[0]) : nullptr)
                    found->clock = true;
            }
            ScopeAwareRenamer::ForEachPart(node, statement, expression);
        };
        for (const auto &node : root)
            statement(node);
        for (const auto &[to, from] : differences)
            from->elapsedFrom |= to->clock && from->clock;
        std::unordered_map<const Statements *, Candidates> candidates;
        for (const auto &[scope, uses] : scopes)
            for (const auto &name : uses.order)
                if (std::string leaf = uses.uses.at(name).Leaf(); !leaf.empty())
                    candidates[scope].emplace_back(name, std::move(leaf));
        if (!candidates.empty())
            ScopeAwareRenamer::Run(root, [&candidates](const Statements &scope) {
                const auto found = candidates.find(&scope);
                return found == candidates.end() ? Candidates{} : found->second;
            }, true);
    }

  private:
    static constexpr int kCallNameRounds = 8;

    struct NameUse {
        std::string_view leaf;
        // the one field it adds up
        std::string added;
        bool disagree = false;
        bool clock = false, elapsedFrom = false, rewritten = false;
        // it starts at zero, is given anything else, or grows by more than that field
        bool zeroed = false, replaced = false, mixed = false;

        void Tell(std::string_view told) {
            disagree |= !leaf.empty() && leaf != told;
            leaf = told;
        }
        void Add(const std::string &field) {
            mixed |= field.empty() || (!added.empty() && added != field);
            added = field;
        }
        std::string Leaf() const {
            if (disagree || !leaf.empty())
                return disagree ? "" : std::string{leaf};
            if (elapsedFrom)
                return rewritten ? "lastTime" : "startTime";
            if (zeroed && !replaced && !mixed && !added.empty()) {
                const std::string one = ScopeAwareRenamer::Singular(added);
                return (one.empty() ? added : one) + "Sum";
            }
            return clock && !rewritten ? "now" : "";
        }
    };
    struct ScopeUses {
        std::vector<std::string> order;
        std::unordered_map<std::string, NameUse> uses;
    };

    // what a library function's parameter is, by position and argument count
    struct ArgumentRole {
        std::string_view function;
        size_t at, count;
        std::string_view leaf;
    };
    static constexpr ArgumentRole kArgumentNames[] = {
        {"table.remove", 1, 2, "index"},     {"table.concat", 0, 1, "parts"},    {"table.concat", 0, 2, "parts"},  {"table.unpack", 0, 1, "args"},
        {"unpack", 0, 1, "args"},            {"task.cancel", 0, 1, "thread"},    {"coroutine.close", 0, 1, "thread"}, {"coroutine.status", 0, 1, "thread"},
        {"coroutine.resume", 0, 1, "thread"},
    };

    // `f` for a global, `library.f` for a library's member
    static std::string LibraryFunction(const std::shared_ptr<Expression> &callee) {
        if (const auto id = NodeCast<IdentifierExpressionNode>(callee))
            return id->identifier && id->identifier->bIsGlobal ? id->identifier->name : "";
        const auto member = NodeCast<MemberExpressionNode>(callee);
        const auto library = member ? NodeCast<IdentifierExpressionNode>(member->table) : nullptr;
        const std::string *key = library && library->identifier && library->identifier->bIsGlobal ? KeyOf(member->key) : nullptr;
        return key ? library->identifier->name + "." + *key : "";
    }

    static bool IsZero(const std::shared_ptr<Expression> &node) {
        const auto number = AsLiteral<NumberLiteralNode>(node);
        return number && number->value == 0;
    }

    static bool IsClockReading(const std::shared_ptr<Expression> &node) {
        if (const auto call = NodeCast<CallExpressionNode>(node)) {
            const std::string function = call->arguments.empty() ? LibraryFunction(call->callee) : "";
            return function == "os.clock" || function == "os.time" || function == "tick" || function == "time";
        }
        const auto method = NodeCast<NameCallExpressionNode>(node);
        const auto name = method && method->arguments.empty() ? NodeCast<IdentifierExpressionNode>(method->callWhat) : nullptr;
        return name && name->identifier && name->identifier->name == "GetServerTimeNow";
    }

    // what a library function returns
    static std::string ResultName(const std::shared_ptr<Expression> &callee) {
        static const std::unordered_map<std::string_view, std::string_view> kResults = {
            {"table.find", "index"},        {"table.clone", "copy"},  {"table.pack", "packed"},  {"coroutine.running", "thread"}, {"coroutine.create", "thread"},
            {"task.spawn", "thread"},       {"task.defer", "thread"}, {"task.delay", "thread"},  {"debug.traceback", "trace"},    {"getmetatable", "metatable"},
        };
        const auto found = kResults.find(LibraryFunction(callee));
        return found == kResults.end() ? "" : std::string{found->second};
    }

    // the function a call reaches, and its parameter index less the argument's
    struct CallTarget {
        FunctionDeclarationNode *function = nullptr;
        int shift = 0;
    };
    struct Declared {
        FunctionDeclarationNode *function = nullptr;
        int count = 0;
    };
    // functions by declared name (`f`, `T.f` for `T.f` and `T:f`) and by method key
    struct CallIndex {
        std::unordered_map<std::string, Declared> byName, byKey;

        static const Declared *Unique(const std::unordered_map<std::string, Declared> &in, const std::string &name) {
            const auto found = in.find(name);
            return found != in.end() && found->second.count == 1 ? &found->second : nullptr;
        }

        std::optional<CallTarget> Resolve(const std::shared_ptr<Expression> &node) const {
            const auto isMethod = [](const FunctionDeclarationNode &function) { return function.functionName.find(':') != std::string::npos; };
            if (const auto call = NodeCast<CallExpressionNode>(node)) {
                if (const auto id = NodeCast<IdentifierExpressionNode>(call->callee); id && id->identifier)
                    if (const auto declared = Unique(byName, id->identifier->name); declared && declared->function->functionName == id->identifier->name)
                        return CallTarget{declared->function, 0};
                if (const auto member = NodeCast<MemberExpressionNode>(call->callee))
                    if (const auto table = NodeCast<IdentifierExpressionNode>(member->table); table && table->identifier)
                        if (const std::string *key = KeyOf(member->key); key && byKey.contains(*key))
                            if (const auto declared = Unique(byName, table->identifier->name + "." + *key))
                                return CallTarget{declared->function, isMethod(*declared->function) ? -1 : 0};
                return std::nullopt;
            }
            if (const auto method = NodeCast<NameCallExpressionNode>(node))
                if (const auto key = NodeCast<IdentifierExpressionNode>(method->callWhat); key && key->identifier)
                    if (const auto declared = Unique(byKey, key->identifier->name))
                        return CallTarget{declared->function, isMethod(*declared->function) ? 0 : 1};
            return std::nullopt;
        }
    };

    static const std::string *KeyOf(const std::shared_ptr<Expression> &key) {
        const auto literal = AsLiteral<StringLiteralNode>(key);
        return literal ? &literal->value : nullptr;
    }

    static const std::vector<std::shared_ptr<Expression>> &ArgumentsOf(const std::shared_ptr<Expression> &call) {
        if (const auto method = NodeCast<NameCallExpressionNode>(call))
            return method->arguments;
        return NodeCast<CallExpressionNode>(call)->arguments;
    }

    static CallIndex IndexCalls(const Statements &root) {
        CallIndex index;
        const auto declare = [&](FunctionDeclarationNode *function) {
            std::string name = function->functionName;
            if (name.empty())
                return;
            if (const size_t receiver = name.find_last_of(".:"); receiver != std::string::npos) {
                auto &key = index.byKey[name.substr(receiver + 1)];
                key.function = function;
                ++key.count;
                name[receiver] = '.';
            }
            auto &named = index.byName[name];
            named.function = function;
            ++named.count;
        };
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                declare(function.get());
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
                return;
            }
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) { ScopeAwareRenamer::ForEachPart(node, statement, expression); };
        for (const auto &node : root)
            statement(node);
        return index;
    }

    // says what a loop does with a variable, not what it is
    static bool IsLoopName(const std::string_view name) { return name == "i" || name == "j" || name == "k" || name == "v"; }

    // a parameter's name worth giving what is passed to it
    static std::string ParameterName(const FunctionDeclarationNode &function, int at) {
        if (at < 0 || at >= function.argumentCount)
            return "";
        const auto found = function.argumentsNames.find(at);
        const auto id = found != function.argumentsNames.end() && found->second ? NodeCast<IdentifierExpressionNode>(found->second->argumentName) : nullptr;
        if (!id || !id->identifier)
            return "";
        const std::string &name = id->identifier->name;
        if (!ScopeAwareRenamer::IsBareIdentifier(name) || IsAutoName(name) || ScopeAwareRenamer::IsGeneratedArgument(name) || name == "self" || name == "_" ||
            IsLoopName(name) || ScopeAwareRenamer::IsBuiltinGlobal(name))
            return "";
        return name;
    }

    struct PassedUse {
        int mentions = 0;
        std::vector<std::pair<const FunctionDeclarationNode *, int>> passedTo; // callee and parameter index, per passing
    };
    struct BodyUses {
        const FunctionDeclarationNode *function = nullptr; // null for the chunk
        std::vector<std::string> order;
        std::unordered_map<std::string, PassedUse> uses;
    };
    struct CallUses {
        std::vector<FunctionDeclarationNode *> called;                                  // first-call order
        std::unordered_map<FunctionDeclarationNode *, std::vector<std::optional<std::string>>> passed; // by parameter; "" where calls disagree
        std::unordered_set<std::string> escapedNames, escapedKeys;                      // a declared function read as a value
        std::unordered_map<const Statements *, BodyUses> bodies;
    };

    // per call of an indexed function, the names passed to it; per local and parameter, the function binding it (the innermost
    // binding the name: one that captures it reads its parent's binding) and the calls it is passed to
    static CallUses CollectCallUses(const Statements &root, const CallIndex &calls) {
        CallUses out;
        std::vector<BodyUses *> functions{&out.bodies[&root]};
        const auto argumentName = [](const std::shared_ptr<Expression> &argument) -> std::string {
            std::string name;
            if (const auto id = NodeCast<IdentifierExpressionNode>(argument); id && id->identifier)
                name = id->identifier->name;
            else if (const auto member = NodeCast<MemberExpressionNode>(argument))
                if (const std::string *key = KeyOf(member->key))
                    name = ScopeAwareRenamer::LowerFirst(*key);
            if (!ScopeAwareRenamer::IsBareIdentifier(name) || IsAutoName(name) || ScopeAwareRenamer::IsGeneratedArgument(name) || name == "self" ||
                IsLoopName(name) || ScopeAwareRenamer::IsBuiltinGlobal(name))
                return "";
            return name;
        };
        const auto use = [&](const std::shared_ptr<Expression> &node) -> PassedUse * {
            const auto id = NodeCast<IdentifierExpressionNode>(node);
            if (!id || !id->identifier || (!IsAutoName(id->identifier->name) && !ScopeAwareRenamer::IsGeneratedArgument(id->identifier->name)))
                return nullptr;
            const std::string &name = id->identifier->name;
            size_t binder = functions.size() - 1;
            while (binder > 0 && functions[binder]->function->capturedNames.contains(name))
                --binder;
            BodyUses &body = *functions[binder];
            const auto [entry, inserted] = body.uses.try_emplace(name);
            if (inserted)
                body.order.push_back(name);
            return &entry->second;
        };
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (!node)
                return;
            if (const auto id = NodeCast<IdentifierExpressionNode>(node)) {
                if (PassedUse *found = use(node))
                    ++found->mentions;
                else if (id->identifier && calls.byName.contains(id->identifier->name))
                    out.escapedNames.insert(id->identifier->name);
                return;
            }
            if (const auto member = NodeCast<MemberExpressionNode>(node))
                if (const std::string *key = KeyOf(member->key); key && calls.byKey.contains(*key))
                    out.escapedKeys.insert(*key);
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                if (function->lpFunctionBody) {
                    BodyUses &body = out.bodies[&function->lpFunctionBody->body];
                    body.function = function.get();
                    functions.push_back(&body);
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
                    functions.pop_back();
                }
                return;
            }
            const auto target = calls.Resolve(node);
            if (!target) {
                ForEachSubExpression(node, expression);
                return;
            }
            const auto [entry, fresh] = out.passed.try_emplace(target->function);
            if (fresh)
                out.called.push_back(target->function);
            auto &names = entry->second;
            names.resize(std::max<size_t>(names.size(), std::max(target->function->argumentCount, 0)));
            const auto &arguments = ArgumentsOf(node);
            for (size_t at = 0; at < arguments.size(); ++at) {
                const int parameter = static_cast<int>(at) + target->shift;
                if (PassedUse *found = use(arguments[at]))
                    found->passedTo.emplace_back(target->function, parameter);
                std::string name = argumentName(arguments[at]);
                if (parameter < 0 || parameter >= static_cast<int>(names.size()) || name.empty())
                    continue;
                auto &slot = names[parameter];
                if (!slot)
                    slot = std::move(name);
                else if (*slot != name)
                    slot->clear();
            }
            // the callee is the call's target, not a read of the function as a value
            if (const auto call = NodeCast<CallExpressionNode>(node)) {
                if (const auto member = NodeCast<MemberExpressionNode>(call->callee))
                    expression(member->table);
                else if (!NodeCast<IdentifierExpressionNode>(call->callee))
                    expression(call->callee);
                for (const auto &argument : call->arguments)
                    expression(argument);
                for (const auto &ret : call->rets)
                    expression(ret);
                return;
            }
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) { ScopeAwareRenamer::ForEachPart(node, statement, expression); };
        for (const auto &node : root)
            statement(node);
        return out;
    }

    // forward: a parameter every call passing it a named value passes the same name takes that name; a function read as a
    // value has callers this cannot see
    static bool NameParametersFromCalls(Fission::ScopeMap &map, const CallUses &uses) {
        bool named = false;
        for (auto *function : uses.called) {
            const std::string &name = function->functionName;
            const size_t receiver = name.find_last_of(".:");
            if (receiver == std::string::npos ? uses.escapedNames.contains(name) : uses.escapedKeys.contains(name.substr(receiver + 1)))
                continue;
            std::vector<std::string_view> views;
            for (const auto &slot : uses.passed.at(function))
                views.emplace_back(slot ? std::string_view{*slot} : std::string_view{});
            named |= NameParameters(map, *function, &views, true);
        }
        return named;
    }

    // backward: a local or parameter whose every read passes it to one named parameter takes that name; a proposal is made once
    static std::unordered_map<const Statements *, Candidates>
    PassedOnCandidates(const std::unordered_map<const Statements *, BodyUses> &bodies, std::unordered_set<std::string> &proposed) {
        std::unordered_map<const Statements *, Candidates> out;
        for (const auto &[scope, body] : bodies)
            for (const auto &name : body.order) {
                const PassedUse &use = body.uses.at(name);
                const bool parameter = ScopeAwareRenamer::IsGeneratedArgument(name);
                // a local's one other mention is its declaration; a parameter's is outside the body
                if (use.passedTo.empty() || use.mentions != static_cast<int>(use.passedTo.size()) + (parameter ? 0 : 1))
                    continue;
                if (parameter && (!body.function || std::ranges::none_of(body.function->argumentsNames, [&](const auto &entry) {
                                      const auto id = entry.second ? NodeCast<IdentifierExpressionNode>(entry.second->argumentName) : nullptr;
                                      return id && id->identifier && id->identifier->name == name;
                                  })))
                    continue;
                std::string leaf = ParameterName(*use.passedTo.front().first, use.passedTo.front().second);
                for (size_t at = 1; at < use.passedTo.size() && !leaf.empty(); ++at)
                    if (ParameterName(*use.passedTo[at].first, use.passedTo[at].second) != leaf)
                        leaf.clear();
                if (leaf.empty() || !proposed.insert(std::to_string(reinterpret_cast<uintptr_t>(scope)) + ":" + name + ":" + leaf).second)
                    continue;
                out[scope].emplace_back(name, std::move(leaf));
            }
        return out;
    }

    // what a handler connected to a callback site is called and what its parameters are
    struct Connection {
        std::string handler;
        const std::vector<std::string_view> *parameters = nullptr;
    };
    struct Source {
        int count = 0;
        std::shared_ptr<Expression> value;
    };
    struct Sources {
        std::unordered_map<std::string, Source> byName;
        std::vector<std::string> order;
    };

    static bool IsAutoName(const std::string &name) {
        return ScopeAwareRenamer::IsCapturedPlaceholder(name) || (name.size() >= 2 && name[0] == 'v' && std::isdigit(static_cast<unsigned char>(name[1])));
    }

    static void Bump(Sources &sources, const std::string &name, const std::shared_ptr<Expression> &value) {
        if (!IsAutoName(name))
            return;
        const auto [entry, fresh] = sources.byName.try_emplace(name);
        if (fresh)
            sources.order.push_back(name);
        ++entry->second.count;
        entry->second.value = value;
    }

    static void CountSources(const std::shared_ptr<Statement> &statement, Sources &sources) {
        if (!statement)
            return;
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            const auto bind = [&](const std::vector<std::shared_ptr<Expression>> &rets) {
                for (const auto &ret : rets)
                    if (const auto id = NodeCast<IdentifierExpressionNode>(ret); id && id->identifier)
                        Bump(sources, id->identifier->name, rets.size() == 1 ? expression->expression : nullptr);
            };
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                bind(call->rets);
            else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression); method && method->bIsLocalDeclaration)
                bind(method->rets);
            return;
        }
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(declaration->identifier); id && id->identifier)
                Bump(sources, id->identifier->name, declaration->value);
            return;
        }
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(assignment->left); id && id->identifier)
                Bump(sources, id->identifier->name, assignment->right);
            return;
        }
        ForEachChildBlock(statement, [&](const Statements &body) {
            for (const auto &inner : body)
                CountSources(inner, sources);
        });
    }

    static std::string Key(const std::shared_ptr<Expression> &key) {
        if (const auto literal = AsLiteral<StringLiteralNode>(key))
            return literal->value;
        return "";
    }

    static bool IsMember(const std::shared_ptr<Expression> &expression, std::string_view table, std::string_view key) {
        const auto member = NodeCast<MemberExpressionNode>(expression);
        if (!member || Key(member->key) != key)
            return false;
        const auto owner = NodeCast<IdentifierExpressionNode>(member->table);
        return owner && owner->identifier && owner->identifier->name == table;
    }

    static bool IsDifference(const std::shared_ptr<Expression> &expression) {
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        return binary && binary->op == "-";
    }

    // one element of a collection: a constant-case key in camel case, a plural key in the singular
    static std::string ElementName(const std::shared_ptr<Expression> &collection) {
        std::string name;
        if (const auto member = NodeCast<MemberExpressionNode>(collection))
            name = Key(member->key);
        else if (const auto id = NodeCast<IdentifierExpressionNode>(collection); id && id->identifier && !IsAutoName(id->identifier->name))
            name = id->identifier->name;
        if (name.empty())
            return "";
        if (std::string constant = ScopeAwareRenamer::CamelFromConstant(name); !constant.empty()) {
            std::string singular = ScopeAwareRenamer::Singular(constant);
            return singular.empty() ? constant : singular;
        }
        return ScopeAwareRenamer::Singular(name);
    }

    // what a key finds in a table not named in the plural: `playerByName[k]` is a player, `damage[k]` an entry
    static std::string EntryName(const std::shared_ptr<Expression> &table) {
        const auto member = NodeCast<MemberExpressionNode>(table);
        const auto id = NodeCast<IdentifierExpressionNode>(table);
        const bool local = id && id->identifier && !id->identifier->bIsGlobal && !IsAutoName(id->identifier->name);
        std::string name = member ? Key(member->key) : local ? id->identifier->name : "";
        // an instance's children go by their own names
        if (name == "Parent")
            return "";
        if (std::string constant = ScopeAwareRenamer::CamelFromConstant(name); !constant.empty())
            name = std::move(constant);
        name = ScopeAwareRenamer::LowerFirst(name);
        if (name.size() < 3 || !ScopeAwareRenamer::IsBareIdentifier(name) || ScopeAwareRenamer::IsGeneratedArgument(name) || name == "self")
            return "";
        if (const size_t by = name.find("By"); by != std::string::npos && by + 2 < name.size() && std::isupper(static_cast<unsigned char>(name[by + 2]))) {
            const std::string of = name.substr(0, by), one = ScopeAwareRenamer::Singular(of);
            return one.empty() ? of : one;
        }
        return name + "Entry";
    }

    // `setmetatable(t, Class)`: what a class's constructors call its instance
    static bool IsInstanceCall(const CallExpressionNode &call) {
        const auto callee = NodeCast<IdentifierExpressionNode>(call.callee);
        return callee && callee->identifier && callee->identifier->bIsGlobal && callee->identifier->name == "setmetatable" && call.arguments.size() == 2 &&
               NodeCast<IdentifierExpressionNode>(call.arguments[1]);
    }

    // a copy of a field or child is called what that is, a copy of a local after the local
    static std::string CopyName(const std::shared_ptr<Expression> &original) {
        if (const auto id = NodeCast<IdentifierExpressionNode>(original))
            return id->identifier && !IsAutoName(id->identifier->name) && !ScopeAwareRenamer::IsGeneratedArgument(id->identifier->name)
                       ? id->identifier->name + "Clone"
                       : "";
        const std::string child = ChildLookupRenamer::ChildName(original);
        return child.empty() ? PropertyRenamer::Leaf(original) : child;
    }

    static std::string FromValue(const std::shared_ptr<Expression> &value) {
        // `get`/`Get` with one literal key names the result after the key
        const auto lookupLiteral = [](const std::vector<std::shared_ptr<Expression>> &arguments) -> std::string {
            if (arguments.size() != 1)
                return "";
            const auto literal = AsLiteral<StringLiteralNode>(arguments[0]);
            return literal && ScopeAwareRenamer::IsBareIdentifier(literal->value) ? ScopeAwareRenamer::LowerFirst(literal->value) : "";
        };
        if (const auto call = NodeCast<CallExpressionNode>(value)) {
            if (IsInstanceCall(*call))
                return "self";
            if (const auto member = NodeCast<MemberExpressionNode>(call->callee); member && (Key(member->key) == "get" || Key(member->key) == "Get"))
                return lookupLiteral(call->arguments);
            // the magnitude of a difference is a distance
            if (IsMember(call->callee, "vector", "magnitude") && call->arguments.size() == 1 && IsDifference(call->arguments[0]))
                return "distance";
            return ResultName(call->callee);
        }
        if (const auto method = NodeCast<NameCallExpressionNode>(value)) {
            const auto name = NodeCast<IdentifierExpressionNode>(method->callWhat);
            if (!name || !name->identifier)
                return "";
            if (name->identifier->name == "get" || name->identifier->name == "Get")
                return lookupLiteral(method->arguments);
            if (name->identifier->name == "Clone" && method->arguments.empty())
                return CopyName(method->calledOn);
            if (name->identifier->name == "Create")
                if (const auto service = NodeCast<IdentifierExpressionNode>(method->calledOn);
                    (service && service->identifier && service->identifier->name == "TweenService") ||
                    ChildLookupRenamer::ChildName(method->calledOn) == "TweenService")
                    return "tween";
            const auto signal = NodeCast<MemberExpressionNode>(method->calledOn);
            if (name->identifier->name == "Connect" || name->identifier->name == "Once" || name->identifier->name == "ConnectParallel")
                return "connection";
            // an event's Wait returns what the event passes its handlers
            if (const auto parameters = signal && name->identifier->name == "Wait" ? EventParameters(Key(signal->key)) : nullptr)
                return std::string{parameters->front()};
            // a question asked without arguments names its answer
            for (const std::string_view question : {"Is", "Has"})
                if (const std::string &asked = name->identifier->name; method->arguments.empty() && asked.size() > question.size() && asked.starts_with(question) &&
                                                                       std::isupper(static_cast<unsigned char>(asked[question.size()])))
                    return ScopeAwareRenamer::LowerFirst(asked);
            return "";
        }
        if (const auto member = NodeCast<MemberExpressionNode>(value); member && Key(member->key) == "Magnitude" && IsDifference(member->table))
            return "distance";
        // an element read out of a named collection
        if (const auto index = NodeCast<IndexExpressionNode>(value); index && !AsLiteral<StringLiteralNode>(index->right)) {
            const std::string element = ElementName(index->left);
            return element.empty() && !AsLiteral<NumberLiteralNode>(index->right) ? EntryName(index->left) : element;
        }
        return "";
    }

    // whether the one value of `name` is a table made there, given a metatable or not
    static bool HoldsNewTable(const Sources &sources, const std::string &name) {
        const auto source = sources.byName.find(name);
        if (source == sources.byName.end() || source->second.count != 1)
            return false;
        const auto call = NodeCast<CallExpressionNode>(source->second.value);
        const auto callee = call && call->arguments.size() == 2 ? NodeCast<IdentifierExpressionNode>(call->callee) : nullptr;
        const bool based = callee && callee->identifier && callee->identifier->bIsGlobal && callee->identifier->name == "setmetatable";
        return AsLiteral<TableLiteralNode>(based ? call->arguments[0] : source->second.value) != nullptr;
    }

    // `t.__index = t`: the instances of a class look their methods up in it
    static void ClassTables(const Statements &scope, const Sources &sources, Candidates &candidates) {
        for (const auto &statement : scope) {
            const auto assignment = NodeCast<AssignmentStatementNode>(statement);
            const auto member = assignment ? NodeCast<MemberExpressionNode>(assignment->left) : nullptr;
            const auto owner = member && Key(member->key) == "__index" ? NodeCast<IdentifierExpressionNode>(member->table) : nullptr;
            const auto value = owner ? NodeCast<IdentifierExpressionNode>(assignment->right) : nullptr;
            if (value && value->identifier && owner->identifier && owner->identifier->name == value->identifier->name &&
                ScopeAwareRenamer::IsAutoName(value->identifier->name) && HoldsNewTable(sources, value->identifier->name))
                candidates.emplace_back(value->identifier->name, "class");
        }
    }

    // a table the chunk declares, gives functions to and returns is its module
    static void ModuleTable(const Statements &scope, const Sources &sources, Candidates &candidates) {
        std::shared_ptr<Statement> last;
        for (auto at = scope.rbegin(); at != scope.rend() && !last; ++at)
            last = *at;
        const auto ret = NodeCast<ReturnStatementNode>(last);
        if (!ret || ret->returnValues.size() != 1)
            return;
        std::shared_ptr<Expression> returned = ret->returnValues[0];
        if (const auto call = NodeCast<CallExpressionNode>(returned); call && IsMember(call->callee, "table", "freeze") && call->arguments.size() == 1)
            returned = call->arguments[0];
        const auto id = NodeCast<IdentifierExpressionNode>(returned);
        if (!id || !id->identifier)
            return;
        const std::string &name = id->identifier->name;
        if (!HoldsNewTable(sources, name))
            return;
        const bool hasMethods = std::ranges::any_of(scope, [&](const std::shared_ptr<Statement> &statement) {
            const auto function = NodeCast<FunctionDeclarationNode>(statement);
            return function && function->functionName.size() > name.size() && function->functionName.starts_with(name) &&
                   (function->functionName[name.size()] == '.' || function->functionName[name.size()] == ':');
        });
        if (hasMethods)
            candidates.emplace_back(name, "module");
    }

    // a parameter read once, as a table constructor field's value, takes the field's name
    static void FieldParameters(const Statements &scope, Candidates &candidates) {
        struct Mentions {
            std::unordered_map<std::string, int> counts;
            void insert(const std::string &name) {
                if (ScopeAwareRenamer::IsGeneratedArgument(name))
                    ++counts[name];
            }
        } mentioned;
        for (const auto &statement : scope)
            ScopeAwareRenamer::CollectIdentifierNames(statement, mentioned);
        const auto &mentions = mentioned.counts;
        if (mentions.empty())
            return;
        std::unordered_set<std::string> proposed;
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Expression> &)> fields = [&](const std::shared_ptr<Expression> &expression) {
            if (const auto table = AsLiteral<TableLiteralNode>(expression))
                for (const auto &entry : table->expressions)
                    if (const auto field = NodeCast<BinaryExpressionNode>(entry); field && field->op == "=")
                        if (const auto key = NodeCast<IdentifierExpressionNode>(field->left); key && key->identifier)
                            if (const auto read = NodeCast<IdentifierExpressionNode>(field->right); read && read->identifier) {
                                const std::string &name = read->identifier->name;
                                if (const auto found = mentions.find(name); found != mentions.end() && found->second == 1 && proposed.insert(name).second)
                                    candidates.emplace_back(name, ScopeAwareRenamer::LowerFirst(key->identifier->name));
                            }
            ForEachSubExpression(expression, fields);
        };
        std::function<void(const std::shared_ptr<Statement> &)> walk = [&](const std::shared_ptr<Statement> &statement) {
            ForEachStatementExpression(statement, fields);
            ForEachChildBlock(statement, [&](const Statements &body) {
                for (const auto &inner : body)
                    walk(inner);
            });
        };
        for (const auto &statement : scope)
            walk(statement);
    }

    // what the Roblox engine API calls each parameter of an event's handlers
    static const std::vector<std::string_view> *EventParameters(std::string_view event) {
        static const std::unordered_map<std::string_view, std::vector<std::string_view>> kEvents = {
            {"PlayerAdded", {"player"}},
            {"PlayerRemoving", {"player"}},
            {"CharacterAdded", {"character"}},
            {"CharacterRemoving", {"character"}},
            {"CharacterAppearanceLoaded", {"character"}},
            {"Chatted", {"message", "recipient"}},
            {"Touched", {"otherPart"}},
            {"ChildAdded", {"child"}},
            {"ChildRemoved", {"child"}},
            {"DescendantAdded", {"descendant"}},
            {"DescendantRemoving", {"descendant"}},
            {"AncestryChanged", {"child", "parent"}},
            {"AttributeChanged", {"attribute"}},
            {"Heartbeat", {"deltaTime"}},
            {"RenderStepped", {"deltaTime"}},
            {"Stepped", {"time", "deltaTime"}},
            {"PreSimulation", {"deltaTimeSim"}},
            {"PostSimulation", {"deltaTimeSim"}},
            {"PreAnimation", {"deltaTimeSim"}},
            {"PreRender", {"deltaTimeRender"}},
            {"InputBegan", {"input", "gameProcessedEvent"}},
            {"InputEnded", {"input", "gameProcessedEvent"}},
            {"InputChanged", {"input", "gameProcessedEvent"}},
            {"TouchStarted", {"touch", "gameProcessedEvent"}},
            {"TouchMoved", {"touch", "gameProcessedEvent"}},
            {"OnServerEvent", {"player"}},
            {"Triggered", {"playerWhoTriggered"}},
            {"TriggerEnded", {"playerWhoTriggered"}},
            {"MouseClick", {"playerWhoClicked"}},
            {"RightMouseClick", {"playerWhoClicked"}},
            {"MouseHoverEnter", {"playerWhoHovered"}},
            {"MouseHoverLeave", {"playerWhoHovered"}},
            {"HealthChanged", {"health"}},
            {"Running", {"speed"}},
            {"StateChanged", {"old", "new"}},
            {"MoveToFinished", {"reached"}},
            {"AnimationPlayed", {"animationTrack"}},
            {"Equipped", {"mouse"}},
            {"Activated", {"inputObject", "clickCount"}},
            {"FocusLost", {"enterPressed", "inputThatCausedFocusLoss"}},
            {"Completed", {"playbackState"}},
            {"KeyframeReached", {"keyframeName"}},
        };
        const auto found = kEvents.find(event);
        return found == kEvents.end() ? nullptr : &found->second;
    }

    // the argument a method call hands a callback, with the name and parameters of a handler for it
    static std::optional<std::pair<size_t, Connection>> CallbackOf(const NameCallExpressionNode &call) {
        using Site = std::pair<size_t, Connection>;
        const auto method = NodeCast<IdentifierExpressionNode>(call.callWhat);
        if (!method || !method->identifier)
            return std::nullopt;
        const std::string &name = method->identifier->name;
        if (name == "BindAction" || name == "BindActionAtPriority" || name == "BindToRenderStep") {
            static const std::vector<std::string_view> kAction = {"actionName", "inputState", "inputObject"};
            static const std::vector<std::string_view> kStep = {"deltaTime"};
            const size_t at = name == "BindToRenderStep" ? 2 : 1;
            if (call.arguments.size() <= at)
                return std::nullopt;
            return Site{at, {"", name == "BindToRenderStep" ? &kStep : &kAction}};
        }
        if ((name != "Connect" && name != "Once" && name != "ConnectParallel") || call.arguments.size() != 1)
            return std::nullopt;
        if (const auto signal = NodeCast<NameCallExpressionNode>(call.calledOn)) {
            // a property or attribute changed signal passes nothing
            const auto getter = NodeCast<IdentifierExpressionNode>(signal->callWhat);
            const auto key = signal->arguments.size() == 1 ? AsLiteral<StringLiteralNode>(signal->arguments[0]) : nullptr;
            if (!getter || !getter->identifier || !key || !ScopeAwareRenamer::IsBareIdentifier(key->value) ||
                (getter->identifier->name != "GetPropertyChangedSignal" && getter->identifier->name != "GetAttributeChangedSignal"))
                return std::nullopt;
            return Site{0, {"on" + UpperFirst(key->value) + "Changed", nullptr}};
        }
        const auto member = NodeCast<MemberExpressionNode>(call.calledOn);
        const std::string event = member ? Key(member->key) : "";
        if (!ScopeAwareRenamer::IsBareIdentifier(event))
            return std::nullopt;
        const bool on = event.size() > 2 && event.starts_with("On") && std::isupper(static_cast<unsigned char>(event[2]));
        return Site{0, {"on" + UpperFirst(on ? event.substr(2) : event), EventParameters(event)}};
    }

    static std::string UpperFirst(std::string name) {
        if (!name.empty())
            name[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(name[0])));
        return name;
    }

    // renames each positional parameter to the name at its position, unless the function already mentions that name
    // `method`: names line up with a `T:f` declaration's parameters after `self`
    static bool NameParameters(
        Fission::ScopeMap &map, FunctionDeclarationNode &function, const std::vector<std::string_view> *names, bool method = false
    ) {
        const auto id = map.FunctionOf(&function);
        if (!names || !id || !function.lpFunctionBody || (!method && function.functionName.find(':') != std::string::npos))
            return false;
        const auto parameters = ParametersOf(function);
        const Fission::ScopeMap::Span whole{map.Functions()[*id].begin, map.Functions()[*id].end};
        bool named = false;
        for (size_t at = 0; at < names->size() && at < parameters.size(); ++at) {
            const std::string to{(*names)[at]};
            const uint32_t parameter = map.Of(parameters[at]);
            if (to.empty() || parameter == Fission::ScopeMap::kNone || !ScopeAwareRenamer::IsGeneratedArgument(map.Bindings()[parameter].name) ||
                map.Spells(to, whole))
                continue;
            named |= map.Rename(parameter, to);
        }
        return named;
    }

    // by position; null where the lifter left none
    static std::vector<std::shared_ptr<Expression>> ParametersOf(const FunctionDeclarationNode &function) {
        std::vector<std::pair<int32_t, std::shared_ptr<Expression>>> found;
        for (const auto &[at, argument] : function.argumentsNames)
            found.emplace_back(at, argument ? argument->argumentName : nullptr);
        std::ranges::sort(found, {}, [](const auto &entry) { return entry.first; });
        std::vector<std::shared_ptr<Expression>> parameters;
        for (auto &entry : found)
            parameters.push_back(std::move(entry.second));
        return parameters;
    }

    static void NameComparator(Fission::ScopeMap &map, const FunctionDeclarationNode &comparator) {
        const auto id = map.FunctionOf(&comparator);
        const auto parameters = ParametersOf(comparator);
        if (!id || parameters.size() != 2)
            return;
        const Fission::ScopeMap::Span whole{map.Functions()[*id].begin, map.Functions()[*id].end};
        constexpr const char *kSides[] = {"a", "b"};
        for (size_t side = 0; side < 2; ++side) {
            const uint32_t parameter = map.Of(parameters[side]);
            if (parameter == Fission::ScopeMap::kNone || !ScopeAwareRenamer::IsGeneratedArgument(map.Bindings()[parameter].name) ||
                map.Spells(kSides[side], whole) || !map.CanRename(parameter, kSides[side]))
                return;
        }
        for (size_t side = 0; side < 2; ++side)
            map.Rename(map.Of(parameters[side]), kSides[side]);
    }

    // the function literals given to `table.sort`
    static std::vector<const FunctionDeclarationNode *> Comparators(const Statements &root) {
        std::vector<const FunctionDeclarationNode *> found;
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (const auto *call = NodeAs<CallExpressionNode>(node); call && IsMember(call->callee, "table", "sort") && call->arguments.size() == 2)
                if (const auto *function = NodeAs<FunctionDeclarationNode>(call->arguments[1]))
                    found.push_back(function);
            if (const auto *function = NodeAs<FunctionDeclarationNode>(node); function && function->lpFunctionBody)
                for (const auto &inner : function->lpFunctionBody->body)
                    statement(inner);
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) { ScopeAwareRenamer::ForEachPart(node, statement, expression); };
        for (const auto &node : root)
            statement(node);
        return found;
    }
};
