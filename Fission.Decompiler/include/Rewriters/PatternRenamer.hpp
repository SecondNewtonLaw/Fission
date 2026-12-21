//
// Created by Dottik on 20/12/2026.
//

// Names locals from the shape of the one value they hold or the one place they are read.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <cctype>
#include <functional>
#include <memory>
#include <optional>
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
        for (const auto &name : sources.order)
            if (const auto &source = sources.byName.at(name); source.count == 1 && source.value)
                if (std::string named = FromValue(source.value); !named.empty())
                    candidates.emplace_back(name, std::move(named));
        if (chunk)
            ModuleTable(scope, sources, candidates);
        FieldParameters(scope, candidates);
        return candidates;
    }

    // a `table.sort` comparator's two parameters are `a` and `b`
    static void NameComparators(const Statements &root) {
        for (const auto &statement : root)
            VisitStatement(statement);
    }

    // Roblox handlers: parameters as the engine API names what is passed, a generated function connected to one event `on<Event>`
    static void NameEventHandlers(const Statements &root) {
        std::vector<std::string> order;
        std::unordered_map<std::string, std::optional<Connection>> connected; // nullopt once two connections disagree
        std::unordered_map<std::string, std::vector<FunctionDeclarationNode *>> declared;
        std::unordered_set<std::string> used;
        const auto connect = [&](const std::shared_ptr<Expression> &argument, const Connection &connection) {
            if (const auto handler = NodeCast<FunctionDeclarationNode>(argument)) {
                NameParameters(*handler, connection.parameters);
                return;
            }
            const auto id = NodeCast<IdentifierExpressionNode>(argument);
            if (!id || !id->identifier)
                return;
            const auto [entry, fresh] = connected.try_emplace(id->identifier->name, connection);
            if (fresh)
                order.push_back(id->identifier->name);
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
                declared[function->functionName].push_back(function.get());
                used.insert(function->functionName.substr(0, function->functionName.find_first_of(".:")));
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
            }
            if (const auto declaration = NodeCast<VariableDeclarationNode>(node))
                if (const auto id = NodeCast<IdentifierExpressionNode>(declaration->identifier); id && id->identifier)
                    if (const auto function = NodeCast<FunctionDeclarationNode>(declaration->value))
                        declared[id->identifier->name].push_back(function.get());
            if (const auto assignment = NodeCast<AssignmentStatementNode>(node))
                if (const auto member = NodeCast<MemberExpressionNode>(assignment->left); member && Key(member->key) == "OnServerInvoke")
                    if (const auto callback = NodeCast<FunctionDeclarationNode>(assignment->right)) {
                        static const std::vector<std::string_view> kInvoker = {"player"};
                        NameParameters(*callback, &kInvoker);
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
        for (const auto &name : order) {
            const auto &connection = connected.at(name);
            const auto found = declared.find(name);
            if (!connection || found == declared.end() || found->second.size() != 1)
                continue;
            NameParameters(*found->second.front(), connection->parameters);
            if (!name.starts_with("anon_") || connection->handler.empty() || used.contains(connection->handler))
                continue;
            for (const auto &node : root)
                ScopeAwareRenamer::RenameInStatement(node, name, connection->handler);
            used.insert(connection->handler);
        }
    }

    // a parameter every call of a local function passes the same named value takes that value's name
    static void NameParametersFromCalls(const Statements &root) {
        struct Callee {
            FunctionDeclarationNode *function = nullptr;
            int declarations = 0;
            bool escapes = false, called = false;
            std::vector<std::string> arguments; // "" where calls disagree or pass no name
        };
        std::vector<std::string> order;
        std::unordered_map<std::string, Callee> callees;
        const auto callee = [&](const std::string &name) -> Callee & {
            const auto [entry, fresh] = callees.try_emplace(name);
            if (fresh)
                order.push_back(name);
            return entry->second;
        };
        const auto argumentName = [](const std::shared_ptr<Expression> &argument) -> std::string {
            std::string name;
            if (const auto id = NodeCast<IdentifierExpressionNode>(argument); id && id->identifier)
                name = id->identifier->name;
            else if (const auto member = NodeCast<MemberExpressionNode>(argument))
                name = ScopeAwareRenamer::LowerFirst(Key(member->key));
            if (!ScopeAwareRenamer::IsBareIdentifier(name) || IsAutoName(name) || IsArgName(name) || name == "self" || ScopeAwareRenamer::IsBuiltinGlobal(name))
                return "";
            return name;
        };
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        std::function<void(const std::shared_ptr<Statement> &)> statement;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (!node)
                return;
            if (const auto id = NodeCast<IdentifierExpressionNode>(node)) {
                if (id->identifier)
                    callee(id->identifier->name).escapes = true;
                return;
            }
            if (const auto call = NodeCast<CallExpressionNode>(node))
                if (const auto target = NodeCast<IdentifierExpressionNode>(call->callee); target && target->identifier) {
                    auto &entry = callee(target->identifier->name);
                    std::vector<std::string> names;
                    for (const auto &argument : call->arguments)
                        names.push_back(argumentName(argument));
                    if (!entry.called)
                        entry.arguments = std::move(names);
                    else
                        for (size_t at = 0; at < entry.arguments.size(); ++at)
                            if (at >= names.size() || names[at] != entry.arguments[at])
                                entry.arguments[at].clear();
                    entry.called = true;
                    for (const auto &argument : call->arguments)
                        expression(argument);
                    for (const auto &ret : call->rets)
                        expression(ret);
                    return;
                }
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
                return;
            }
            ForEachSubExpression(node, expression);
        };
        statement = [&](const std::shared_ptr<Statement> &node) {
            if (!node)
                return;
            if (const auto function = NodeCast<FunctionDeclarationNode>(node)) {
                if (function->bIsLocalDeclaration && ScopeAwareRenamer::IsBareIdentifier(function->functionName)) {
                    auto &entry = callee(function->functionName);
                    entry.function = function.get();
                    ++entry.declarations;
                }
                if (function->lpFunctionBody)
                    for (const auto &inner : function->lpFunctionBody->body)
                        statement(inner);
                return;
            }
            ForEachStatementExpression(node, expression);
            ForEachChildBlock(node, [&](const Statements &body) {
                for (const auto &inner : body)
                    statement(inner);
            });
        };
        for (const auto &node : root)
            statement(node);
        for (const auto &name : order)
            if (const auto &entry = callees.at(name); entry.function && entry.declarations == 1 && entry.called && !entry.escapes) {
                const std::vector<std::string_view> names(entry.arguments.begin(), entry.arguments.end());
                NameParameters(*entry.function, &names);
            }
    }

  private:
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

    // a parameter the lifter named by position (`arg<n>`, `arg<n>_<m>`)
    static bool IsArgName(const std::string &name) {
        if (name.size() < 4 || !name.starts_with("arg") || !std::isdigit(static_cast<unsigned char>(name[3])))
            return false;
        for (size_t at = 3; at < name.size(); ++at)
            if (!std::isdigit(static_cast<unsigned char>(name[at])) && name[at] != '_')
                return false;
        return true;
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

    static std::string FromValue(const std::shared_ptr<Expression> &value) {
        // `get`/`Get` with one literal key names the result after the key
        const auto lookupLiteral = [](const std::vector<std::shared_ptr<Expression>> &arguments) -> std::string {
            if (arguments.size() != 1)
                return "";
            const auto literal = AsLiteral<StringLiteralNode>(arguments[0]);
            return literal && ScopeAwareRenamer::IsBareIdentifier(literal->value) ? ScopeAwareRenamer::LowerFirst(literal->value) : "";
        };
        if (const auto call = NodeCast<CallExpressionNode>(value)) {
            if (const auto member = NodeCast<MemberExpressionNode>(call->callee); member && (Key(member->key) == "get" || Key(member->key) == "Get"))
                return lookupLiteral(call->arguments);
            // the magnitude of a difference is a distance
            if (IsMember(call->callee, "vector", "magnitude") && call->arguments.size() == 1 && IsDifference(call->arguments[0]))
                return "distance";
            return "";
        }
        if (const auto method = NodeCast<NameCallExpressionNode>(value)) {
            const auto name = NodeCast<IdentifierExpressionNode>(method->callWhat);
            if (!name || !name->identifier)
                return "";
            if (name->identifier->name == "get" || name->identifier->name == "Get")
                return lookupLiteral(method->arguments);
            const auto signal = NodeCast<MemberExpressionNode>(method->calledOn);
            if (name->identifier->name == "Connect" || name->identifier->name == "Once" || name->identifier->name == "ConnectParallel")
                return "connection";
            // an event's Wait returns what the event passes its handlers
            if (const auto parameters = signal && name->identifier->name == "Wait" ? EventParameters(Key(signal->key)) : nullptr)
                return std::string{parameters->front()};
            return "";
        }
        if (const auto member = NodeCast<MemberExpressionNode>(value); member && Key(member->key) == "Magnitude" && IsDifference(member->table))
            return "distance";
        // an element read out of a named collection, with or without an `or` fallback
        std::shared_ptr<Expression> element = value;
        if (const auto binary = NodeCast<BinaryExpressionNode>(value); binary && binary->op == "or")
            element = binary->left;
        if (const auto index = NodeCast<IndexExpressionNode>(element); index && !AsLiteral<StringLiteralNode>(index->right))
            return ElementName(index->left);
        return "";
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
        const auto source = sources.byName.find(name);
        if (source == sources.byName.end() || source->second.count != 1 || !AsLiteral<TableLiteralNode>(source->second.value))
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
                if (IsArgName(name))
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

    // renames each positional parameter to the name at its position, unless the body already mentions that name
    static void NameParameters(FunctionDeclarationNode &function, const std::vector<std::string_view> *names) {
        if (!names || !function.lpFunctionBody || function.functionName.find(':') != std::string::npos)
            return;
        std::vector<std::pair<int32_t, std::shared_ptr<FunctionArgumentExpression>>> parameters(function.argumentsNames.begin(), function.argumentsNames.end());
        std::ranges::sort(parameters, {}, &std::pair<int32_t, std::shared_ptr<FunctionArgumentExpression>>::first);
        std::unordered_set<std::string> used;
        ScopeAwareRenamer::CollectIdentifierNames(function.lpFunctionBody, used);
        for (const auto &[_, parameter] : parameters)
            if (const auto id = parameter ? NodeCast<IdentifierExpressionNode>(parameter->argumentName) : nullptr; id && id->identifier)
                used.insert(id->identifier->name);
        for (size_t at = 0; at < names->size() && at < parameters.size(); ++at) {
            const auto id = parameters[at].second ? NodeCast<IdentifierExpressionNode>(parameters[at].second->argumentName) : nullptr;
            if (!id || !id->identifier || !IsArgName(id->identifier->name))
                continue;
            const std::string from = id->identifier->name, to{(*names)[at]};
            if (to.empty() || !used.insert(to).second)
                continue;
            ScopeAwareRenamer::RenameInStatement(function.lpFunctionBody, from, to);
            ScopeAwareRenamer::RenameInExpression(parameters[at].second->argumentName, from, to);
        }
    }

    static void NameComparator(const CallExpressionNode &call) {
        if (!IsMember(call.callee, "table", "sort") || call.arguments.size() != 2)
            return;
        const auto function = NodeCast<FunctionDeclarationNode>(call.arguments[1]);
        if (!function || !function->lpFunctionBody || function->argumentsNames.size() != 2)
            return;
        std::vector<std::pair<int32_t, std::shared_ptr<FunctionArgumentExpression>>> parameters(function->argumentsNames.begin(), function->argumentsNames.end());
        std::ranges::sort(parameters, {}, &std::pair<int32_t, std::shared_ptr<FunctionArgumentExpression>>::first);
        std::vector<std::string> from;
        for (const auto &[_, parameter] : parameters) {
            const auto id = parameter ? NodeCast<IdentifierExpressionNode>(parameter->argumentName) : nullptr;
            if (!id || !id->identifier || !IsArgName(id->identifier->name))
                return;
            from.push_back(id->identifier->name);
        }
        std::unordered_set<std::string> used;
        ScopeAwareRenamer::CollectIdentifierNames(function->lpFunctionBody, used);
        if (used.contains("a") || used.contains("b"))
            return;
        constexpr const char *kSides[] = {"a", "b"};
        for (size_t side = 0; side < 2; ++side) {
            ScopeAwareRenamer::RenameInStatement(function->lpFunctionBody, from[side], kSides[side]);
            ScopeAwareRenamer::RenameInExpression(parameters[side].second->argumentName, from[side], kSides[side]);
        }
    }

    static void VisitExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto call = NodeCast<CallExpressionNode>(expression))
            NameComparator(*call);
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression); function && function->lpFunctionBody)
            for (const auto &statement : function->lpFunctionBody->body)
                VisitStatement(statement);
        ForEachSubExpression(expression, [](const std::shared_ptr<Expression> &child) { VisitExpression(child); });
    }

    static void VisitStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
            for (const auto &inner : function->lpFunctionBody->body)
                VisitStatement(inner);
        ForEachStatementExpression(statement, [](const std::shared_ptr<Expression> &expression) { VisitExpression(expression); });
        ForEachChildBlock(statement, [](const Statements &body) {
            for (const auto &inner : body)
                VisitStatement(inner);
        });
    }
};
