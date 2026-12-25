//
// Created by Dottik on 24/12/2026.
//

#include "Analysis/TypeInferer.hpp"

#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Analysis/RobloxTypeInferer.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ParameterRenamer.hpp"

#include <boost/unordered/unordered_flat_map.hpp>

#include <algorithm>
#include <cctype>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using Node = std::shared_ptr<Expression>;
using Body = std::vector<std::shared_ptr<Statement>>;
using Fission::ScopeMap;

static constexpr uint32_t kNone = ScopeMap::kNone;
static constexpr std::string_view kFunction = "((...any) -> ...any)";
static constexpr std::string_view kList = "{ any }";
// a table with fields, which nothing here can write as a type
static constexpr std::string_view kRecord = "table";
// a table that shows neither fields nor items
static constexpr std::string_view kTable = "{}";

static bool IsTable(const std::string_view type) { return type == kRecord || type.starts_with('{'); }
static bool IsFunction(const std::string_view type) { return type.find("->") != std::string_view::npos; }
static bool IsEngineType(const std::string_view type) { return !type.empty() && std::isupper(static_cast<unsigned char>(type.front())); }

namespace Fission {

    // What a place may hold, as far as the program shows. Grows only.
    struct HeldType {
        std::vector<std::string> types;
        bool nil = false;
        bool unknown = false;

        [[nodiscard]] bool Empty() const { return types.empty() && !nil && !unknown; }
        [[nodiscard]] bool Is(const std::string_view type) const { return !nil && !unknown && types.size() == 1 && types.front() == type; }
        // the one type it is but for nil
        [[nodiscard]] const std::string *Only() const { return !unknown && types.size() == 1 ? &types.front() : nullptr; }

        // `type` as annotations spell it
        bool Add(const std::string_view type) {
            if (const auto bar = type.find(" | "); bar != std::string_view::npos && !IsFunction(type)) {
                const bool first = Add(type.substr(0, bar));
                return Add(type.substr(bar + 3)) || first;
            }
            if (type.ends_with('?')) {
                const bool first = !std::exchange(nil, true);
                return Add(type.substr(0, type.size() - 1)) || first;
            }
            if (type.empty() || type == "any" || type == "unknown")
                return !std::exchange(unknown, true);
            if (type == "nil")
                return !std::exchange(nil, true);
            const auto alike = std::ranges::find_if(types, [&](const std::string &held) {
                return held == type || (IsTable(held) && IsTable(type)) || (IsFunction(held) && IsFunction(type));
            });
            if (alike == types.end()) {
                if (types.size() == 8)
                    return !std::exchange(unknown, true);
                types.emplace_back(type);
                return true;
            }
            if (*alike == type || type == kTable || *alike == kRecord)
                return false;
            const std::string_view joined = IsFunction(type) ? kFunction : *alike == kTable || type == kRecord ? type : kList;
            if (*alike == joined)
                return false;
            *alike = joined;
            return true;
        }

        bool Join(const HeldType &other) {
            bool grew = (other.nil && !nil) || (other.unknown && !unknown);
            nil |= other.nil;
            unknown |= other.unknown;
            for (const auto &type : other.types)
                grew |= Add(type);
            return grew;
        }

        static HeldType Of(const std::string_view type) {
            HeldType held;
            held.Add(type);
            return held;
        }
        static HeldType Unknown() { return Of("any"); }
    };

    // What the places that read a variable ask of its value, or tell about it.
    struct VariableUses {
        // the types operations on it require, or compare it with
        HeldType asked;
        // one of them does not take nil
        bool plain = false;
        bool nilTested = false, truthTested = false;
        // `type(x)` is asked, so it may be anything
        bool typeTested = false;
        // in arithmetic a vector could be in as well
        bool scaled = false;
        // concatenated, which a number can be as well as a string
        bool joined = false;
        // its length is taken or a method that strings have too is called on it
        bool sized = false;
        // a field of it is named
        bool fields = false;
        // written with something its old value has no part in, after which a use tells nothing of what came in
        bool replaced = false;
        uint32_t tests = 0;
    };

} // namespace Fission

using Fission::HeldType;
using Fission::VariableUses;

static std::optional<std::string> NameOf(const Node &expression) {
    if (const auto *name = NodeAs<IdentifierExpressionNode>(expression); name && name->identifier)
        return name->identifier->name;
    if (const auto *name = NodeAs<Identifier>(expression))
        return name->name;
    return std::nullopt;
}

static std::optional<std::string> KeyOf(const Node &key) {
    if (const auto text = AsLiteral<StringLiteralNode>(key))
        return text->value;
    return NameOf(key);
}

static Node MakeTypeAnnotation(const std::string &type) { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(type)); }

static bool IsArithmetic(const std::string_view op) { return op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^"; }
static bool IsComparison(const std::string_view op) { return op == "<" || op == ">" || op == "<=" || op == ">=" || op == "==" || op == "~="; }

// `library.function`
static std::optional<std::pair<std::string, std::string>> LibraryCallee(const Node &callee) {
    if (const auto *member = NodeAs<MemberExpressionNode>(callee)) {
        const auto library = NameOf(member->table), function = KeyOf(member->key);
        return library && function ? std::optional{std::pair{*library, *function}} : std::nullopt;
    }
    if (const auto path = NameOf(callee); path && std::ranges::count(*path, '.') == 1)
        return std::pair{path->substr(0, path->find('.')), path->substr(path->find('.') + 1)};
    return std::nullopt;
}

// a vector, CFrame or other value whose arithmetic is not on numbers; `depth` keeps a long operator chain linear to type
static bool HoldsEngineValue(const Node &expression, const int depth = 6) {
    if (AsLiteral<VectorNode>(expression))
        return true;
    if (const auto *unary = NodeAs<UnaryExpressionNode>(expression))
        return unary->op == "-" && depth > 0 && HoldsEngineValue(unary->operand, depth - 1);
    if (const auto *binary = NodeAs<BinaryExpressionNode>(expression))
        return depth > 0 && IsArithmetic(binary->op) && (HoldsEngineValue(binary->left, depth - 1) || HoldsEngineValue(binary->right, depth - 1));
    if (const auto *call = NodeAs<CallExpressionNode>(expression)) {
        const auto callee = LibraryCallee(call->callee);
        if (!callee)
            return false;
        if (callee->first == "vector")
            return callee->second != "magnitude" && callee->second != "dot" && callee->second != "angle";
        const auto type = RobloxTypeInferer::LibraryFunctionType(callee->first, callee->second);
        return type && IsEngineType(*type);
    }
    // datatype-valued members under the names the engine gives them
    static const std::unordered_set<std::string_view> members = {
        "CFrame",
        "WorldCFrame",
        "Position",
        "WorldPosition",
        "LookVector",
        "RightVector",
        "UpVector",
        "XVector",
        "YVector",
        "ZVector",
        "Unit",
        "MoveDirection",
        "AbsolutePosition",
        "AbsoluteSize",
        "ViewportSize",
        "AssemblyLinearVelocity",
        "AssemblyAngularVelocity"
    };
    const auto *member = NodeAs<MemberExpressionNode>(expression);
    const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
    return key && members.contains(key->value);
}

// The type a standard library function requires of its argument at `index`, when it requires one.
static std::string_view LibraryParameterType(const std::string_view library, const std::string_view function, const size_t index) {
    if (library == "math" || library == "bit32")
        return "number";
    if (library == "string") {
        if (function == "char")
            return "number";
        if (index == 0)
            return "string";
        if (function == "rep" || function == "sub" || function == "byte")
            return "number";
        if (function == "find" || function == "match" || function == "gmatch" || function == "gsub" || function == "split")
            return index == 1 ? "string" : "";
        return "";
    }
    if (library == "buffer") {
        if (function == "create")
            return "number";
        if (function == "fromstring")
            return "string";
        if (index == 0)
            return "buffer";
        if (function == "copy")
            return index == 2 ? "buffer" : "number";
        if (function == "writestring")
            return index == 2 ? "string" : "number";
        if (function.starts_with("read") || function.starts_with("write") || function == "fill")
            return "number";
        return "";
    }
    if (library == "table") {
        if (function == "create")
            return index == 0 ? "number" : "";
        if (function == "pack")
            return "";
        if (index == 0)
            return function == "clone" || function == "freeze" || function == "isfrozen" || function == "clear" ? kTable : kList;
        if (function == "concat")
            return index == 1 ? "string" : "number";
        if (function == "remove" || function == "unpack")
            return "number";
    }
    return "";
}

// The type a Roblox datatype constructor or global library requires of its argument at `index` of `count`.
static std::string_view RobloxParameterType(const std::string_view library, const std::string_view function, const size_t index, const size_t count) {
    if (library == "Instance" && function == "new")
        return index == 0 ? "string" : "";
    if (library == "CFrame" && (function == "new" || function == "lookAt"))
        return count <= 3 && (function == "lookAt" || count < 3) ? "Vector3" : "number";
    if ((library == "Vector3" || library == "Vector2" || library == "UDim" || library == "UDim2" || library == "Color3") &&
        (function == "new" || function == "fromRGB" || function == "fromHSV" || function == "fromOffset" || function == "fromScale"))
        return "number";
    if (library == "CFrame" && (function == "Angles" || function == "fromEulerAnglesXYZ" || function == "fromEulerAnglesYXZ" || function == "fromOrientation"))
        return "number";
    if (library == "TweenInfo" && function == "new")
        return index == 0 || index == 3 || index == 5 ? "number" : index == 4 ? "boolean" : "";
    if (library == "task" && (function == "wait" || function == "delay"))
        return index == 0 ? "number" : "";
    return "";
}

static bool IsStringMethod(const std::string_view name) {
    static const std::unordered_set<std::string_view> names = {
        "byte", "find", "format", "gmatch", "gsub", "len", "lower", "match", "rep", "reverse", "split", "sub", "upper",
    };
    return names.contains(name);
}

// one an object of the program's own is not likely to have
static bool IsOnlyStringMethod(const std::string_view name) {
    return name == "byte" || name == "gmatch" || name == "gsub" || name == "lower" || name == "rep" || name == "upper";
}

// the expression a statement is made of
static Node HeldBy(const std::shared_ptr<Statement> &statement) {
    const auto *wrapped = NodeAs<ExpressionStatementNode>(statement);
    return wrapped ? wrapped->expression : AsExpression(statement);
}

// Whether control can run off the end of `body`.
static bool RunsOffEnd(const Body &body) {
    if (body.empty())
        return true;
    const auto &last = body.back();
    if (NodeAs<ReturnStatementNode>(last))
        return false;
    if (const auto *block = NodeAs<BlockStatementNode>(last))
        return RunsOffEnd(block->body);
    if (const auto *branch = NodeAs<IfStatementNode>(last))
        return !branch->thenBranch || !branch->elseBranch || RunsOffEnd(branch->thenBranch->body) || RunsOffEnd(branch->elseBranch->body);
    if (const auto *call = NodeAs<CallExpressionNode>(HeldBy(last)))
        return NameOf(call->callee) != "error";
    return true;
}

class ProgramTypes {
  public:
    ProgramTypes(ASTFunction &ast, const bool sourceTyped) : m_ast(ast), m_sourceTyped(sourceTyped), m_map(ast.statements) {
        const auto &functions = m_map.Functions();
        const size_t bindings = m_map.Bindings().size();
        m_held.resize(bindings);
        m_uses.resize(bindings);
        m_flowsInto.resize(bindings);
        m_dependents.resize(bindings);
        m_asCallee.resize(bindings);
        m_functionIn.assign(bindings, kNone);
        m_returns.resize(functions.size());
        m_runsOff.resize(functions.size());
        m_parameters.resize(functions.size());
        m_called.resize(functions.size());
        m_escapes.resize(functions.size());
        m_named.resize(functions.size());
        for (uint32_t at = 1; at < functions.size(); ++at) {
            const auto *function = functions[at].node;
            m_parameters[at].assign(static_cast<size_t>(std::max(function->argumentCount, 0)), kNone);
            for (int32_t index = 0; index < function->argumentCount; ++index)
                if (const auto argument = function->argumentsNames.find(index); argument != function->argumentsNames.end() && argument->second) {
                    const uint32_t binding = m_map.Of(argument->second->argumentName);
                    m_parameters[at][static_cast<size_t>(index)] = binding;
                    if (binding != kNone && argument->second->type)
                        if (const auto type = NameOf(*argument->second->type))
                            m_declared.try_emplace(binding, *type);
                }
            const auto *named = m_map.Find(function);
            m_named[at] = named != nullptr;
            if (named && named->binding != kNone && named->access == ScopeMap::Access::Declare)
                m_functionIn[named->binding] = at;
            const std::string &name = function->functionName;
            const size_t receiver = name.find_last_of(".:");
            if (receiver != std::string::npos)
                Register(m_methods, name.substr(receiver + 1), at);
            if (receiver != std::string::npos || (named && named->binding == kNone))
                Register(m_byName, name, at);
        }
        for (uint32_t at = 0; at < bindings; ++at)
            if (const auto *function = NodeAs<FunctionDeclarationNode>(m_map.Bindings()[at].value))
                if (const auto id = m_map.FunctionOf(function)) {
                    m_functionIn[at] = *id;
                    m_named[*id] = true;
                }
    }

    void Run() {
        WalkBody(m_ast.statements);
        m_runsOff[0] = RunsOffEnd(m_ast.statements);
        SpreadAsked();
        if (!m_sourceTyped)
            Settle();
        for (uint32_t at = 1; at < m_parameters.size(); ++at)
            for (size_t index = 0; index < m_parameters[at].size(); ++index)
                if (const uint32_t binding = m_parameters[at][index]; binding != kNone)
                    if (auto &argument = m_map.Functions()[at].node->argumentsNames.at(static_cast<int32_t>(index)); !argument->type)
                        if (const auto type = ParameterAnnotation(at, binding))
                            argument->type = MakeTypeAnnotation(*type);
        if (!m_sourceTyped)
            for (const auto &declaration : m_declarations)
                Annotate(declaration);
    }

  private:
    // a value stored in a place: result `position` of `value`, or `constant` when there is none
    struct Store {
        uint32_t target = 0;
        Node value;
        uint32_t position = 0;
        HeldType constant;
    };

    using ByName = std::unordered_map<std::string, uint32_t>;

    ASTFunction &m_ast;
    const bool m_sourceTyped;
    ScopeMap m_map;
    // per place: a binding, or past those a result of a function
    std::vector<HeldType> m_held;
    std::vector<std::vector<uint32_t>> m_dependents;
    // per binding
    std::vector<VariableUses> m_uses;
    // the parameters handed on to this one
    std::vector<std::vector<uint32_t>> m_flowsInto;
    // reads that only call it
    std::vector<uint32_t> m_asCallee;
    std::vector<uint32_t> m_functionIn;
    boost::unordered_flat_map<uint32_t, std::string> m_declared;
    // per function
    std::vector<std::vector<const ReturnStatementNode *>> m_returns;
    // `m_named`: something but the place it is made in stands for it
    std::vector<bool> m_runsOff, m_called, m_escapes, m_named;
    std::vector<std::vector<uint32_t>> m_parameters;
    // the function of a name only one has, else kNone
    ByName m_byName, m_methods;
    // a parameter a test hands to another one
    std::vector<std::pair<uint32_t, uint32_t>> m_guards;
    boost::unordered_flat_map<uint64_t, uint32_t> m_results;
    std::vector<Store> m_stores;
    std::vector<uint32_t> m_pending;
    std::vector<bool> m_evaluated;
    std::vector<std::shared_ptr<Statement>> m_declarations;
    uint32_t m_function = 0;
    // the store being evaluated for the first time, which what it reads is to wake
    uint32_t m_reader = kNone;

    static void Register(ByName &names, const std::string &name, const uint32_t function) {
        if (const auto [known, fresh] = names.try_emplace(name, function); !fresh)
            known->second = kNone;
    }
    static uint32_t Lookup(const ByName &names, const std::string &name) {
        const auto found = names.find(name);
        return found == names.end() ? kNone : found->second;
    }

    [[nodiscard]] const ScopeMap::Binding &Variable(const uint32_t binding) const { return m_map.Bindings()[binding]; }

    // Stores

    void Give(const uint32_t target, const Node &value, const uint32_t position = 0) {
        if (target == kNone || m_sourceTyped)
            return;
        m_pending.push_back(static_cast<uint32_t>(m_stores.size()));
        m_stores.push_back({target, value, position, value ? HeldType{} : HeldType::Of("nil")});
    }

    void Give(const uint32_t target, HeldType constant) {
        if (target == kNone || m_sourceTyped)
            return;
        m_pending.push_back(static_cast<uint32_t>(m_stores.size()));
        m_stores.push_back({target, nullptr, 0, std::move(constant)});
    }

    // the value the list `values` has for its place `index`
    void GiveFromList(const uint32_t target, const std::vector<Node> &values, const size_t index) {
        if (index < values.size()) {
            Give(target, values[index]);
            return;
        }
        const auto &last = values.empty() ? Node{} : values.back();
        const auto *call = NodeAs<CallExpressionNode>(last);
        const auto *method = NodeAs<NameCallExpressionNode>(last);
        const auto *varargs = NodeAs<VarArgExpression>(last);
        if ((call && !call->bAdjustToOne) || (method && !method->bAdjustToOne))
            Give(target, last, static_cast<uint32_t>(index - (values.size() - 1)));
        else
            Give(target, varargs && !varargs->bAdjustToOne ? HeldType::Unknown() : HeldType::Of("nil"));
    }

    uint32_t ResultOf(const uint32_t function, const uint32_t position) {
        const auto [found, fresh] = m_results.try_emplace(uint64_t{function} << 32 | position, static_cast<uint32_t>(m_held.size()));
        if (fresh) {
            m_held.emplace_back();
            m_dependents.emplace_back();
            const uint32_t place = found->second;
            for (const auto *result : m_returns[function])
                GiveFromList(place, result->returnValues, position);
            if (m_runsOff[function])
                Give(place, HeldType::Of("nil"));
            return place;
        }
        return found->second;
    }

    void Settle() {
        for (uint32_t at = 0; at < m_functionIn.size(); ++at)
            if (m_functionIn[at] != kNone && (Variable(at).reads > m_asCallee[at] || !m_map.IsConstant(at)))
                m_escapes[m_functionIn[at]] = true;
        for (uint32_t at = 1; at < m_parameters.size(); ++at)
            if (!m_named[at])
                m_escapes[at] = true;
        for (uint32_t at = 1; at < m_parameters.size(); ++at)
            if (m_escapes[at] || !m_called[at])
                for (const uint32_t binding : m_parameters[at])
                    if (m_escapes[at] || !Guess(at, binding))
                        Give(binding, HeldType::Unknown());
        do {
            for (size_t next = 0; next < m_pending.size(); ++next) {
                Fission::CheckDecompileDeadline();
                const uint32_t at = m_pending[next];
                m_evaluated.resize(m_stores.size());
                m_reader = m_evaluated[at] ? kNone : at;
                m_evaluated[at] = true;
                // evaluating can add stores
                const Store store = m_stores[at];
                const HeldType value = store.value ? TypeOf(store.value, store.position) : store.constant;
                if (m_held[store.target].Join(value))
                    m_pending.insert(m_pending.end(), m_dependents[store.target].begin(), m_dependents[store.target].end());
            }
            // what is never given anything, or only comes from itself
            m_reader = kNone;
            m_pending.clear();
            for (uint32_t place = 0; place < m_held.size(); ++place)
                if (m_held[place].Empty())
                    Give(place, HeldType::Unknown());
        } while (!m_pending.empty());
    }

    // Types of expressions

    HeldType Holds(const uint32_t place) {
        if (m_sourceTyped || m_walking)
            return HeldType::Unknown();
        if (m_reader != kNone)
            m_dependents[place].push_back(m_reader);
        if (place >= m_map.Bindings().size())
            return m_held[place];
        if (const auto declared = m_declared.find(place); declared != m_declared.end())
            return HeldType::Of(declared->second);
        const auto &variable = Variable(place);
        if (variable.uncertain)
            return HeldType::Unknown();
        if (variable.kind != ScopeMap::BindingKind::Parameter)
            return m_held[place];
        const auto &held = m_held[place];
        const auto &uses = m_uses[place];
        if (uses.typeTested)
            return held;
        if (const auto *asked = uses.asked.Only()) {
            auto type = HeldType::Of(Fits(place, *asked) ? std::string_view{*asked} : "any");
            type.nil = held.nil || uses.nilTested;
            return type;
        }
        if (held.Empty() || held.unknown)
            if (const auto guess = Guess(variable.function, place))
                return HeldType::Of(*guess);
        return held;
    }

    static HeldType Arithmetic(const std::string_view op, const HeldType &left, const HeldType &right) {
        if (op == "%" || op == "^")
            return HeldType::Of("number");
        const bool sum = op == "+" || op == "-";
        // a number takes nothing but a number beside it in a sum, and can scale a vector
        if (sum ? left.Is("number") || right.Is("number") : left.Is("number") && right.Is("number"))
            return HeldType::Of("number");
        return left.Empty() || right.Empty() ? HeldType{} : HeldType::Unknown();
    }

    // what `expression` holds where it is not false or nil
    HeldType TypeWhereTrue(const Node &expression, const int depth) {
        if (depth < 0)
            return HeldType::Unknown();
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression)) {
            if (binary->op == "and")
                return TypeWhereTrue(binary->right, depth - 1);
            if (binary->op == "or") {
                auto type = TypeWhereTrue(binary->left, depth - 1);
                type.Join(TypeWhereTrue(binary->right, depth - 1));
                return type;
            }
        }
        auto type = TypeOf(expression, 0, depth);
        type.nil = false;
        return type;
    }

    // `depth` keeps a long operator chain linear to type
    HeldType TypeOf(const Node &expression, const uint32_t position = 0, const int depth = 8) {
        if (!expression)
            return HeldType::Of("nil");
        if (depth < 0)
            return HeldType::Unknown();
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression: {
            const uint32_t binding = m_map.Of(expression);
            return binding == kNone ? HeldType::Unknown() : Holds(binding);
        }
        case ASTNodeKind::FunctionDeclarationNode:
            return HeldType::Of(kFunction);
        case ASTNodeKind::LiteralValue:
            return TypeOfLiteral(expression);
        case ASTNodeKind::UnaryExpression: {
            const auto *unary = static_cast<UnaryExpressionNode *>(expression.get());
            if (unary->op == "not ")
                return HeldType::Of("boolean");
            if (unary->op == "#")
                return HeldType::Of("number");
            auto operand = TypeOf(unary->operand, 0, depth - 1);
            return operand.Empty() || operand.Is("number") ? operand : HeldType::Unknown();
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto *compound = static_cast<CompoundBinaryExpressionNode *>(expression.get());
            const std::string_view op{compound->op.data(), compound->op.size() - (compound->op.ends_with('=') ? 1 : 0)};
            return op == ".." ? HeldType::Of("string") : Arithmetic(op, TypeOf(compound->left, 0, depth - 1), TypeOf(compound->right, 0, depth - 1));
        }
        case ASTNodeKind::BinaryExpression: {
            const auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            if (IsComparison(binary->op))
                return HeldType::Of("boolean");
            if (binary->op == "..")
                return HeldType::Of("string");
            if (IsArithmetic(binary->op))
                return Arithmetic(binary->op, TypeOf(binary->left, 0, depth - 1), TypeOf(binary->right, 0, depth - 1));
            if (binary->op == "or") {
                auto type = TypeWhereTrue(binary->left, depth - 1);
                type.Join(TypeOf(binary->right, 0, depth - 1));
                return type;
            }
            if (binary->op == "and") {
                const auto left = TypeOf(binary->left, 0, depth - 1);
                auto type = TypeOf(binary->right, 0, depth - 1);
                type.nil |= left.nil;
                type.unknown |= left.unknown;
                if (std::ranges::find(left.types, "boolean") != left.types.end())
                    type.Add("boolean");
                return type;
            }
            return HeldType::Unknown();
        }
        case ASTNodeKind::IfExpression: {
            const auto *choice = static_cast<IfExpressionNode *>(expression.get());
            auto type = TypeOf(choice->thenExpr, 0, depth - 1);
            type.Join(TypeOf(choice->elseExpr, 0, depth - 1));
            return type;
        }
        case ASTNodeKind::MemberExpression: {
            const auto *member = static_cast<MemberExpressionNode *>(expression.get());
            if (const auto path = LibraryCallee(member->table); path && path->first == "Enum")
                return HeldType::Of("Enum." + path->second);
            const auto key = KeyOf(member->key);
            return NameOf(member->table) == "math" && (key == "pi" || key == "huge") ? HeldType::Of("number") : HeldType::Unknown();
        }
        case ASTNodeKind::CallExpression:
            return TypeOfCall(*static_cast<CallExpressionNode *>(expression.get()), position);
        case ASTNodeKind::MethodCallExpression: {
            const auto *call = static_cast<NameCallExpressionNode *>(expression.get());
            const auto name = KeyOf(call->callWhat);
            if (const auto callee = MethodCallee(*call))
                return m_walking ? HeldType::Unknown() : Holds(ResultOf(callee->first, position));
            if (name && IsStringMethod(*name) && (AsLiteral<StringLiteralNode>(call->calledOn) || TypeOf(call->calledOn, 0, depth - 1).Is("string")))
                return LibraryResult("string", *name, call->arguments.empty() ? Node{} : call->arguments.front(), position);
            return HeldType::Unknown();
        }
        default:
            return HeldType::Unknown();
        }
    }

    static HeldType TypeOfLiteral(const Node &expression) {
        switch (expression->literalKind) {
        case LiteralNodeKind::Nil:
            return HeldType::Of("nil");
        case LiteralNodeKind::Boolean:
            return HeldType::Of("boolean");
        case LiteralNodeKind::Number:
        case LiteralNodeKind::Integer:
            return HeldType::Of("number");
        case LiteralNodeKind::String:
            return HeldType::Of("string");
        case LiteralNodeKind::Table: {
            const auto &entries = static_cast<TableLiteralNode *>(expression.get())->expressions;
            return HeldType::Of(entries.empty() ? kTable : std::ranges::any_of(entries, Fission::IsKeyedEntry) ? kRecord : kList);
        }
        default:
            return HeldType::Unknown();
        }
    }

    static HeldType LibraryResult(const std::string &library, const std::string &function, const Node &pattern, const uint32_t position) {
        if (library == "string" && function == "match") {
            const auto text = AsLiteral<StringLiteralNode>(pattern);
            // `()` captures a position
            return text && text->value.find("()") == std::string::npos ? HeldType::Of("string?") : HeldType::Unknown();
        }
        if (position > 0) {
            if ((library == "string" && (function == "gsub" || (function == "find" && position == 1))) || (library == "math" && position == 1))
                return HeldType::Of(function == "find" ? "number?" : "number");
            return HeldType::Unknown();
        }
        if (library == "string" && function == "byte")
            return HeldType::Of("number?");
        const auto type = RobloxTypeInferer::LibraryFunctionType(library, function);
        return type ? HeldType::Of(*type) : HeldType::Unknown();
    }

    HeldType TypeOfCall(const CallExpressionNode &call, const uint32_t position) {
        if (call.bSpreadsVarArgs)
            return HeldType::Unknown();
        if (const uint32_t function = Callee(call.callee); function != kNone)
            return m_walking ? HeldType::Unknown() : Holds(ResultOf(function, position));
        if (const auto callee = LibraryCallee(call.callee))
            return LibraryResult(callee->first, callee->second, call.arguments.size() > 1 ? call.arguments[1] : Node{}, position);
        const auto name = NameOf(call.callee);
        if (!name || m_map.Of(call.callee) != kNone || position > 0)
            return HeldType::Unknown();
        if (*name == "tostring" || *name == "typeof" || *name == "type")
            return HeldType::Of("string");
        if (*name == "tonumber")
            return HeldType::Of("number?");
        if (*name == "rawequal")
            return HeldType::Of("boolean");
        if (*name == "setmetatable")
            return HeldType::Of(kRecord);
        if (const auto count = !call.arguments.empty() ? AsLiteral<StringLiteralNode>(call.arguments.front()) : nullptr;
            *name == "select" && count && count->value == "#")
            return HeldType::Of("number");
        return HeldType::Unknown();
    }

    // What an expression is whatever the variables in it hold; empty when that depends on them.
    std::string TypeAlone(const Node &expression) {
        if (const uint32_t binding = m_map.Of(expression); binding != kNone)
            return Variable(binding).kind == ScopeMap::BindingKind::LoopVariable && Variable(binding).declaration->nodeKind == ASTNodeKind::ForNumeric
                       ? "number"
                       : "";
        m_walking = true;
        const auto type = TypeOf(expression);
        m_walking = false;
        const auto *only = type.nil ? nullptr : type.Only();
        return only ? *only : std::string{};
    }

    bool m_walking = false;

    // Functions a call reaches

    [[nodiscard]] uint32_t Callee(const Node &callee) const {
        if (const uint32_t binding = m_map.Of(callee); binding != kNone)
            return m_map.IsConstant(binding) ? m_functionIn[binding] : kNone;
        if (const auto *member = NodeAs<MemberExpressionNode>(callee)) {
            const auto table = NameOf(member->table), key = KeyOf(member->key);
            return table && key ? Lookup(m_byName, *table + "." + *key) : kNone;
        }
        const auto name = NameOf(callee);
        return name ? Lookup(m_byName, *name) : kNone;
    }

    // the function a method call reaches and the parameter its first argument fills: `T:m` takes it first, `T.m` after `self`
    [[nodiscard]] std::optional<std::pair<uint32_t, size_t>> MethodCallee(const NameCallExpressionNode &call) const {
        const auto key = KeyOf(call.callWhat);
        if (!key || IsStringMethod(*key))
            return std::nullopt;
        const uint32_t function = Lookup(m_methods, *key);
        if (function == kNone)
            return std::nullopt;
        return std::pair{function, m_map.Functions()[function].node->functionName.find(':') != std::string::npos ? size_t{0} : size_t{1}};
    }

    void Pass(const uint32_t function, const std::vector<Node> &arguments, const size_t from, const size_t into) {
        m_called[function] = true;
        const std::vector<Node> passed(arguments.begin() + static_cast<std::ptrdiff_t>(std::min(from, arguments.size())), arguments.end());
        const auto &parameters = m_parameters[function];
        for (size_t index = 0; index < parameters.size(); ++index) {
            if (parameters[index] == kNone)
                continue;
            if (index < into) {
                Give(parameters[index], HeldType::Unknown());
                continue;
            }
            GiveFromList(parameters[index], passed, index - into);
            if (index - into < passed.size())
                if (const uint32_t handed = AskedOf(passed[index - into]); handed != kNone)
                    m_flowsInto[parameters[index]].push_back(handed);
        }
    }

    // Uses

    // the variable a use of `expression` tells about
    [[nodiscard]] uint32_t AskedOf(const Node &expression) const {
        const uint32_t binding = m_map.Of(expression);
        return binding == kNone || m_uses[binding].replaced ? kNone : binding;
    }

    // `required` by the language, not only likely
    void Ask(const Node &expression, const std::string_view type, const bool required = false) {
        const uint32_t binding = AskedOf(expression);
        if (binding == kNone || type.empty() || (m_sourceTyped && !required))
            return;
        m_uses[binding].asked.Add(type);
        m_uses[binding].plain = true;
    }

    void Note(const Node &expression, bool VariableUses::*use, const bool required = false) {
        if (const uint32_t binding = AskedOf(expression); binding != kNone && (!m_sourceTyped || required))
            m_uses[binding].*use = true;
    }

    // `expression` stands where only its truth matters; what stands left of `and` or `or` is seen there
    void Test(const Node &expression) {
        if (const auto *binary = NodeAs<BinaryExpressionNode>(expression); binary && (binary->op == "and" || binary->op == "or")) {
            Test(binary->right);
            return;
        }
        if (const auto *call = NodeAs<CallExpressionNode>(expression))
            if (const uint32_t function = Callee(call->callee); function != kNone)
                for (size_t index = 0; index < std::min(call->arguments.size(), m_parameters[function].size()); ++index)
                    if (const uint32_t handed = AskedOf(call->arguments[index]); handed != kNone && m_parameters[function][index] != kNone)
                        m_guards.emplace_back(handed, m_parameters[function][index]);
        Note(expression, &VariableUses::truthTested);
    }

    // `expression` is a condition, or stands left of `and`: of what it holds no true value goes on
    void TestOnly(const Node &expression) {
        Test(expression);
        std::vector<const Node *> pending{&expression};
        while (!pending.empty()) {
            const Node &next = *pending.back();
            pending.pop_back();
            if (const auto *binary = NodeAs<BinaryExpressionNode>(next); binary && (binary->op == "and" || binary->op == "or")) {
                pending.push_back(&binary->right);
                // the left of an `and` is counted with that `and`
                if (binary->op == "or")
                    pending.push_back(&binary->left);
            } else if (const uint32_t binding = AskedOf(next); binding != kNone) {
                ++m_uses[binding].tests;
            }
        }
    }

    // `other` is the operand beside it, null for a negation
    void AskArithmetic(const Node &expression, const Node &other, const std::string_view op) {
        if (AskedOf(expression) == kNone)
            return;
        if (op == "%" || op == "^" || ((op == "+" || op == "-") && other && TypeAlone(other) == "number"))
            Ask(expression, "number");
        else
            Note(expression, &VariableUses::scaled);
    }

    void UseBinary(const std::string_view op, const Node &left, const Node &right) {
        if (IsArithmetic(op)) {
            if (!HoldsEngineValue(left) && !HoldsEngineValue(right)) {
                AskArithmetic(left, right, op);
                AskArithmetic(right, left, op);
            }
        } else if (op == "..") {
            Note(left, &VariableUses::joined);
            Note(right, &VariableUses::joined);
        } else if (IsComparison(op)) {
            for (const auto &[one, other] : {std::pair{left, right}, std::pair{right, left}}) {
                if (AskedOf(one) == kNone)
                    continue;
                // a nil test is the source marking the value optional
                if (AsLiteral<NilLiteralNode>(other))
                    Note(one, &VariableUses::nilTested, true);
                else
                    Ask(one, TypeAlone(other));
            }
        } else if (op == "and" || op == "or") {
            if (op == "and")
                TestOnly(left);
            else
                Test(left);
            // `x or 1` says what a missing `x` stands for
            if (op == "or" && AskedOf(left) != kNone)
                if (const auto type = TypeAlone(right); !type.empty()) {
                    Ask(left, type);
                    Note(left, &VariableUses::nilTested);
                }
        }
    }

    void UseCall(const CallExpressionNode &call) {
        if (const uint32_t binding = m_map.Of(call.callee); binding != kNone)
            ++m_asCallee[binding];
        Ask(call.callee, kFunction, true);
        if (const uint32_t function = Callee(call.callee); function != kNone) {
            Pass(function, call.arguments, 0, 0);
            return;
        }
        if (call.arguments.size() >= 2 && ParameterRenamer::IsCoroutineFinally(call.callee)) {
            Ask(call.arguments[0], "thread");
            Ask(call.arguments[1], "(string, ...any) -> ()");
            if (const auto *callback = NodeAs<FunctionDeclarationNode>(call.arguments[1]); callback && callback->argumentsNames.contains(0))
                if (auto &argument = callback->argumentsNames.at(0); argument && !argument->type)
                    argument->type = MakeTypeAnnotation("string");
            return;
        }
        const auto library = LibraryCallee(call.callee);
        const auto name = m_map.Of(call.callee) == kNone ? NameOf(call.callee) : std::nullopt;
        if (library)
            for (size_t index = 0; index < call.arguments.size(); ++index) {
                const auto type = LibraryParameterType(library->first, library->second, index);
                Ask(call.arguments[index], type.empty() ? RobloxParameterType(library->first, library->second, index, call.arguments.size()) : type);
            }
        if (call.arguments.empty())
            return;
        if (name && (*name == "type" || *name == "typeof"))
            Note(call.arguments.front(), &VariableUses::typeTested);
        else if (name && (*name == "ipairs" || *name == "next" || *name == "pairs" || name->starts_with("raw")) && *name != "rawequal")
            Ask(call.arguments.front(), *name == "ipairs" ? kList : kTable);
        // these call their argument with what follows it
        const bool runs = (name && (*name == "pcall" || *name == "xpcall" || *name == "spawn")) ||
                          (library && library->first == "task" && (library->second == "spawn" || library->second == "defer"));
        if (const uint32_t function = runs ? Callee(call.arguments.front()) : kNone; function != kNone) {
            if (const uint32_t binding = m_map.Of(call.arguments.front()); binding != kNone)
                ++m_asCallee[binding];
            Pass(function, call.arguments, name == "xpcall" ? 2 : 1, 0);
        }
    }

    void UseMethodCall(const NameCallExpressionNode &call) {
        const auto name = KeyOf(call.callWhat);
        if (name && IsOnlyStringMethod(*name))
            Ask(call.calledOn, "string");
        else if (name && IsStringMethod(*name))
            Note(call.calledOn, &VariableUses::sized);
        else
            UseField(call.calledOn);
        if (name == "Raycast" && NameOf(call.calledOn) == "workspace")
            for (size_t index = 0; index < std::min<size_t>(call.arguments.size(), 2); ++index)
                Ask(call.arguments[index], "Vector3");
        if (const auto callee = MethodCallee(call))
            Pass(callee->first, call.arguments, 0, callee->second);
        else if (const uint32_t function = name ? Lookup(m_methods, *name) : kNone; function != kNone)
            m_escapes[function] = true;
    }

    void UseField(const Node &table) {
        Ask(table, kRecord);
        if (const uint32_t binding = m_map.Of(table); binding != kNone)
            m_uses[binding].fields = true;
    }

    // Whether a variable goes on holding what it held, or a default for it, once `value` is stored in it.
    [[nodiscard]] bool Keeps(const Node &value, const uint32_t binding, const int depth = 4) const {
        if (depth == 0 || !value)
            return false;
        if (m_map.Of(value) == binding)
            return true;
        if (value->nodeKind == ASTNodeKind::LiteralValue)
            return true;
        if (const auto *binary = NodeAs<BinaryExpressionNode>(value))
            return binary->op != ".." && !IsComparison(binary->op) && (Keeps(binary->left, binding, depth - 1) || Keeps(binary->right, binding, depth - 1));
        if (const auto *choice = NodeAs<IfExpressionNode>(value))
            return Keeps(choice->thenExpr, binding, depth - 1) && Keeps(choice->elseExpr, binding, depth - 1);
        const auto *call = NodeAs<CallExpressionNode>(value);
        const auto library = call ? LibraryCallee(call->callee) : std::nullopt;
        return library && library->first == "math" && std::ranges::any_of(call->arguments, [&](const Node &argument) { return m_map.Of(argument) == binding; });
    }

    void Write(const Node &target, const Node &value, const uint32_t position = 0) {
        const uint32_t binding = m_map.Of(target);
        if (binding == kNone)
            return;
        Give(binding, value, position);
        if (Variable(binding).kind != ScopeMap::BindingKind::Parameter)
            return;
        if (position == 0 && Keeps(value, binding)) {
            if (value->nodeKind == ASTNodeKind::LiteralValue && value->literalKind != LiteralNodeKind::Nil)
                Ask(target, TypeAlone(value));
        } else {
            m_uses[binding].replaced = true;
        }
    }

    // Walk

    void WalkFunction(FunctionDeclarationNode &function) {
        const auto at = m_map.FunctionOf(&function);
        if (!at || !function.lpFunctionBody)
            return;
        const uint32_t outer = std::exchange(m_function, *at);
        WalkBody(function.lpFunctionBody->body);
        m_runsOff[*at] = RunsOffEnd(function.lpFunctionBody->body);
        m_function = outer;
    }

    void WalkResults(const Node &call, const std::vector<Node> &results) {
        for (size_t index = 0; index < results.size(); ++index)
            if (m_map.Of(results[index]) != kNone)
                Write(results[index], call, static_cast<uint32_t>(index));
            else
                Walk(results[index]);
    }

    void Walk(const Node &expression) {
        if (!expression)
            return;
        switch (expression->nodeKind) {
        case ASTNodeKind::FunctionDeclarationNode: {
            auto &function = *static_cast<FunctionDeclarationNode *>(expression.get());
            // `function name()` over a variable
            if (const auto *named = m_map.Find(&function); named && named->binding != kNone && named->access != ScopeMap::Access::Read)
                Give(named->binding, HeldType::Of(kFunction));
            WalkFunction(function);
            return;
        }
        case ASTNodeKind::CallExpression: {
            const auto &call = *static_cast<CallExpressionNode *>(expression.get());
            if (!call.bSpreadsVarArgs) {
                Walk(call.callee);
                for (const auto &argument : call.arguments)
                    Walk(argument);
                UseCall(call);
            }
            WalkResults(expression, call.rets);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto &call = *static_cast<NameCallExpressionNode *>(expression.get());
            Walk(call.calledOn);
            for (const auto &argument : call.arguments)
                Walk(argument);
            UseMethodCall(call);
            WalkResults(expression, call.rets);
            return;
        }
        case ASTNodeKind::BinaryExpression: {
            const auto &binary = *static_cast<BinaryExpressionNode *>(expression.get());
            if (binary.op != "=")
                Walk(binary.left);
            Walk(binary.right);
            UseBinary(binary.op, binary.left, binary.right);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto &compound = *static_cast<CompoundBinaryExpressionNode *>(expression.get());
            Walk(compound.left);
            Walk(compound.right);
            UseBinary(std::string_view{compound.op}.substr(0, compound.op.size() - (compound.op.ends_with('=') ? 1 : 0)), compound.left, compound.right);
            if (const uint32_t binding = m_map.Of(compound.left); binding != kNone)
                Give(binding, expression);
            return;
        }
        case ASTNodeKind::UnaryExpression: {
            const auto &unary = *static_cast<UnaryExpressionNode *>(expression.get());
            if (unary.op == "not ")
                TestOnly(unary.operand);
            else if (unary.op == "#")
                Note(unary.operand, &VariableUses::sized);
            else if (!HoldsEngineValue(unary.operand))
                AskArithmetic(unary.operand, nullptr, unary.op);
            break;
        }
        case ASTNodeKind::IfExpression:
            TestOnly(static_cast<IfExpressionNode *>(expression.get())->condition);
            break;
        case ASTNodeKind::MemberExpression:
            UseField(static_cast<MemberExpressionNode *>(expression.get())->table);
            Walk(static_cast<MemberExpressionNode *>(expression.get())->table);
            return;
        case ASTNodeKind::IndexExpression:
            Ask(static_cast<IndexExpressionNode *>(expression.get())->left, kTable);
            break;
        default:
            break;
        }
        ForEachSubExpression(expression, [&](const Node &child) { Walk(child); });
    }

    void WalkBody(const Body &body) {
        for (size_t at = 0; at < body.size(); ++at)
            if (body[at])
                WalkStatement(body, at);
    }

    void WalkBlock(const std::shared_ptr<BlockStatementNode> &block) {
        if (block)
            WalkBody(block->body);
    }

    void WalkStatement(const Body &body, const size_t at) {
        const auto &statement = body[at];
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration: {
            const auto &declaration = *static_cast<VariableDeclarationNode *>(statement.get());
            std::vector<Node> names{declaration.identifier}, values;
            names.insert(names.end(), declaration.extraIdentifiers.begin(), declaration.extraIdentifiers.end());
            if (declaration.value)
                values.push_back(declaration.value);
            values.insert(values.end(), declaration.extraValues.begin(), declaration.extraValues.end());
            for (const auto &value : values)
                Walk(value);
            for (size_t index = 0; index < names.size(); ++index) {
                const uint32_t binding = m_map.Of(names[index]);
                if (binding == kNone)
                    continue;
                const bool bare = values.empty() || (index < values.size() && AsLiteral<NilLiteralNode>(values[index]));
                if (!bare)
                    GiveFromList(binding, values, index);
                else if (!AssignedNext(body, at + 1, binding))
                    Give(binding, HeldType::Of("nil"));
            }
            if (declaration.type)
                if (const uint32_t binding = m_map.Of(declaration.identifier); binding != kNone)
                    if (const auto type = NameOf(*declaration.type))
                        m_declared.try_emplace(binding, *type);
            m_declarations.push_back(statement);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto &assignment = *static_cast<AssignmentStatementNode *>(statement.get());
            std::vector<Node> targets{assignment.left}, values{assignment.right};
            targets.insert(targets.end(), assignment.extraLeft.begin(), assignment.extraLeft.end());
            values.insert(values.end(), assignment.extraRight.begin(), assignment.extraRight.end());
            for (const auto &value : values)
                Walk(value);
            for (size_t index = 0; index < targets.size(); ++index)
                if (m_map.Of(targets[index]) == kNone)
                    Walk(targets[index]);
                else if (index < values.size())
                    Write(targets[index], values[index]);
                else
                    Write(targets[index], values.back(), static_cast<uint32_t>(index - (values.size() - 1)));
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto *result = static_cast<ReturnStatementNode *>(statement.get());
            m_returns[m_function].push_back(result);
            for (const auto &value : result->returnValues)
                Walk(value);
            return;
        }
        case ASTNodeKind::IfStatement: {
            const auto &branch = *static_cast<IfStatementNode *>(statement.get());
            Walk(branch.condition);
            TestOnly(branch.condition);
            WalkBlock(branch.thenBranch);
            WalkBlock(branch.elseBranch);
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto &loop = *static_cast<WhileStatementNode *>(statement.get());
            Walk(loop.condition);
            TestOnly(loop.condition);
            WalkBlock(loop.body);
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto &loop = *static_cast<RepeatStatementNode *>(statement.get());
            WalkBlock(loop.body);
            Walk(loop.condition);
            TestOnly(loop.condition);
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto &loop = *static_cast<ForNumericNode *>(statement.get());
            for (const auto &bound : {loop.startVariable, loop.maxIncreased, loop.increaseBy}) {
                Walk(bound);
                Ask(bound, "number", true);
            }
            Give(m_map.Of(loop.loopVariable), HeldType::Of("number"));
            WalkBlock(loop.lpLoopBody);
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto &loop = *static_cast<ForGeneralNode *>(statement.get());
            for (const auto &part : {loop.generator, loop.state, loop.index})
                Walk(part);
            const auto *call = NodeAs<CallExpressionNode>(loop.generator);
            const bool counts = call && NameOf(call->callee) == "ipairs" && m_map.Of(call->callee) == kNone;
            for (size_t index = 0; index < loop.loopVariables.size(); ++index)
                Give(m_map.Of(loop.loopVariables[index]), counts && index == 0 ? HeldType::Of("number") : HeldType::Unknown());
            WalkBlock(loop.body);
            return;
        }
        case ASTNodeKind::BlockStatement:
            WalkBody(static_cast<BlockStatementNode *>(statement.get())->body);
            return;
        case ASTNodeKind::ClassDeclaration: {
            const auto &declared = *static_cast<ClassDeclarationNode *>(statement.get());
            Walk(declared.superclass);
            for (const auto &method : declared.methods)
                if (method)
                    WalkFunction(*method);
            return;
        }
        case ASTNodeKind::ExpressionStatement:
            Walk(static_cast<ExpressionStatementNode *>(statement.get())->expression);
            if (Results(statement))
                m_declarations.push_back(statement);
            return;
        default:
            Walk(AsExpression(statement));
            if (Results(statement))
                m_declarations.push_back(statement);
            return;
        }
    }

    // Whether the statements from `from` on store to a variable, whichever way they go, before anything reads it.
    [[nodiscard]] bool AssignedNext(const Body &body, const size_t from, const uint32_t binding) const {
        if (from >= body.size())
            return false;
        const auto first = m_map.SpanOf(body[from].get()), last = m_map.SpanOf(body.back().get());
        if (!first || !last)
            return false;
        const auto *next = FirstIn(binding, {first->begin, last->end});
        if (!next)
            return NodeAs<ReturnStatementNode>(body.back()) != nullptr;
        const auto holder =
            std::partition_point(body.begin() + static_cast<std::ptrdiff_t>(from), body.end(), [&](const std::shared_ptr<Statement> &statement) {
                const auto span = m_map.SpanOf(statement.get());
                return span && span->end < next->at;
            });
        return holder != body.end() && Assigns(*holder, *next, binding);
    }

    [[nodiscard]] bool Assigns(const std::shared_ptr<Statement> &statement, const ScopeMap::Occurrence &next, const uint32_t binding) const {
        if (next.function != Variable(binding).function)
            return false;
        if (next.statement == statement.get())
            return next.access == ScopeMap::Access::Write;
        if (const auto *block = NodeAs<BlockStatementNode>(statement))
            return AssignedNext(block->body, 0, binding);
        if (const auto *branch = NodeAs<IfStatementNode>(statement))
            return branch->thenBranch && branch->elseBranch && AssignedNext(branch->thenBranch->body, 0, binding) &&
                   AssignedNext(branch->elseBranch->body, 0, binding);
        const auto *loop = NodeAs<RepeatStatementNode>(statement);
        if (!loop || !loop->body)
            return false;
        // nothing can leave the body before a store that stands among its first plain statements
        for (const auto &inner : loop->body->body) {
            if (inner.get() == next.statement)
                return next.access == ScopeMap::Access::Write;
            bool nested = false;
            ForEachChildBlock(inner, [&](const Body &) { nested = true; });
            if (nested || NodeAs<BreakStatementNode>(inner) || NodeAs<ContinueStatementNode>(inner))
                return false;
        }
        return false;
    }

    [[nodiscard]] const ScopeMap::Occurrence *FirstIn(const uint32_t binding, const ScopeMap::Span &span) const {
        const auto &all = Variable(binding).occurrences;
        const auto at = std::ranges::upper_bound(all, span.begin, {}, [&](const uint32_t index) { return m_map.Occurrences()[index].at; });
        return at == all.end() || m_map.Occurrences()[*at].at > span.end ? nullptr : &m_map.Occurrences()[*at];
    }

    // What is asked of a parameter is asked of the ones handed on to it.
    void SpreadAsked() {
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto &[handed, guard] : m_guards)
                if (m_uses[guard].typeTested && !m_uses[handed].typeTested)
                    m_uses[handed].typeTested = grew = true;
        }
        std::vector<uint32_t> pending;
        for (uint32_t at = 0; at < m_flowsInto.size(); ++at)
            if (!m_flowsInto[at].empty())
                pending.push_back(at);
        while (!pending.empty()) {
            const uint32_t at = pending.back();
            pending.pop_back();
            HeldType asked;
            if (const auto declared = m_declared.find(at); declared != m_declared.end()) {
                asked.Add(declared->second);
                asked.unknown = false;
            } else if (!m_uses[at].typeTested) {
                asked = m_uses[at].asked;
                asked.nil = m_uses[at].nilTested || (m_uses[at].truthTested && !(asked.types.size() == 1 && asked.types.front() == "boolean")) ||
                            (asked.nil && !m_uses[at].plain);
            }
            if (asked.types.empty())
                continue;
            for (const uint32_t from : m_flowsInto[at]) {
                auto &uses = m_uses[from];
                const bool plain = !asked.nil && !std::exchange(uses.plain, true);
                if ((uses.asked.Join(asked) || plain) && !m_flowsInto[from].empty())
                    pending.push_back(from);
            }
        }
    }

    // Annotations

    // Whether what is known to be stored in the variable and done with it goes with `type`.
    [[nodiscard]] bool Fits(const uint32_t binding, const std::string_view type) const {
        const auto &uses = m_uses[binding];
        const bool plainValue = type == "number" || type == "boolean" || IsFunction(type);
        if ((uses.sized && plainValue) || (uses.fields && (plainValue || type == "string")) || (uses.joined && type != "number" && type != "string") ||
            (uses.scaled && type != "number" && !IsEngineType(type)))
            return false;
        return std::ranges::all_of(m_held[binding].types, [&](const std::string &held) {
            return held == type || (IsFunction(held) && IsFunction(type)) || (IsTable(held) && IsTable(type) && (held != kRecord || type == kTable));
        });
    }

    // the likeliest type of a parameter no call shows, where its uses fit several
    [[nodiscard]] std::optional<std::string> Guess(const uint32_t function, const uint32_t binding) const {
        if (binding == kNone || m_called[function])
            return std::nullopt;
        const auto &uses = m_uses[binding];
        if (!uses.asked.types.empty() || uses.typeTested || uses.sized || uses.joined || uses.fields || uses.replaced)
            return std::nullopt;
        if (uses.scaled)
            return uses.truthTested ? "number?" : "number";
        return uses.tests > 0 && uses.tests == Variable(binding).reads ? std::optional<std::string>{"boolean"} : std::nullopt;
    }

    [[nodiscard]] std::optional<std::string> ParameterAnnotation(const uint32_t function, const uint32_t binding) const {
        const auto &uses = m_uses[binding];
        const auto &held = m_held[binding];
        if (uses.typeTested || Variable(binding).uncertain)
            return std::nullopt;
        bool optional = uses.nilTested || held.nil || (uses.asked.nil && !uses.plain);
        std::vector<std::string> types = uses.asked.types;
        if (types.empty() && !m_sourceTyped) {
            if (const auto guess = Guess(function, binding))
                return guess;
            if (held.unknown || held.types.size() > 3)
                return std::nullopt;
            types = held.types;
        } else if (types.size() > 1) {
            return std::nullopt;
        }
        if (types.empty() || std::ranges::any_of(types, [&](const std::string &type) {
                return type == kRecord || type == kTable || !(types.size() > 1 || Fits(binding, type));
            }))
            return std::nullopt;
        if (types.size() == 1) {
            optional |= uses.truthTested && types.front() != "boolean";
            return optional ? types.front() + "?" : types.front();
        }
        if (uses.sized || uses.fields || uses.joined || uses.scaled)
            return std::nullopt;
        std::string type = types.front();
        for (size_t at = 1; at < types.size(); ++at)
            type += " | " + types[at];
        return optional || uses.truthTested ? type + " | nil" : type;
    }

    static std::vector<Node> *Results(const std::shared_ptr<Statement> &statement) {
        const auto expression = HeldBy(statement);
        if (auto *call = NodeAs<CallExpressionNode>(expression); call && call->bIsLocalDeclaration && !call->rets.empty())
            return &call->rets;
        if (auto *call = NodeAs<NameCallExpressionNode>(expression); call && call->bIsLocalDeclaration && !call->rets.empty())
            return &call->rets;
        return nullptr;
    }

    // `initial` is the value its declaration gives it, null for none
    [[nodiscard]] std::optional<std::string> LocalAnnotation(const Node &name, const Node &initial) const {
        const uint32_t binding = m_map.Of(name);
        if (binding == kNone || Variable(binding).uncertain || m_declared.contains(binding))
            return std::nullopt;
        const auto &held = m_held[binding];
        const auto &uses = m_uses[binding];
        const auto *only = held.Only();
        if (!only || NodeAs<FunctionDeclarationNode>(initial) || AsLiteral<TableLiteralNode>(initial))
            return std::nullopt;
        std::string type = *only;
        const bool called = NodeAs<CallExpressionNode>(initial) || NodeAs<NameCallExpressionNode>(initial);
        if (IsFunction(type) || type == kRecord || ((IsTable(type) || IsEngineType(type)) && called) || (IsTable(type) && uses.fields))
            return std::nullopt;
        if (type == kTable)
            type = kList;
        if (!held.nil)
            return type;
        const bool bare = !initial || AsLiteral<NilLiteralNode>(initial);
        return bare || uses.nilTested || uses.truthTested ? std::optional{type + "?"} : std::nullopt;
    }

    void Annotate(const std::shared_ptr<Statement> &statement) {
        if (auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            if (!declaration->type)
                if (const auto type = LocalAnnotation(declaration->identifier, declaration->value)) {
                    declaration->type = MakeTypeAnnotation(*type);
                    declaration->bInferredType = true;
                }
            return;
        }
        const auto expression = HeldBy(statement);
        const auto annotate = [&](auto *call) {
            if (!call || !call->bIsLocalDeclaration)
                return;
            for (size_t index = 0; index < call->rets.size(); ++index)
                if (index >= call->retTypes.size() || !call->retTypes[index])
                    if (const auto type = LocalAnnotation(call->rets[index], expression)) {
                        call->retTypes.resize(call->rets.size());
                        call->retTypes[index] = MakeTypeAnnotation(*type);
                    }
        };
        annotate(NodeAs<CallExpressionNode>(expression));
        annotate(NodeAs<NameCallExpressionNode>(expression));
    }
};

void TypeInferer::Infer(ASTFunction &ast, const bool sourceTyped) { ProgramTypes{ast, sourceTyped}.Run(); }
