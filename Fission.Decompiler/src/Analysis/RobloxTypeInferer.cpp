#include "Analysis/RobloxTypeInferer.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "LuauIdentifiers.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <format>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Arguments = std::vector<std::shared_ptr<Expression>>;

std::optional<std::string> RobloxTypeInferer::LibraryFunctionType(const std::string &library, const std::string &methodName) {
    if (library == "string") {
        if (methodName == "lower" || methodName == "upper" || methodName == "rep" || methodName == "reverse" || methodName == "format" || methodName == "sub" ||
            methodName == "match" || methodName == "gsub" || methodName == "char" || methodName == "pack")
            return "string";
        if (methodName == "byte" || methodName == "len" || methodName == "packsize")
            return "number";
        if (methodName == "find")
            return "number?";
        if (methodName == "split")
            return "{string}";
        if (methodName == "gmatch")
            return "(...any) -> ...any";
        return std::nullopt;
    }
    if (library == "table") {
        if (methodName == "create" || methodName == "clone" || methodName == "freeze")
            return "table";
        if (methodName == "concat")
            return "string";
        if (methodName == "find")
            return "number?";
        if (methodName == "maxn" || methodName == "getn")
            return "number";
        return std::nullopt;
    }
    if (library == "math")
        return methodName == "isnan" || methodName == "isinf" || methodName == "isfinite" ? "boolean" : "number";
    if (library == "bit32") {
        if (methodName == "btest")
            return "boolean";
        return "number";
    }
    if (library == "coroutine") {
        if (methodName == "create")
            return "thread";
        if (methodName == "wrap")
            return "(...any) -> ...any";
        if (methodName == "resume" || methodName == "isyieldable")
            return "boolean";
        if (methodName == "status")
            return "string";
        if (methodName == "running")
            return "thread";
        return std::nullopt;
    }
    if (library == "buffer") {
        if (methodName == "create" || methodName == "fromstring")
            return "buffer";
        if (methodName == "tostring" || methodName == "readstring")
            return "string";
        if (methodName == "len" || methodName.rfind("read", 0) == 0)
            return "number";
        return std::nullopt;
    }
    if (library == "os") {
        if (methodName == "clock" || methodName == "time" || methodName == "difftime")
            return "number";
        if (methodName == "date")
            return "string";
        return std::nullopt;
    }
    if (library == "task") {
        if (methodName == "wait")
            return "number";
        if (methodName == "spawn" || methodName == "defer" || methodName == "delay")
            return "thread";
        return std::nullopt;
    }
    static const std::unordered_set<std::string> dataTypes{
        "Vector3",       "Vector2",         "CFrame",          "Color3",       "UDim2",          "UDim",          "TweenInfo",
        "BrickColor",    "Random",          "DateTime",        "NumberRange",  "NumberSequence", "ColorSequence", "Ray",
        "Rect",          "Region3",         "Vector3int16",    "Vector2int16", "Font",           "RaycastParams", "OverlapParams",
        "PhysicalProperties", "NumberSequenceKeypoint", "ColorSequenceKeypoint"
    };
    static const std::unordered_set<std::string> constructors{
        "new",           "fromRGB",       "fromHSV",          "fromHex",          "fromOffset",      "fromScale",      "now",
        "fromUnixTimestamp", "fromUnixTimestampMillis", "fromIsoDate", "fromLocalTime", "fromUniversalTime", "Angles",
        "fromEulerAnglesXYZ", "fromEulerAnglesYXZ", "fromEulerAngles", "fromOrientation", "fromAxisAngle", "lookAt",
        "fromMatrix",    "fromNormalId",  "fromAxis",         "palette",          "random",          "fromName",       "fromEnum"
    };
    if (dataTypes.contains(library) && constructors.contains(methodName))
        return library;
    return std::nullopt;
}

static std::optional<std::string> StringValue(const std::shared_ptr<Expression> &expression) {
    const auto text = AsLiteral<StringLiteralNode>(expression);
    return text ? std::optional{text->value} : std::nullopt;
}

static std::optional<std::string> StringArgument(const Arguments &arguments, size_t index) {
    return index < arguments.size() ? StringValue(arguments[index]) : std::nullopt;
}

static std::optional<std::string> MethodName(const NameCallExpressionNode &call) {
    if (const auto *name = NodeAs<IdentifierExpressionNode>(call.callWhat); name && name->identifier)
        return name->identifier->name;
    return StringValue(call.callWhat);
}

// An auto-generated register/loop/closure name (v3, uv_0, arg1, a2, i_4, anon_5_0) is a runtime value, never a type.
static bool IsGeneratedName(const std::string &name) {
    const auto digitsFrom = [&](size_t at) { return at < name.size() && std::isdigit(static_cast<unsigned char>(name[at])); };
    if (name.starts_with("uv_") || name.starts_with("arg"))
        return digitsFrom(3);
    if (name.starts_with("anon_"))
        return digitsFrom(5);
    if (name.starts_with("i_"))
        return digitsFrom(2);
    return name.size() >= 2 && (name[0] == 'v' || name[0] == 'a') &&
           std::all_of(name.begin() + 1, name.end(), [](char character) { return std::isdigit(static_cast<unsigned char>(character)); });
}

// `typeof` in a type opens `typeof(value)`
static bool IsTypeName(const std::string &name) { return Fission::IsValidLuauIdentifier(name) && name != "typeof"; }

static bool FindsByName(const std::string &method) { return method == "FindFirstChild" || method == "WaitForChild" || method == "FindFirstAncestor"; }

static bool FindsByClass(const std::string &method) {
    return method == "FindFirstChildOfClass" || method == "FindFirstChildWhichIsA" || method == "FindFirstAncestorOfClass" ||
           method == "FindFirstAncestorWhichIsA";
}

// What an instance lookup returns; `named` is where its arguments spell the name or class.
static std::optional<std::string> LookupType(const std::string &method, const Arguments &arguments, size_t named) {
    if (FindsByName(method))
        return "Instance";
    if (!FindsByClass(method) && method != "GetService")
        return std::nullopt;
    const auto className = StringArgument(arguments, named);
    return className && IsTypeName(*className) ? *className : "Instance";
}

// What a local holding an instance lookup may be called.
static std::optional<std::string> LookupName(const std::string &method, const Arguments &arguments, size_t named) {
    const bool service = method == "GetService";
    if (!service && !FindsByName(method) && !FindsByClass(method))
        return std::nullopt;
    const auto sought = StringArgument(arguments, named);
    if (!sought)
        return std::nullopt;
    std::string name = service ? *sought : ScopeAwareRenamer::LowerFirst(*sought);
    for (auto &character : name)
        if (!std::isalnum(static_cast<unsigned char>(character)))
            character = '_';
    if (!name.empty() && std::isdigit(static_cast<unsigned char>(name.front())))
        name.insert(name.begin(), '_');
    return Fission::IsValidLuauIdentifier(name) ? std::optional{std::move(name)} : std::nullopt;
}

static std::optional<std::string> LookupNameOf(std::shared_ptr<Expression> expression) {
    // `guard and lookup` and `lookup or fallback` hold the lookup when it is not nil
    for (auto binary = NodeCast<BinaryExpressionNode>(expression); binary && (binary->op == "and" || binary->op == "or");
         binary = NodeCast<BinaryExpressionNode>(expression))
        expression = binary->op == "and" ? binary->right : binary->left;
    if (const auto *call = NodeAs<NameCallExpressionNode>(expression)) {
        const auto method = MethodName(*call);
        return method ? LookupName(*method, call->arguments, 0) : std::nullopt;
    }
    const auto *call = NodeAs<CallExpressionNode>(expression);
    const auto *member = call ? NodeAs<MemberExpressionNode>(call->callee) : nullptr;
    const auto method = member ? StringValue(member->key) : std::nullopt;
    return method ? LookupName(*method, call->arguments, 1) : std::nullopt;
}

static std::optional<std::string> LiteralType(const std::shared_ptr<Expression> &expression) {
    if (expression->nodeKind != ASTNodeKind::LiteralValue)
        return std::nullopt;
    if (AsLiteral<StringLiteralNode>(expression))
        return "string";
    if (AsLiteral<NumberLiteralNode>(expression))
        return "number";
    if (AsLiteral<IntegerLiteralNode>(expression))
        return "integer";
    if (AsLiteral<BooleanLiteralNode>(expression))
        return "boolean";
    if (AsLiteral<VectorNode>(expression))
        return "Vector3";
    if (AsLiteral<NilLiteralNode>(expression))
        return "nil";
    if (AsLiteral<TableLiteralNode>(expression))
        return "table";
    return std::nullopt;
}

// Takes the program in the order it is written, keeping for each variable the type of what it holds wherever that is the same on
// every way there.
class RobloxTypeWalk {
  public:
    RobloxTypeWalk(const Fission::ScopeMap &map, bool annotate) : m_map(map), m_annotate(annotate) {
        for (const auto &occurrence : map.Occurrences()) {
            if (occurrence.binding != Fission::ScopeMap::kNone)
                continue;
            if (occurrence.access != Fission::ScopeMap::Access::Read)
                m_writtenGlobals.insert(map.NameOf(occurrence));
            else if (occurrence.global && map.NameOf(occurrence) == "_G")
                ForEachTarget(occurrence.statement, [&](const std::shared_ptr<Expression> &target) {
                    if (const auto *member = NodeAs<MemberExpressionNode>(target))
                        if (const auto name = StringValue(member->key); name && member->table.get() == occurrence.node)
                            m_writtenGlobals.insert(*name);
                });
        }
    }

    void Walk(const std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements)
            if (statement)
                WalkStatement(statement);
    }

    // by binding, what each local declared with an instance lookup may be called
    [[nodiscard]] const std::unordered_map<uint32_t, std::string> &LookupNames() const { return m_lookupNames; }

  private:
    const Fission::ScopeMap &m_map;
    const bool m_annotate;
    std::unordered_set<std::string> m_writtenGlobals;
    std::unordered_map<uint32_t, std::string> m_types, m_lookupNames;
    // the bindings whose type changed, in order
    std::vector<uint32_t> m_changed;

    // Calls `visit(target)` for each place a statement stores in.
    template <typename Visit> static void ForEachTarget(const Statement *statement, Visit &&visit) {
        if (statement && statement->nodeKind == ASTNodeKind::ExpressionStatement)
            statement = static_cast<const ExpressionStatementNode *>(statement)->expression.get();
        const auto each = [&](const Arguments &targets) {
            for (const auto &target : targets)
                visit(target);
        };
        if (!statement)
            return;
        switch (statement->nodeKind) {
        case ASTNodeKind::AssignmentStatement:
            visit(static_cast<const AssignmentStatementNode *>(statement)->left);
            each(static_cast<const AssignmentStatementNode *>(statement)->extraLeft);
            return;
        case ASTNodeKind::CompoundAssignment:
            visit(static_cast<const CompoundBinaryExpressionNode *>(statement)->left);
            return;
        case ASTNodeKind::CallExpression:
            each(static_cast<const CallExpressionNode *>(statement)->rets);
            return;
        case ASTNodeKind::MethodCallExpression:
            each(static_cast<const NameCallExpressionNode *>(statement)->rets);
            return;
        default:
            return;
        }
    }

    // The global an expression reads, when nothing in the program can have put another value in it.
    [[nodiscard]] std::optional<std::string> FixedGlobal(const std::shared_ptr<Expression> &expression) const {
        const auto *occurrence = m_map.Find(expression.get());
        if (!occurrence || !occurrence->global || m_map.GlobalsExposed() || m_writtenGlobals.contains(m_map.NameOf(*occurrence)))
            return std::nullopt;
        return m_map.NameOf(*occurrence);
    }

    [[nodiscard]] std::optional<std::string> NameType(const std::shared_ptr<Expression> &expression) const {
        const auto *occurrence = m_map.Find(expression.get());
        if (occurrence && occurrence->binding != Fission::ScopeMap::kNone) {
            const auto known = m_types.find(occurrence->binding);
            return known == m_types.end() || m_map.ChangedByCall(occurrence->binding, occurrence->function) ? std::nullopt : std::optional{known->second};
        }
        const auto global = FixedGlobal(expression);
        if (global == "game")
            return "DataModel";
        if (global == "workspace")
            return "Workspace";
        if (global == "script")
            return "LuaSourceContainer";
        return std::nullopt;
    }

    [[nodiscard]] std::optional<std::string> MemberType(const MemberExpressionNode &member) const {
        const auto global = FixedGlobal(member.table);
        const auto key = StringValue(member.key);
        if (global == "script" && key == "Parent")
            return "Instance";
        if (global == "game" && key == "Workspace")
            return "Workspace";
        return std::nullopt;
    }

    [[nodiscard]] std::optional<std::string> MethodType(const NameCallExpressionNode &call) const {
        const auto method = MethodName(call);
        if (!method)
            return std::nullopt;
        if (auto found = LookupType(*method, call.arguments, 0))
            return found;
        const auto receiver = TypeOf(call.calledOn);
        if (receiver && *receiver != "string")
            return std::nullopt;
        auto type = RobloxTypeInferer::LibraryFunctionType("string", *method);
        // a class may have methods of these names; only a wrong `number` changes what the compiler emits
        if (!receiver && (*method == "gsub" || *method == "gmatch" || type == "number"))
            return std::nullopt;
        return type;
    }

    [[nodiscard]] static std::optional<std::string> GlobalCallType(const std::string &name, const Arguments &arguments) {
        static const std::unordered_map<std::string, std::string> kResults = {
            {"type", "string"},
            {"typeof", "string"},
            {"tostring", "string"},
            {"tonumber", "number?"},
            {"rawequal", "boolean"},
            {"rawlen", "number"},
            {"gcinfo", "number"},
            {"collectgarbage", "number"},
            {"tick", "number"},
            {"time", "number"},
            {"elapsedTime", "number"},
            {"pairs", "(...any) -> ...any"},
            {"ipairs", "(...any) -> ...any"},
        };
        if (name == "setmetatable") {
            // conventionally typed as the class its metatable is
            const auto *metatable = arguments.size() >= 2 ? NodeAs<IdentifierExpressionNode>(arguments[1]) : nullptr;
            if (metatable && metatable->identifier && !IsGeneratedName(metatable->identifier->name) && IsTypeName(metatable->identifier->name))
                return metatable->identifier->name;
            return "table";
        }
        const auto result = kResults.find(name);
        return result == kResults.end() ? std::nullopt : std::optional{result->second};
    }

    [[nodiscard]] std::optional<std::string> CallType(const CallExpressionNode &call) const {
        if (call.bSpreadsVarArgs || !call.callee)
            return std::nullopt;
        if (const auto name = FixedGlobal(call.callee))
            return GlobalCallType(*name, call.arguments);
        const auto *member = NodeAs<MemberExpressionNode>(call.callee);
        const auto method = member ? StringValue(member->key) : std::nullopt;
        if (!method)
            return std::nullopt;
        if (const auto library = FixedGlobal(member->table)) {
            if (*library == "Instance" && *method == "new") {
                const auto className = StringArgument(call.arguments, 0);
                return className && IsTypeName(*className) ? *className : "Instance";
            }
            if (auto type = RobloxTypeInferer::LibraryFunctionType(*library, *method))
                return type;
        }
        return LookupType(*method, call.arguments, 1);
    }

    // The type of the one value, or the first, an expression gives.
    [[nodiscard]] std::optional<std::string> TypeOf(const std::shared_ptr<Expression> &expression) const {
        if (!expression)
            return std::nullopt;
        switch (expression->nodeKind) {
        case ASTNodeKind::LiteralValue:
            return LiteralType(expression);
        case ASTNodeKind::IdentifierExpression:
            return NameType(expression);
        case ASTNodeKind::MemberExpression:
            return MemberType(*static_cast<const MemberExpressionNode *>(expression.get()));
        case ASTNodeKind::MethodCallExpression:
            return MethodType(*static_cast<const NameCallExpressionNode *>(expression.get()));
        case ASTNodeKind::CallExpression:
            return CallType(*static_cast<const CallExpressionNode *>(expression.get()));
        default:
            return std::nullopt;
        }
    }

    // The annotation for a local given a value of `type`.
    [[nodiscard]] std::shared_ptr<Expression> Annotation(const std::optional<std::string> &type) const {
        if (!m_annotate || !type || *type == "table" || *type == "nil")
            return nullptr;
        return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(*type));
    }

    void Hold(uint32_t binding, const std::optional<std::string> &type) {
        if (binding == Fission::ScopeMap::kNone)
            return;
        const auto known = m_types.find(binding);
        if (known == m_types.end() ? !type : type == known->second)
            return;
        m_changed.push_back(binding);
        if (type)
            m_types.insert_or_assign(binding, *type);
        else
            m_types.erase(known);
    }

    // Runs `body` over code that may be skipped or run again: what it changes is not known past it.
    template <typename Body> void Region(Body &&body) {
        const size_t mark = m_changed.size();
        body();
        for (size_t at = mark; at < m_changed.size(); ++at)
            m_types.erase(m_changed[at]);
    }

    // A pass of a loop starts with what the one before it stored.
    void ForgetWritten(const Statement *loop) {
        const auto span = m_map.SpanOf(loop);
        const auto &all = m_map.Occurrences();
        for (auto at = span ? std::ranges::lower_bound(all, span->begin, {}, &Fission::ScopeMap::Occurrence::at) : all.begin();
             at != all.end() && (!span || at->at < span->end); ++at)
            if (at->access == Fission::ScopeMap::Access::Write || at->access == Fission::ScopeMap::Access::ReadWrite)
                Hold(at->binding, std::nullopt);
    }

    void WalkFunction(const FunctionDeclarationNode &function) {
        if (function.lpFunctionBody)
            Region([&] { Walk(function.lpFunctionBody->body); });
    }

    void WalkBlock(const std::shared_ptr<BlockStatementNode> &block) {
        if (block)
            Region([&] { Walk(block->body); });
    }

    void WalkExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            WalkFunction(*function);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }

    void NoteLookup(const std::shared_ptr<Expression> &name, const std::shared_ptr<Expression> &value) {
        if (const uint32_t binding = m_map.Of(name); binding != Fission::ScopeMap::kNone)
            if (auto wanted = LookupNameOf(value))
                m_lookupNames.insert_or_assign(binding, std::move(*wanted));
    }

    // Stores `types[i]` in the i-th target, and what is not known in any past them.
    void HoldEach(const std::shared_ptr<Expression> &first, const Arguments &others, const std::vector<std::optional<std::string>> &types) {
        Hold(m_map.Of(first), types.front());
        for (size_t index = 0; index < others.size(); ++index)
            Hold(m_map.Of(others[index]), index + 1 < types.size() ? types[index + 1] : std::nullopt);
    }

    std::vector<std::optional<std::string>> WalkValues(const std::shared_ptr<Expression> &first, const Arguments &others) {
        std::vector<std::optional<std::string>> types;
        WalkExpression(first);
        types.push_back(TypeOf(first));
        for (const auto &value : others) {
            WalkExpression(value);
            types.push_back(TypeOf(value));
        }
        return types;
    }

    void WalkDeclaration(VariableDeclarationNode &declaration) {
        const auto types = WalkValues(declaration.value, declaration.extraValues);
        HoldEach(declaration.identifier, declaration.extraIdentifiers, types);
        if (!declaration.type)
            if (auto annotation = Annotation(types.front())) {
                declaration.type = std::move(annotation);
                declaration.bInferredType = true;
            }
        NoteLookup(declaration.identifier, declaration.value);
        for (size_t index = 0; index < std::min(declaration.extraIdentifiers.size(), declaration.extraValues.size()); ++index)
            NoteLookup(declaration.extraIdentifiers[index], declaration.extraValues[index]);
    }

    template <typename Call> void WalkCall(Call &call, const std::shared_ptr<Expression> &expression) {
        WalkExpression(expression);
        if (call.rets.empty())
            return;
        const auto type = TypeOf(expression);
        for (size_t index = 0; index < call.rets.size(); ++index)
            Hold(m_map.Of(call.rets[index]), index == 0 ? type : std::nullopt);
        if (!call.bIsLocalDeclaration)
            return;
        if (auto annotation = Annotation(type)) {
            if (call.retTypes.size() < call.rets.size())
                call.retTypes.resize(call.rets.size());
            if (!call.retTypes.front())
                call.retTypes.front() = std::move(annotation);
        }
        NoteLookup(call.rets.front(), expression);
    }

    void WalkStatement(const std::shared_ptr<Statement> &statement) {
        switch (statement->nodeKind) {
        case ASTNodeKind::ExpressionStatement:
            if (const std::shared_ptr<Statement> inner = static_cast<ExpressionStatementNode *>(statement.get())->expression)
                WalkStatement(inner);
            return;
        case ASTNodeKind::VariableDeclaration:
            WalkDeclaration(*static_cast<VariableDeclarationNode *>(statement.get()));
            return;
        case ASTNodeKind::CallExpression:
            WalkCall(*static_cast<CallExpressionNode *>(statement.get()), AsExpression(statement));
            return;
        case ASTNodeKind::MethodCallExpression:
            WalkCall(*static_cast<NameCallExpressionNode *>(statement.get()), AsExpression(statement));
            return;
        case ASTNodeKind::AssignmentStatement: {
            const auto &assignment = *static_cast<AssignmentStatementNode *>(statement.get());
            const auto types = WalkValues(assignment.right, assignment.extraRight);
            WalkExpression(assignment.left);
            for (const auto &target : assignment.extraLeft)
                WalkExpression(target);
            HoldEach(assignment.left, assignment.extraLeft, types);
            return;
        }
        case ASTNodeKind::CompoundAssignment: {
            const auto &compound = *static_cast<CompoundBinaryExpressionNode *>(statement.get());
            WalkExpression(compound.left);
            WalkExpression(compound.right);
            if (compound.op.starts_with("..") || TypeOf(compound.left) != "number" || TypeOf(compound.right) != "number")
                Hold(m_map.Of(compound.left), std::nullopt);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode:
            Hold(m_map.Of(statement.get()), std::nullopt);
            WalkFunction(*static_cast<FunctionDeclarationNode *>(statement.get()));
            return;
        case ASTNodeKind::IfStatement: {
            const auto &branch = *static_cast<IfStatementNode *>(statement.get());
            WalkExpression(branch.condition);
            WalkBlock(branch.thenBranch);
            WalkBlock(branch.elseBranch);
            return;
        }
        case ASTNodeKind::WhileStatement:
        case ASTNodeKind::RepeatStatement:
        case ASTNodeKind::ForNumeric:
        case ASTNodeKind::ForGeneral:
            ForgetWritten(statement.get());
            Region([&] {
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { Walk(body); });
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkExpression(expression); });
            });
            return;
        case ASTNodeKind::BlockStatement:
            Walk(static_cast<BlockStatementNode *>(statement.get())->body);
            return;
        default:
            // of these only closures inside can declare or store
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkExpression(expression); });
            WalkExpression(AsExpression(statement));
            return;
        }
    }
};

static void NameFromLookups(Fission::ScopeMap &map, const std::unordered_map<uint32_t, std::string> &lookups) {
    std::unordered_set<std::string> taken;
    for (const auto &occurrence : map.Occurrences())
        if (occurrence.binding == Fission::ScopeMap::kNone)
            taken.insert(map.NameOf(occurrence));
    std::unordered_map<std::string, int> numbered;
    for (uint32_t id = 0; id < map.Bindings().size(); ++id) {
        const auto &binding = map.Bindings()[id];
        if (binding.kind != Fission::ScopeMap::BindingKind::Local)
            continue;
        // one already called that was named where its scope was checked; a shadow is the shadow renamer's to split
        if (const auto lookup = lookups.find(id); lookup != lookups.end() && lookup->second != binding.name && !binding.uncertain && !binding.exported) {
            std::string name = lookup->second;
            const char *const separator = std::isdigit(static_cast<unsigned char>(name.back())) ? "_" : "";
            for (int &number = numbered.try_emplace(name, 1).first->second; taken.contains(name) || !map.CanRename(id, name);)
                name = std::format("{}{}{}", lookup->second, separator, ++number);
            map.Rename(id, name);
        }
        taken.insert(binding.name);
    }
}

void RobloxTypeInferer::Infer(ASTFunction &ast, bool inferTypes, bool autoNameVariables) {
    Fission::ScopeMap map{ast.statements};
    RobloxTypeWalk walk{map, inferTypes};
    walk.Walk(ast.statements);
    if (autoNameVariables)
        NameFromLookups(map, walk.LookupNames());
}
