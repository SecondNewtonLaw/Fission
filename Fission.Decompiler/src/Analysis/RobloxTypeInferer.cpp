#include "Analysis/RobloxTypeInferer.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Nodes/RootNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <format>
#include <unordered_set>

std::shared_ptr<Expression> RobloxTypeInferer::MakeTypeAnnotation(const std::string &typeName) {
    return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(typeName));
}

std::optional<std::string> RobloxTypeInferer::IdentifierName(const std::shared_ptr<Expression> &expr) {
    if (auto id = NodeCast<IdentifierExpressionNode>(expr); id && id->identifier)
        return id->identifier->name;
    if (auto id = NodeCast<Identifier>(expr))
        return id->name;
    return std::nullopt;
}

// An auto-generated register/loop/closure name (v3, uv_0, arg1, a2, i_4, anon_5_0)
// is a runtime value, never a type. Using it as a type annotation produces invalid
// Luau (`local x: v2 = ...`), so callers must reject these as type names.
static bool IsGeneratedName(const std::string &name) {
    auto digitsFrom = [&](size_t i) { return i < name.size() && std::isdigit(static_cast<unsigned char>(name[i])); };
    if (name.rfind("uv_", 0) == 0)
        return digitsFrom(3);
    if (name.rfind("arg", 0) == 0)
        return digitsFrom(3);
    if (name.rfind("anon_", 0) == 0)
        return digitsFrom(5);
    if (name.rfind("i_", 0) == 0)
        return digitsFrom(2);
    if (name.size() >= 2 && (name[0] == 'v' || name[0] == 'a')) {
        for (size_t i = 1; i < name.size(); ++i)
            if (!std::isdigit(static_cast<unsigned char>(name[i])))
                return false;
        return true;
    }
    return false;
}

std::optional<std::string> RobloxTypeInferer::StringLiteralValue(const std::shared_ptr<Expression> &expr) {
    if (auto str = AsLiteral<StringLiteralNode>(expr))
        return str->value;
    return std::nullopt;
}

std::optional<std::string> RobloxTypeInferer::MemberKeyName(const std::shared_ptr<Expression> &expr) {
    if (auto str = AsLiteral<StringLiteralNode>(expr))
        return str->value;
    return IdentifierName(expr);
}

std::optional<std::string> RobloxTypeInferer::ClassArgument(const std::vector<std::shared_ptr<Expression>> &args, size_t index) {
    if (args.size() <= index)
        return std::nullopt;
    return StringLiteralValue(args[index]);
}

std::optional<std::string>
RobloxTypeInferer::CallReturnType(const std::string &methodName, const std::vector<std::shared_ptr<Expression>> &args, size_t classArgIndex) {
    if (methodName == "FindFirstChild" || methodName == "WaitForChild" || methodName == "FindFirstAncestor")
        return "Instance";
    if (methodName == "FindFirstChildOfClass" || methodName == "FindFirstChildWhichIsA" || methodName == "GetService" ||
        methodName == "FindFirstAncestorOfClass" || methodName == "FindFirstAncestorWhichIsA")
        return ClassArgument(args, classArgIndex).value_or("Instance");

    if (methodName == "lower" || methodName == "upper" || methodName == "rep" || methodName == "reverse")
        return "string";
    if (methodName == "format" || methodName == "char" || methodName == "pack")
        return "string";
    if (methodName == "split")
        return "{string}";
    if (methodName == "byte" || methodName == "len" || methodName == "packsize")
        return "number";
    if (methodName == "find")
        return "number";
    if (methodName == "match" || methodName == "sub")
        return "string";

    if (methodName == "abs" || methodName == "ceil" || methodName == "floor" || methodName == "round" || methodName == "sqrt")
        return "number";
    if (methodName == "sin" || methodName == "cos" || methodName == "tan" || methodName == "asin" || methodName == "acos")
        return "number";
    if (methodName == "atan" || methodName == "atan2" || methodName == "log" || methodName == "log10" || methodName == "exp")
        return "number";
    if (methodName == "min" || methodName == "max" || methodName == "pow" || methodName == "sign" || methodName == "clamp")
        return "number";
    if (methodName == "rad" || methodName == "deg" || methodName == "noise" || methodName == "ldexp")
        return "number";
    if (methodName == "random")
        return "number";

    if (methodName == "insert" || methodName == "remove" || methodName == "sort" || methodName == "clear")
        return std::nullopt;
    if (methodName == "create" || methodName == "freeze" || methodName == "clone")
        return "table";
    if (methodName == "keys" || methodName == "values")
        return "table";
    if (methodName == "concat")
        return "string";
    if (methodName == "maxn" || methodName == "getn")
        return "number";

    if (methodName == "clock" || methodName == "time" || methodName == "difftime")
        return "number";
    if (methodName == "date")
        return "string";

    if (methodName == "create" || methodName == "wrap")
        return "thread";
    if (methodName == "resume")
        return "boolean";
    if (methodName == "status")
        return "string";
    if (methodName == "running")
        return "thread";
    if (methodName == "isyieldable")
        return "boolean";

    if (methodName == "band" || methodName == "bor" || methodName == "bxor" || methodName == "bnot")
        return "number";
    if (methodName == "lshift" || methodName == "rshift" || methodName == "arshift")
        return "number";
    if (methodName == "lrotate" || methodName == "rrotate" || methodName == "extract" || methodName == "replace")
        return "number";
    if (methodName == "countlz" || methodName == "countrz")
        return "number";
    if (methodName == "btest")
        return "boolean";

    if (methodName == "tostring")
        return "string";
    if (methodName == "fromstring")
        return "buffer";

    return std::nullopt;
}

// A dot-call on a named stdlib table (`table.create`, `coroutine.create`, `buffer.create`) is library-gated:
// the same method name returns a different type per library, so the receiver-agnostic CallReturnType
// mis-resolves it (first match wins). Resolve by the receiver table name here instead.
std::optional<std::string> RobloxTypeInferer::LibraryFunctionType(const std::string &library, const std::string &methodName) {
    if (library == "string") {
        if (methodName == "lower" || methodName == "upper" || methodName == "rep" || methodName == "reverse" || methodName == "format" || methodName == "sub" ||
            methodName == "match" || methodName == "gsub" || methodName == "char" || methodName == "pack")
            return "string";
        if (methodName == "byte" || methodName == "len" || methodName == "find" || methodName == "packsize")
            return "number";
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
        if (methodName == "find" || methodName == "maxn" || methodName == "getn")
            return "number";
        return std::nullopt;
    }
    if (library == "math")
        return "number";
    if (library == "bit32") {
        if (methodName == "btest")
            return "boolean";
        return "number";
    }
    if (library == "coroutine") {
        if (methodName == "create" || methodName == "wrap")
            return "thread";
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

std::optional<std::string>
RobloxTypeInferer::CallAutoName(const std::string &methodName, const std::vector<std::shared_ptr<Expression>> &args, size_t classArgIndex) {
    if (methodName == "GetService")
        return ClassArgument(args, classArgIndex);
    if (methodName == "FindFirstChild" || methodName == "WaitForChild" || methodName == "FindFirstAncestor" || methodName == "FindFirstChildOfClass" ||
        methodName == "FindFirstChildWhichIsA" || methodName == "FindFirstAncestorOfClass" || methodName == "FindFirstAncestorWhichIsA")
        if (auto name = ClassArgument(args, classArgIndex))
            return ScopeAwareRenamer::LowerFirst(*name);
    return std::nullopt;
}

std::optional<std::string> RobloxTypeInferer::GlobalFunctionType(const std::string &name, const std::vector<std::shared_ptr<Expression>> &args) {
    if (name == "assert")
        return "boolean";
    if (name == "type" || name == "typeof")
        return "string";
    if (name == "tostring")
        return "string";
    if (name == "tonumber")
        return "number";
    if (name == "rawequal" || name == "rawget")
        return "boolean";
    if (name == "rawlen")
        return "number";
    if (name == "setmetatable") {
        // `setmetatable(x, MyClass)` is conventionally typed as the class, but only
        // when the metatable is a real named identifier; an auto-generated local
        // (v2, uv_0, ...) is a value, not a type, and must fall back to `table`.
        if (args.size() >= 2)
            if (auto secondType = IdentifierName(args[1]); secondType && !IsGeneratedName(*secondType))
                return *secondType;
        return "table";
    }
    if (name == "require" || name == "newproxy")
        return "table";
    if (name == "pairs" || name == "ipairs")
        return "(...any) -> ...any";
    if (name == "loadstring")
        return "(...any) -> ...any";
    if (name == "collectgarbage" || name == "gcinfo" || name == "tick" || name == "time" || name == "elapsedTime")
        return "number";
    if (name == "getfenv")
        return "table";
    (void)args;
    return std::nullopt;
}

std::optional<std::string> RobloxTypeInferer::LibraryReceiverMethodType(const std::string &receiverType, const std::string &methodName) {
    if (receiverType == "string") {
        if (methodName == "lower" || methodName == "upper" || methodName == "rep" || methodName == "reverse")
            return "string";
        if (methodName == "format" || methodName == "sub")
            return "string";
        if (methodName == "len" || methodName == "byte")
            return "number";
        if (methodName == "find" || methodName == "match")
            return "string";
        if (methodName == "gsub")
            return "string";
        if (methodName == "gmatch")
            return "(...any) -> ...any";
        if (methodName == "split")
            return "{string}";
    }
    if (receiverType == "number") {
        (void)methodName;
    }
    return std::nullopt;
}

std::optional<std::string> RobloxTypeInferer::LiteralType(const std::shared_ptr<Expression> &expr) {
    if (AsLiteral<StringLiteralNode>(expr))
        return "string";
    if (AsLiteral<NumberLiteralNode>(expr))
        return "number";
    if (AsLiteral<IntegerLiteralNode>(expr))
        return "integer";
    if (AsLiteral<BooleanLiteralNode>(expr))
        return "boolean";
    if (AsLiteral<VectorNode>(expr))
        return "Vector3";
    if (AsLiteral<NilLiteralNode>(expr))
        return "nil";
    return std::nullopt;
}

std::string RobloxTypeInferer::SanitizeIdentifier(std::string name) {
    for (auto &ch : name)
        if (!std::isalnum(static_cast<unsigned char>(ch)) && ch != '_')
            ch = '_';
    if (name.empty())
        return {};
    if (std::isdigit(static_cast<unsigned char>(name.front())))
        name.insert(name.begin(), '_');
    return name;
}

void RobloxTypeInferer::AnnotateCallReturn(CallExpressionNode *call, const std::optional<std::string> &type, TypeEnv &env) {
    if (!type || call->rets.empty())
        return;
    if (call->retTypes.size() < call->rets.size())
        call->retTypes.resize(call->rets.size());
    if (*type != "table")
        call->retTypes[0] = MakeTypeAnnotation(*type);
    if (auto retName = IdentifierName(call->rets[0]))
        env.Set(*retName, *type);
}

void RobloxTypeInferer::AnnotateCallReturn(NameCallExpressionNode *call, const std::optional<std::string> &type, TypeEnv &env) {
    if (!type || call->rets.empty())
        return;
    if (call->retTypes.size() < call->rets.size())
        call->retTypes.resize(call->rets.size());
    if (*type != "table")
        call->retTypes[0] = MakeTypeAnnotation(*type);
    if (auto retName = IdentifierName(call->rets[0]))
        env.Set(*retName, *type);
}

std::optional<std::string> RobloxTypeInferer::ExpressionType(const std::shared_ptr<Expression> &expr, const TypeEnv &env) {
    if (!expr)
        return std::nullopt;

    if (auto literalType = LiteralType(expr))
        return literalType;

    if (auto name = IdentifierName(expr)) {
        if (*name == "game")
            return "DataModel";
        if (*name == "workspace")
            return "Workspace";
        if (*name == "script")
            return "LuaSourceContainer";
        if (env.contains(*name))
            return env.at(*name);
    }

    if (auto member = NodeCast<MemberExpressionNode>(expr)) {
        auto tableName = IdentifierName(member->table);
        auto keyName = MemberKeyName(member->key);
        if (tableName && keyName) {
            if (*tableName == "script" && *keyName == "Parent")
                return "Instance";
            if (*tableName == "game" && *keyName == "Workspace")
                return "Workspace";
        }
    }

    if (auto nameCall = NodeCast<NameCallExpressionNode>(expr)) {
        if (auto methodName = IdentifierName(nameCall->callWhat)) {
            if (auto result = CallReturnType(*methodName, nameCall->arguments, 0))
                return result;
            if (auto receiverType = ExpressionType(nameCall->calledOn, env))
                if (auto result = LibraryReceiverMethodType(*receiverType, *methodName))
                    return result;
        }
    }

    if (auto call = NodeCast<CallExpressionNode>(expr)) {
        if (auto member = NodeCast<MemberExpressionNode>(call->callee)) {
            if (auto methodName = MemberKeyName(member->key)) {
                const auto libName = IdentifierName(member->table);
                if (libName && *libName == "Instance" && *methodName == "new")
                    return ClassArgument(call->arguments, 0).value_or("Instance");
                if (libName)
                    if (auto result = LibraryFunctionType(*libName, *methodName))
                        return result;
                if (auto result = CallReturnType(*methodName, call->arguments, 1))
                    return result;
            }
        }
        if (auto globalId = NodeCast<IdentifierExpressionNode>(call->callee)) {
            if (auto gname = IdentifierName(globalId))
                if (auto result = GlobalFunctionType(*gname, call->arguments))
                    return result;
        }
    }

    return std::nullopt;
}

std::optional<std::string> RobloxTypeInferer::ExpressionAutoName(const std::shared_ptr<Expression> &expr) {
    // `guard and lookup` and `lookup or fallback` hold the lookup when it is not nil
    if (auto binary = NodeCast<BinaryExpressionNode>(expr); binary && (binary->op == "and" || binary->op == "or"))
        return ExpressionAutoName(binary->op == "and" ? binary->right : binary->left);
    if (auto nameCall = NodeCast<NameCallExpressionNode>(expr)) {
        if (auto methodName = IdentifierName(nameCall->callWhat))
            if (auto result = CallAutoName(*methodName, nameCall->arguments, 0))
                return result;
    }

    if (auto call = NodeCast<CallExpressionNode>(expr)) {
        if (auto member = NodeCast<MemberExpressionNode>(call->callee)) {
            if (auto methodName = MemberKeyName(member->key))
                if (auto result = CallAutoName(*methodName, call->arguments, 1))
                    return result;
        }
    }

    return std::nullopt;
}

std::string RobloxTypeInferer::ResolveAutoName(const std::string &currentName, const std::string &wantedName) {
    auto clean = SanitizeIdentifier(wantedName);
    if (clean.empty())
        return currentName;
    // a binding already called that was named where its scope was checked; a shadow is the shadow renamer's to split
    if (currentName == clean) {
        m_autoNames.insert(clean);
        return currentName;
    }
    if (!m_names.contains(clean)) {
        m_names.erase(currentName);
        m_names.insert(clean);
        m_autoNames.insert(clean);
        return clean;
    }

    std::string prefixed;
    do {
        prefixed = std::format("v{}_{}", ++m_autoNameCounter, clean);
    } while (m_names.contains(prefixed));
    if (currentName != clean)
        m_names.erase(currentName);
    m_names.insert(prefixed);
    m_autoNames.insert(prefixed);
    return prefixed;
}

void RobloxTypeInferer::RenameIdentifier(const std::shared_ptr<Expression> &expr, const std::string &name) {
    if (auto id = NodeCast<IdentifierExpressionNode>(expr); id && id->identifier)
        id->identifier->name = name;
    else if (auto identifier = NodeCast<Identifier>(expr))
        identifier->name = name;
}

void RobloxTypeInferer::RegisterExistingNames(const std::vector<std::shared_ptr<Statement>> &stmts) {
    for (const auto &stmt : stmts) {
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            if (auto name = IdentifierName(decl->identifier))
                m_names.insert(*name);
        } else if (auto exprStmt = NodeCast<ExpressionStatementNode>(stmt)) {
            if (auto call = NodeCast<CallExpressionNode>(exprStmt->expression)) {
                for (const auto &ret : call->rets)
                    if (auto name = IdentifierName(ret))
                        m_names.insert(*name);
            } else if (auto nameCall = NodeCast<NameCallExpressionNode>(exprStmt->expression)) {
                for (const auto &ret : nameCall->rets)
                    if (auto name = IdentifierName(ret))
                        m_names.insert(*name);
            }
        }
    }
}

void RobloxTypeInferer::VisitNode(const std::shared_ptr<ASTNode> &node) {
    if (node)
        node->Accept(this);
}

void RobloxTypeInferer::VisitStatementList(const std::vector<std::shared_ptr<Statement>> &stmts) {
    const auto types = m_env.Mark(), renames = m_renames.Mark();
    if (m_autoNameVariables)
        RegisterExistingNames(stmts);
    for (const auto &stmt : stmts)
        VisitNode(stmt);
    m_env.Rollback(types);
    m_renames.Rollback(renames);
}

void RobloxTypeInferer::Infer(ASTFunction &ast, bool inferTypes, bool autoNameVariables) {
    m_inferTypes = inferTypes;
    m_autoNameVariables = autoNameVariables;
    // a generated local named after a global read in its scope would capture that read
    if (autoNameVariables) {
        std::unordered_set<std::string> globals;
        for (const auto &statement : ast.statements)
            ScopeAwareRenamer::CollectGlobalNames(statement, globals);
        m_names.insert(globals.begin(), globals.end());
    }
    VisitStatementList(ast.statements);
}

void RobloxTypeInferer::Visit(IntegerLiteralNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(Identifier *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(CommentNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(BreakStatementNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(ContinueStatementNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(StringLiteralNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(NumberLiteralNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(BooleanLiteralNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(IdentifierExpressionNode *lpNode) {
    if (lpNode->identifier && m_renames.contains(lpNode->identifier->name))
        lpNode->identifier->name = m_renames.at(lpNode->identifier->name);
}
void RobloxTypeInferer::Visit(NilLiteralNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(NoExpressionNode *lpNode) { (void)lpNode; }
void RobloxTypeInferer::Visit(VarArgExpression *lpNode) { (void)lpNode; }

void RobloxTypeInferer::Visit(RootNode *lpNode) {
    for (const auto &stmt : lpNode->programBody)
        VisitNode(stmt);
}

void RobloxTypeInferer::Visit(FunctionArgumentExpression *lpNode) { VisitNode(lpNode->argumentName); }
void RobloxTypeInferer::Visit(VectorNode *lpNode) { (void)lpNode; }

void RobloxTypeInferer::Visit(FunctionDeclarationNode *lpNode) {
    if (lpNode->lpFunctionBody)
        VisitStatementList(lpNode->lpFunctionBody->body);
}

void RobloxTypeInferer::Visit(ClassDeclarationNode *lpNode) {
    for (const auto &method : lpNode->methods)
        if (method)
            Visit(method.get());
}

void RobloxTypeInferer::Visit(CallExpressionNode *lpNode) {
    VisitNode(lpNode->callee);
    for (const auto &arg : lpNode->arguments)
        VisitNode(arg);
}

void RobloxTypeInferer::Visit(NameCallExpressionNode *lpNode) {
    VisitNode(lpNode->calledOn);
    VisitNode(lpNode->callWhat);
    for (const auto &arg : lpNode->arguments)
        VisitNode(arg);
}

void RobloxTypeInferer::Visit(UnaryExpressionNode *lpNode) { VisitNode(lpNode->operand); }

void RobloxTypeInferer::Visit(IndexExpressionNode *lpNode) {
    VisitNode(lpNode->left);
    VisitNode(lpNode->right);
}

void RobloxTypeInferer::Visit(MemberExpressionNode *lpNode) {
    VisitNode(lpNode->table);
    VisitNode(lpNode->key);
}

void RobloxTypeInferer::Visit(ReturnStatementNode *lpNode) {
    for (const auto &value : lpNode->returnValues)
        VisitNode(value);
}

void RobloxTypeInferer::Visit(ExpressionStatementNode *lpNode) {
    // the call's arguments read the bindings its declared results shadow
    VisitNode(lpNode->expression);
    if (auto call = NodeCast<CallExpressionNode>(lpNode->expression)) {
        if (m_inferTypes)
            AnnotateCallReturn(call.get(), ExpressionType(call, m_env), m_env);
        if (m_autoNameVariables && call->bIsLocalDeclaration)
            for (const auto &ret : call->rets)
                if (auto name = IdentifierName(ret))
                    m_renames.Erase(*name);
        // a store into an existing binding keeps that binding's name; only a declaration may take a new one
        if (m_autoNameVariables && !call->bIsLocalDeclaration)
            for (const auto &ret : call->rets)
                VisitNode(ret);
        if (m_autoNameVariables && call->bIsLocalDeclaration && !call->rets.empty())
            if (auto current = IdentifierName(call->rets[0]))
                if (auto wanted = ExpressionAutoName(call)) {
                    auto resolved = ResolveAutoName(*current, *wanted);
                    RenameIdentifier(call->rets[0], resolved);
                    if (resolved != *current) {
                        m_renames.Set(*current, resolved);
                        if (m_env.contains(*current))
                            m_env.Set(resolved, m_env.at(*current));
                    }
                }
    } else if (auto nameCall = NodeCast<NameCallExpressionNode>(lpNode->expression)) {
        if (m_inferTypes)
            AnnotateCallReturn(nameCall.get(), ExpressionType(nameCall, m_env), m_env);
        if (m_autoNameVariables && nameCall->bIsLocalDeclaration)
            for (const auto &ret : nameCall->rets)
                if (auto name = IdentifierName(ret))
                    m_renames.Erase(*name);
        if (m_autoNameVariables && !nameCall->bIsLocalDeclaration)
            for (const auto &ret : nameCall->rets)
                VisitNode(ret);
        if (m_autoNameVariables && nameCall->bIsLocalDeclaration && !nameCall->rets.empty())
            if (auto current = IdentifierName(nameCall->rets[0]))
                if (auto wanted = ExpressionAutoName(nameCall)) {
                    auto resolved = ResolveAutoName(*current, *wanted);
                    RenameIdentifier(nameCall->rets[0], resolved);
                    if (resolved != *current) {
                        m_renames.Set(*current, resolved);
                        if (m_env.contains(*current))
                            m_env.Set(resolved, m_env.at(*current));
                    }
                }
    }
}

void RobloxTypeInferer::Visit(BlockStatementNode *lpNode) { VisitStatementList(lpNode->body); }

void RobloxTypeInferer::Visit(WhileStatementNode *lpNode) {
    VisitNode(lpNode->condition);
    if (lpNode->body)
        VisitStatementList(lpNode->body->body);
}

void RobloxTypeInferer::Visit(IfStatementNode *lpNode) {
    VisitNode(lpNode->condition);
    if (lpNode->thenBranch)
        VisitStatementList(lpNode->thenBranch->body);
    if (lpNode->elseBranch)
        VisitStatementList(lpNode->elseBranch->body);
}

void RobloxTypeInferer::Visit(AssignmentStatementNode *lpNode) {
    if (m_inferTypes)
        if (auto name = IdentifierName(lpNode->left))
            if (auto type = ExpressionType(lpNode->right, m_env))
                m_env.Set(*name, *type);
    VisitNode(lpNode->left);
    VisitNode(lpNode->right);
    for (const auto &target : lpNode->extraLeft)
        VisitNode(target);
    for (const auto &value : lpNode->extraRight)
        VisitNode(value);
}

void RobloxTypeInferer::Visit(TableBinaryExpressionNode *lpNode) { Visit(static_cast<BinaryExpressionNode *>(lpNode)); }

void RobloxTypeInferer::Visit(BinaryExpressionNode *lpNode) {
    VisitNode(lpNode->left);
    VisitNode(lpNode->right);
}

void RobloxTypeInferer::Visit(IfExpressionNode *lpNode) {
    VisitNode(lpNode->condition);
    VisitNode(lpNode->thenExpr);
    VisitNode(lpNode->elseExpr);
}

void RobloxTypeInferer::Visit(CompoundBinaryExpressionNode *lpNode) {
    VisitNode(lpNode->left);
    VisitNode(lpNode->right);
}

void RobloxTypeInferer::Visit(VariableDeclarationNode *lpNode) {
    auto type = ExpressionType(lpNode->value, m_env);
    if (m_inferTypes && type) {
        if (!lpNode->type && *type != "table") {
            lpNode->type = MakeTypeAnnotation(*type);
            lpNode->bInferredType = true;
        }
        if (auto name = IdentifierName(lpNode->identifier))
            m_env.Set(*name, *type);
    }
    // the initializer reads the binding this declaration shadows
    VisitNode(lpNode->value);
    if (m_autoNameVariables)
        if (auto current = IdentifierName(lpNode->identifier)) {
            m_renames.Erase(*current);
            if (auto wanted = ExpressionAutoName(lpNode->value)) {
                auto resolved = ResolveAutoName(*current, *wanted);
                RenameIdentifier(lpNode->identifier, resolved);
                if (resolved != *current) {
                    m_renames.Set(*current, resolved);
                    if (m_env.contains(*current))
                        m_env.Set(resolved, m_env.at(*current));
                }
            }
        }
}

void RobloxTypeInferer::Visit(TableLiteralNode *lpNode) {
    // a `name = value` field's name is a key, not a binding a rename may rewrite; `[k] = v` is a TableBinaryExpression
    for (const auto &entry : lpNode->expressions)
        if (const auto field = NodeCast<BinaryExpressionNode>(entry); field && field->op == "=")
            VisitNode(field->right);
        else
            VisitNode(entry);
}

void RobloxTypeInferer::Visit(ForNumericNode *lpNode) {
    VisitNode(lpNode->loopVariable);
    VisitNode(lpNode->startVariable);
    VisitNode(lpNode->increaseBy);
    VisitNode(lpNode->maxIncreased);
    if (lpNode->lpLoopBody)
        VisitStatementList(lpNode->lpLoopBody->body);
}

void RobloxTypeInferer::Visit(ForGeneralNode *lpNode) {
    for (const auto &var : lpNode->loopVariables)
        VisitNode(var);
    VisitNode(lpNode->generator);
    VisitNode(lpNode->state);
    VisitNode(lpNode->index);
    if (lpNode->body)
        VisitStatementList(lpNode->body->body);
}

void RobloxTypeInferer::Visit(RepeatStatementNode *lpNode) {
    if (lpNode->body)
        VisitStatementList(lpNode->body->body);
    VisitNode(lpNode->condition);
}
