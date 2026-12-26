//
// Created by Dottik on 1/12/2025.
//

#pragma once
#include "FissionAllocator.hpp"
#include "Visitor.hpp"

#include <array>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <variant>
#include <vector>

// A generated-shaped debug name (`v3`, `arg0`) travels under this prefix so rewriters do not take it for an automatic name.
inline constexpr std::string_view kReservedNamePrefix = "__fission_dbg_";

// Classes of one name go under their name, this and a number until ClassNameRestorer runs.
inline constexpr std::string_view kClassNameMark = "__fission_class";

inline std::string RestoreReservedNames(std::string text) {
    for (size_t at = text.find(kReservedNamePrefix); at != std::string::npos; at = text.find(kReservedNamePrefix, at))
        text.erase(at, kReservedNamePrefix.size());
    return text;
}

class Visitor;
enum class LiteralNodeKind : uint8_t { Unknown, Nil, Boolean, Number, Integer, String, Table, Vector };
enum class ASTNodeKind {
    LiteralValue,
    FunctionDeclarationNode,

    /**
     *  @brief Represents a generic expression.
     ***/
    ExpressionStatement,
    /**
     *  @brief Represents a variable/ identifier.
     ***/
    Identifier,

    IdentifierExpression,

    /**
     *  @brief Represents function expressions for anonymous functions (functions with no debugname)
     ***/
    FunctionExpression,
    /**
     *  @brief Represents a call expression.
     ***/
    CallExpression,
    /**
     *  @brief Represents a call to a method of an object/ table.
     ***/
    MethodCallExpression,
    /**
     *  @brief Represents binary expressions.
     ***/
    BinaryExpression,
    /**
     *  @brief Represents a Luau `if <c> then <a> else <b>` expression (ternary / value-if).
     ***/
    IfExpression,
    /**
     *  @brief Represents unary expressions.
     ***/
    UnaryExpression,
    /**
     *  @brief Represents indexing into a table with a known key that can be indexed via dot-indexing.
     ***/
    MemberExpression,
    /**
     *  @brief Represents indexing into a table with a key that is not known in the constants table or cannot be
     *  represented by dot-indexing.
     ***/
    IndexExpression,
    /**
     * @brief Represents a index expression with stuff to return
     */
    ReturnExpression,
    /**
     *  @brief Represents the program root (main procedure/prototype).
     ***/
    Root,
    /**
     *  @brief Represents a source comment.
     ***/
    Comment,
    /**
     *  @brief Represents a function parameter/ argument.
     ***/
    FunctionArgument,
    /**
     *  @brief Represents a local variable declaration.
     ***/
    VariableDeclaration,
    /**
     *  @brief Represents a compound assignment (e.g. `a += b`).
     ***/
    CompoundAssignment,
    /**
     *  @brief Represents a bracketed binary expression used as a table key.
     ***/
    TableBinaryExpression,
    /**
     *  @brief Represents a vararg expression (`...`).
     ***/
    VarArgExpression,
    /**
     *  @brief Represents an absent/ elided expression placeholder.
     ***/
    NoExpression,
    /**
     *  @brief Represents a block of statements.
     ***/
    BlockStatement,
    /**
     *  @brief Represents an assignment statement.
     ***/
    AssignmentStatement,
    /**
     *  @brief Represents an if/ elseif/ else statement.
     ***/
    IfStatement,
    /**
     *  @brief Represents a while loop.
     ***/
    WhileStatement,
    /**
     *  @brief Represents a repeat-until loop.
     ***/
    RepeatStatement,
    /**
     *  @brief Represents a numeric for loop.
     ***/
    ForNumeric,
    /**
     *  @brief Represents a generic for-in loop.
     ***/
    ForGeneral,
    /**
     *  @brief Represents a break statement.
     ***/
    BreakStatement,
    /**
     *  @brief Represents a continue statement.
     ***/
    ContinueStatement,
    /**
     *  @brief Represents a V10 Luau `class ... end` declaration.
     ***/
    ClassDeclaration,

    Unknown
};

class ASTNode {
  public:
    virtual ~ASTNode() = default;
    ASTNodeKind nodeKind = ASTNodeKind::Unknown;
    LiteralNodeKind literalKind = LiteralNodeKind::Unknown;
    // the stamp of the last marking walk that reached this node (see NextVisitStamp)
    mutable uint32_t visitStamp = 0;
    virtual void Accept(Visitor *visitor) { (void)visitor; }
};

// A walk that marks nodes takes a fresh stamp; a node already carrying it was reached twice in that walk.
inline uint32_t NextVisitStamp() {
    thread_local uint32_t stamp = 0;
    return ++stamp;
}

inline bool MarkVisited(const ASTNode *node, uint32_t stamp) {
    if (node->visitStamp == stamp)
        return false;
    node->visitStamp = stamp;
    return true;
}

class Statement : public ASTNode {
  public:
    // instruction index the lifter emitted this statement for, or -1
    int32_t originPc = -1;
    // InlineSourceMap source whose inlined body the statement came from; -1 for the function's own code, -2 when unknown
    int32_t inlineSource = -2;
    // source line of originPc, or -1
    int32_t sourceLine = -1;
    // for a store, the test of a branch and the first arm of an `if`: lines from the last line of its code to the code compiled right behind it, or -1
    int32_t linesBehind = -1;
};
class Expression : public Statement {
  public:
};
class Declaration : public Statement {
  public:
};

class FunctionArgumentExpression : public Statement {
  public:
    std::shared_ptr<Expression> argumentName;
    std::optional<std::shared_ptr<Expression>> type = std::nullopt;
    explicit FunctionArgumentExpression(std::shared_ptr<Expression> argName, const std::optional<std::shared_ptr<Expression>> &tt)
        : argumentName(std::move(argName)), type(tt) {
        this->nodeKind = ASTNodeKind::FunctionArgument;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class Identifier : public Declaration {
  public:
    std::string name{};
    // A global read or write; its name can match a generated local's (`v0`) without being one.
    bool bIsGlobal = false;
    // A renamer's name for a generated local (`vN`): still a lifter temporary, not a source local.
    bool bSynthetic = false;
    // its register stayed allocated past its only read in the bytecode: a source local, not a temporary to fuse
    bool bHeldRegister = false;
    // a merged value the bytecode reads as it reads a local: foldable but never fused into its reader
    bool bCopiedMerge = false;
    // the bytecode computed it in place for the one operation that reads it: never a local of the source
    bool bTemporary = false;
    // where a declaration by the lifter names a local: its register
    int16_t reg = -1;
    // where a write names a variable that closures share: how many of the loops around it the variable outlives
    int16_t outlivedLoops = -1;
    explicit Identifier(std::string name) : name(std::move(name)) { this->nodeKind = ASTNodeKind::Identifier; }
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class BlockStatementNode : public Statement {
  public:
    std::vector<std::shared_ptr<Statement>> body;
    // Emit an explicit scope for register-reuse phases.
    bool bEmitAsDoBlock = false;
    // the body of a function whose bytecode creates no closure
    bool bHoldsNoFunction = false;
    // the arm of an `if` ends in a jump with a line of its own, as `continue` has
    bool bWroteJump = false;
    BlockStatementNode() { this->nodeKind = ASTNodeKind::BlockStatement; }
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class AssignmentStatementNode : public Statement {
  public:
    std::shared_ptr<Expression> left;
    std::shared_ptr<Expression> right;
    // a MOVE from a call made right above `v`: `v = f()` into the local declared last, which `local v = X or f()` would call in place
    bool bFromCallTemp = false;
    // one element of a list the compiler stored with SETLIST, written out because its constructor could not be folded
    bool bListItem = false;
    // the store is `listIndex` of the `listCount` that `a, b = x, y` compiled to, `listStore` naming the first; -1 for a store of its own
    int32_t listStore = -1;
    uint16_t listIndex = 0, listCount = 0;
    // its value, and the table and key it stores to, were computed into registers of the list's own
    bool bListValue = false, bListTable = false, bListKey = false;
    // only their shared line tells its stores from statements
    bool bListByLine = false;
    // the targets and values after the first of `a, b = x, y`
    std::vector<std::shared_ptr<Expression>> extraLeft, extraRight;
    AssignmentStatementNode(const std::shared_ptr<Expression> &l, const std::shared_ptr<Expression> &r) : left(l), right(r) {
        this->nodeKind = ASTNodeKind::AssignmentStatement;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class IfStatementNode : public Statement {
  public:
    std::shared_ptr<Expression> condition;
    std::shared_ptr<BlockStatementNode> thenBranch;
    std::shared_ptr<BlockStatementNode> elseBranch;
    // the lifter placed the jump target first; the source's `then` is the else arm
    bool bFallthroughInElse = false;
    // lowest register a temporary the test reads sits in; -1 when unknown
    int32_t conditionTemp = -1;
    // the source closes with an empty `else`, which the compiler still jumps over
    bool bEmptyElse = false;
    // the source opens with an empty `then`, which the compiler still jumps over
    bool bEmptyThen = false;
    // the test fell into a jump the graph threaded away: the arm it led to compiled to its own jump
    bool bArmJumped = false;
    IfStatementNode() { this->nodeKind = ASTNodeKind::IfStatement; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class WhileStatementNode : public Statement {
  public:
    std::shared_ptr<Expression> condition;
    std::shared_ptr<BlockStatementNode> body;
    WhileStatementNode() { this->nodeKind = ASTNodeKind::WhileStatement; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class RepeatStatementNode : public Statement {
  public:
    std::shared_ptr<Expression> condition;
    std::shared_ptr<BlockStatementNode> body;
    // a loop of the program's, unlike an `until true` the lifter writes for a block with a way out
    bool bCompiled = false;
    RepeatStatementNode() { this->nodeKind = ASTNodeKind::RepeatStatement; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class CompoundBinaryExpressionNode : public Expression {
  public:
    std::string op;
    std::shared_ptr<Expression> left, right;
    CompoundBinaryExpressionNode(const std::string &op, const std::shared_ptr<Expression> &left, const std::shared_ptr<Expression> &right)
        : op(op), left(left), right(right) {
        this->nodeKind = ASTNodeKind::CompoundAssignment;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class BinaryExpressionNode : public Expression {
  public:
    std::string op;
    std::shared_ptr<Expression> left, right;
    // a power whose exponent lay in a register, which the VM leaves to `pow` as the compiler does
    bool bRaisedByRegister = false;
    BinaryExpressionNode(const std::string &op, const std::shared_ptr<Expression> &left, const std::shared_ptr<Expression> &right)
        : op(op), left(left), right(right) {
        this->nodeKind = ASTNodeKind::BinaryExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class TableBinaryExpressionNode : public BinaryExpressionNode {
  public:
    TableBinaryExpressionNode(const std::string &op, const std::shared_ptr<Expression> &left, const std::shared_ptr<Expression> &right)
        : BinaryExpressionNode(op, left, right) {
        this->nodeKind = ASTNodeKind::TableBinaryExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

// A Luau if-expression. Nested else expressions form elseif chains.
class IfExpressionNode : public Expression {
  public:
    std::shared_ptr<Expression> condition;
    std::shared_ptr<Expression> thenExpr;
    std::shared_ptr<Expression> elseExpr;
    IfExpressionNode(std::shared_ptr<Expression> condition, std::shared_ptr<Expression> thenExpr, std::shared_ptr<Expression> elseExpr)
        : condition(std::move(condition)), thenExpr(std::move(thenExpr)), elseExpr(std::move(elseExpr)) {
        this->nodeKind = ASTNodeKind::IfExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class UnaryExpressionNode : public Expression {
  public:
    std::string op;
    std::shared_ptr<Expression> operand;
    // an instruction of its own computes it, as only the operator written there compiles to
    bool bComputed = false;

    UnaryExpressionNode(std::string op, std::shared_ptr<Expression> operand) : op(std::move(op)), operand(std::move(operand)) {
        this->nodeKind = ASTNodeKind::UnaryExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class IndexExpressionNode : public Expression {
  public:
    std::shared_ptr<Expression> left, right;

    IndexExpressionNode(std::shared_ptr<Expression> left, std::shared_ptr<Expression> right) : left(std::move(left)), right(std::move(right)) {
        this->nodeKind = ASTNodeKind::IndexExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class MemberExpressionNode : public Expression {
  public:
    std::shared_ptr<Expression> table; // may be nil for inlined expressions, particularly used in TABLE initializations.
    std::shared_ptr<Expression> key;

    MemberExpressionNode(std::shared_ptr<Expression> keyExpression) : key(std::move(keyExpression)) {
        this->nodeKind = ASTNodeKind::MemberExpression;
        table = nullptr;
    }

    MemberExpressionNode(std::shared_ptr<Expression> table, std::string keyName)
        : table(std::move(table)), key(std::dynamic_pointer_cast<Expression>(Fission::MakeShared<StringLiteralNode>(std::move(keyName)))) {
        this->nodeKind = ASTNodeKind::MemberExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class IdentifierExpressionNode : public Expression {
  public:
    std::shared_ptr<Identifier> identifier;
    IdentifierExpressionNode(std::shared_ptr<Identifier> id) : identifier(id) { this->nodeKind = ASTNodeKind::IdentifierExpression; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class VariableDeclarationNode : public Declaration {
  public:
    std::shared_ptr<Expression> identifier;
    std::shared_ptr<Expression> value;
    bool bExported = false;
    bool bConst = false;
    // unread on purpose (it pins a closure capture); dead-local elimination must keep it
    bool bRetain = false;
    // its initializer was a pure store overwritten before any read, and dropped
    bool bDroppedStore = false;
    // the register the lifter declared it in, and the register its call ran in above the statement's other targets
    int16_t declRegister = -1, listTemp = -1;
    // where in a table the open end of its list goes: this local packs it, and the next statement moves it there
    int32_t listTail = 0;
    std::optional<std::shared_ptr<Expression>> type = std::nullopt;
    // `type` was inferred from the value; the bytecode declared none
    bool bInferredType = false;
    // the names and values after the first of `local a, b = x, y`
    std::vector<std::shared_ptr<Expression>> extraIdentifiers, extraValues;
    // per extra name, its annotation or null; empty when none is typed
    std::vector<std::shared_ptr<Expression>> extraTypes;
    VariableDeclarationNode(std::shared_ptr<Identifier> identifier) : identifier(Fission::MakeShared<IdentifierExpressionNode>(identifier)), value(nullptr) {
        this->nodeKind = ASTNodeKind::VariableDeclaration;
    }
    VariableDeclarationNode(std::shared_ptr<Expression> identifier, std::shared_ptr<Expression> expr) : identifier(identifier), value(expr) {
        this->nodeKind = ASTNodeKind::VariableDeclaration;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class LiteralNode : public Expression {
  public:
    bool bUseParenthesis = false;
    bool bIsTableLiteral = false;
};

class NilLiteralNode : public LiteralNode {
  public:
    NilLiteralNode() {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Nil;
    }
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class BooleanLiteralNode : public LiteralNode {
  public:
    bool value;
    BooleanLiteralNode(bool v) : value(v) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Boolean;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class NumberLiteralNode : public LiteralNode {
  public:
    double value;
    NumberLiteralNode(double v) : value(v) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Number;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class IntegerLiteralNode : public LiteralNode {
  public:
    int64_t value;
    IntegerLiteralNode(int64_t v) : value(v) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Integer;
    }
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class StringLiteralNode : public LiteralNode {
  public:
    std::string value;
    StringLiteralNode(std::string v) : value(v) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::String;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class TableLiteralNode : public LiteralNode {
  public:
    std::vector<std::shared_ptr<Expression>> expressions;
    // encoded hash size of the NEWTABLE this literal was lifted from; -1 when it came from elsewhere
    int32_t newTableHashSize = -1;
    // the array items that NEWTABLE makes room for
    int32_t newTableArraySize = 0;
    // record fields its template names whose stores are not among the entries; a slot left for one holds nil
    std::set<std::string> unfilled;
    // the most keyed fields its NEWTABLE makes room for beside a list: all of them its constructor's where that names the list
    size_t keyedBesideList = 0;
    TableLiteralNode() : expressions() {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->bIsTableLiteral = true;
        this->literalKind = LiteralNodeKind::Table;
    }
    TableLiteralNode(const std::vector<std::shared_ptr<Expression>> &expressions) : expressions(expressions) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->bIsTableLiteral = true;
        this->literalKind = LiteralNodeKind::Table;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class VectorNode : public LiteralNode {
  public:
    using Float = std::array<float, 4>;
    using Double = std::array<double, 4>;

    std::variant<Float, Double> components{Float{}};

    VectorNode() {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Vector;
    }
    VectorNode(Float values) : components(values) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Vector;
    }
    VectorNode(Double values) : components(values) {
        this->nodeKind = ASTNodeKind::LiteralValue;
        this->literalKind = LiteralNodeKind::Vector;
    }
    VectorNode(const float x, const float y, const float z, const float w) : VectorNode(Float{x, y, z, w}) {}
    VectorNode(const double x, const double y, const double z, const double w) : VectorNode(Double{x, y, z, w}) {}

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

template <typename T, typename Base> std::shared_ptr<T> AsLiteral(const std::shared_ptr<Base> &value) {
    constexpr auto kind = [] {
        if constexpr (std::is_same_v<T, NilLiteralNode>)
            return LiteralNodeKind::Nil;
        else if constexpr (std::is_same_v<T, BooleanLiteralNode>)
            return LiteralNodeKind::Boolean;
        else if constexpr (std::is_same_v<T, NumberLiteralNode>)
            return LiteralNodeKind::Number;
        else if constexpr (std::is_same_v<T, IntegerLiteralNode>)
            return LiteralNodeKind::Integer;
        else if constexpr (std::is_same_v<T, StringLiteralNode>)
            return LiteralNodeKind::String;
        else if constexpr (std::is_same_v<T, TableLiteralNode>)
            return LiteralNodeKind::Table;
        else if constexpr (std::is_same_v<T, VectorNode>)
            return LiteralNodeKind::Vector;
        else
            return LiteralNodeKind::Unknown;
    }();
    if constexpr (kind == LiteralNodeKind::Unknown) {
        return std::dynamic_pointer_cast<T>(value);
    } else {
        if (!value)
            return {};
        if (value->nodeKind == ASTNodeKind::Unknown)
            return std::dynamic_pointer_cast<T>(value);
        if (value->nodeKind != ASTNodeKind::LiteralValue)
            return {};
        if (value->literalKind == LiteralNodeKind::Unknown)
            return std::dynamic_pointer_cast<T>(value);
        return value->literalKind == kind ? std::static_pointer_cast<T>(value) : nullptr;
    }
}

class FunctionDeclarationNode : public Expression {
  public:
    std::string functionName;
    bool bExported = false;
    int32_t argumentCount = 0;
    std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> argumentsNames{}; // arg1 -> it's name inside syntax
    bool bIsVarArg = false;
    bool bIsLocalDeclaration = false; // to be defined in lifter. If the only usage of this is inside of a function, and such function holds no debug name.
    // Emit a single-use call-argument closure at its expression site.
    bool bAnonymousInline = false;
    // A body hoisted by the closure-lifting pass: it must stay visible for the whole chunk.
    bool bIsHoistedImpl = false;
    bool bNative = false; // `@native`
    // the source closure had no name: a `function name()` declaration would give it a debug name
    bool bAnonymousInSource = false;
    bool bCapturesSelf = false;
    // `local f; f = function() return f end`: as `local function f`, each time it runs could give one shared function
    bool bNewEachTime = false;
    bool bPrivateMember = false;
    // the bytecode function this closure runs, -1 for one written here
    int64_t protoId = -1;
    std::shared_ptr<BlockStatementNode> lpFunctionBody = nullptr;
    std::unordered_set<std::string> capturedNames{};
    // the captured names it took the value of, not the variable
    std::set<std::string> valueCaptures{};

    // Returns false when `to` was captured already.
    bool RenameCapture(const std::string &from, const std::string &to) {
        capturedNames.erase(from);
        if (valueCaptures.erase(from))
            valueCaptures.insert(to);
        return capturedNames.insert(to).second;
    }

    FunctionDeclarationNode(
        std::string functionName, const int32_t argumentCount, std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> names, bool isVarArg,
        std::shared_ptr<BlockStatementNode> funcBody, bool bIsLocalDeclaration
    )
        : functionName(std::move(functionName)), argumentCount(argumentCount), argumentsNames(std::move(names)), bIsVarArg(isVarArg),
          bIsLocalDeclaration(bIsLocalDeclaration), lpFunctionBody(std::move(funcBody)) {
        this->nodeKind = ASTNodeKind::FunctionDeclarationNode;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

// Luau class declaration with named properties and method bodies.
class ClassDeclarationNode : public Statement {
  public:
    std::string className;
    // the name the bytecode records, where the class goes under another
    std::string declaredName;
    std::shared_ptr<Expression> superclass;
    bool bOpen = false;
    bool bExported = false;
    bool bLocal = false;
    std::vector<std::string> propertyNames{};
    std::vector<std::string> privatePropertyNames{};
    std::vector<std::shared_ptr<FunctionDeclarationNode>> methods{};

    ClassDeclarationNode(
        std::string className, std::vector<std::string> propertyNames, std::vector<std::shared_ptr<FunctionDeclarationNode>> methods, bool bExported = false
    )
        : className(std::move(className)), bExported(bExported), propertyNames(std::move(propertyNames)), methods(std::move(methods)) {
        this->nodeKind = ASTNodeKind::ClassDeclaration;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class NoExpressionNode : public Expression {
  public:
    NoExpressionNode() { this->nodeKind = ASTNodeKind::NoExpression; }
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class NameCallExpressionNode : public Expression {
  public:
    std::shared_ptr<Expression> calledOn;
    std::shared_ptr<Expression> callWhat;
    std::vector<std::shared_ptr<Expression>> arguments;
    std::vector<std::shared_ptr<Expression>> rets;
    std::vector<std::shared_ptr<Expression>> retTypes;
    bool bIsVariadicCall;
    bool inlineCall = false;
    bool bIsLocalDeclaration = true;
    bool bConst = false;
    // Parentheses truncate a fixed-result method call in a spread position.
    bool bAdjustToOne = false;
    // the inline source this call was rebuilt from, or -1
    int32_t recoveredFrom = -1;
    // the register its first result lands in
    int16_t retRegister = -1;

    NameCallExpressionNode(
        std::shared_ptr<Expression> calledOn, std::shared_ptr<Expression> calledWhat, std::vector<std::shared_ptr<Expression>> args,
        std::vector<std::shared_ptr<Expression>> rets, bool bIsVariadicCall, bool inlineCall
    )
        : calledOn(std::move(calledOn)), callWhat(std::move(calledWhat)), arguments(std::move(args)), rets(std::move(rets)), bIsVariadicCall(bIsVariadicCall),
          inlineCall(inlineCall) {
        this->nodeKind = ASTNodeKind::MethodCallExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class CallExpressionNode : public Expression {
  public:
    std::shared_ptr<Expression> callee;
    std::vector<std::shared_ptr<Expression>> arguments;
    std::vector<std::shared_ptr<Expression>> rets;
    std::vector<std::shared_ptr<Expression>> retTypes;
    bool bIsVariadicCall;
    bool inlineCall;
    bool bIsLocalDeclaration = true;
    bool bConst = false;
    // Parentheses truncate a fixed-result call in a spread position.
    bool bAdjustToOne = false;
    // the callee yields exactly one value, so a spread position needs no truncating parentheses
    bool bReturnsOne = false;
    // `local a, b = ...`: `rets` bind the varargs; callee and arguments are unused
    bool bSpreadsVarArgs = false;
    // the inline source this call was rebuilt from, or -1
    int32_t recoveredFrom = -1;
    // the register its first result lands in
    int16_t retRegister = -1;

    CallExpressionNode(
        std::shared_ptr<Expression> func, std::vector<std::shared_ptr<Expression>> args, std::vector<std::shared_ptr<Expression>> rets, bool bIsVariadicCall,
        bool inlineCall
    )
        : callee(std::move(func)), arguments(std::move(args)), rets(std::move(rets)), bIsVariadicCall(bIsVariadicCall), inlineCall(inlineCall) {
        this->nodeKind = ASTNodeKind::CallExpression;
    }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class VarArgExpression : public Expression {
  public:
    bool bAdjustToOne = false;
    VarArgExpression() { this->nodeKind = ASTNodeKind::VarArgExpression; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class ExpressionStatementNode : public Statement {
  public:
    std::shared_ptr<Expression> expression;
    ExpressionStatementNode(std::shared_ptr<Expression> expr) : expression(std::move(expr)) { this->nodeKind = ASTNodeKind::ExpressionStatement; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class ReturnStatementNode : public Statement {
  public:
    std::vector<std::shared_ptr<Expression>> returnValues;
    // the register a single fixed return value leaves from; -1 otherwise
    int32_t valueRegister = -1;
    // the instruction that made the first of several values; -1 otherwise
    std::pair<int32_t, int32_t> firstValue{-1, -1};
    // the value is a local copied into a temporary first, as only the arm of a choice is: `return x` leaves from x's own register
    bool copiesLocal = false;
    // the value is an upvalue, which a register of its own is loaded with
    bool loadsUpvalue = false;
    // it stands on a line of its own, where no jump the compiler turned into a return does
    bool ownLine = false;
    // whether the arm it closes ran on to the end of the function, no `return` being written there; none where nothing tells
    std::optional<bool> reachesEnd;
    // the instruction that ends the function, which every path running on shares
    bool isEnd = false;
    ReturnStatementNode(std::vector<std::shared_ptr<Expression>> values) : returnValues(std::move(values)) { this->nodeKind = ASTNodeKind::ReturnExpression; }

    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class BreakStatementNode : public Statement {
  public:
    BreakStatementNode() { this->nodeKind = ASTNodeKind::BreakStatement; }
    ~BreakStatementNode() override = default;
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class ContinueStatementNode : public Statement {
  public:
    ContinueStatementNode() { this->nodeKind = ASTNodeKind::ContinueStatement; }
    ~ContinueStatementNode() override = default;
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class ForNumericNode : public Statement {
  public:
    std::shared_ptr<Expression> loopVariable = nullptr;
    std::shared_ptr<Expression> startVariable = nullptr;
    std::shared_ptr<Expression> increaseBy = nullptr;
    std::shared_ptr<Expression> maxIncreased = nullptr;
    std::shared_ptr<BlockStatementNode> lpLoopBody = nullptr;
    ForNumericNode() { this->nodeKind = ASTNodeKind::ForNumeric; }

    ForNumericNode(
        std::shared_ptr<Expression> loopVariable, std::shared_ptr<Expression> startVariable, std::shared_ptr<Expression> increaseBy,
        std::shared_ptr<Expression> maxIncreased, std::shared_ptr<BlockStatementNode> lpLoopBody
    )
        : loopVariable(loopVariable), startVariable(startVariable), increaseBy(increaseBy), maxIncreased(maxIncreased), lpLoopBody(lpLoopBody) {
        this->nodeKind = ASTNodeKind::ForNumeric;
    }
    ~ForNumericNode() override = default;
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

class ForGeneralNode : public Statement {
  public:
    std::vector<std::shared_ptr<Expression>> loopVariables;
    std::shared_ptr<Expression> generator = nullptr;
    std::shared_ptr<Expression> state = nullptr;
    std::shared_ptr<Expression> index = nullptr;
    std::shared_ptr<BlockStatementNode> body = nullptr;
    ForGeneralNode() { this->nodeKind = ASTNodeKind::ForGeneral; }
    ~ForGeneralNode() override = default;
    void Accept(Visitor *visitor) override { visitor->Visit(this); }
};

// Kind tags answer node-type checks without RTTI; a type with no tag falls back to dynamic_pointer_cast.
template <typename T> struct NodeKindMatch;
#define FISSION_NODE_KIND(Type, Test)                                                                                                                          \
    template <> struct NodeKindMatch<Type> {                                                                                                                   \
        static bool Matches(const ASTNode &node) { return Test; }                                                                                              \
    };
FISSION_NODE_KIND(FunctionArgumentExpression, node.nodeKind == ASTNodeKind::FunctionArgument)
FISSION_NODE_KIND(Identifier, node.nodeKind == ASTNodeKind::Identifier)
FISSION_NODE_KIND(BlockStatementNode, node.nodeKind == ASTNodeKind::BlockStatement)
FISSION_NODE_KIND(AssignmentStatementNode, node.nodeKind == ASTNodeKind::AssignmentStatement)
FISSION_NODE_KIND(IfStatementNode, node.nodeKind == ASTNodeKind::IfStatement)
FISSION_NODE_KIND(WhileStatementNode, node.nodeKind == ASTNodeKind::WhileStatement)
FISSION_NODE_KIND(RepeatStatementNode, node.nodeKind == ASTNodeKind::RepeatStatement)
FISSION_NODE_KIND(CompoundBinaryExpressionNode, node.nodeKind == ASTNodeKind::CompoundAssignment)
FISSION_NODE_KIND(BinaryExpressionNode, node.nodeKind == ASTNodeKind::BinaryExpression || node.nodeKind == ASTNodeKind::TableBinaryExpression)
FISSION_NODE_KIND(TableBinaryExpressionNode, node.nodeKind == ASTNodeKind::TableBinaryExpression)
FISSION_NODE_KIND(IfExpressionNode, node.nodeKind == ASTNodeKind::IfExpression)
FISSION_NODE_KIND(UnaryExpressionNode, node.nodeKind == ASTNodeKind::UnaryExpression)
FISSION_NODE_KIND(IndexExpressionNode, node.nodeKind == ASTNodeKind::IndexExpression)
FISSION_NODE_KIND(MemberExpressionNode, node.nodeKind == ASTNodeKind::MemberExpression)
FISSION_NODE_KIND(IdentifierExpressionNode, node.nodeKind == ASTNodeKind::IdentifierExpression)
FISSION_NODE_KIND(VariableDeclarationNode, node.nodeKind == ASTNodeKind::VariableDeclaration)
FISSION_NODE_KIND(LiteralNode, node.nodeKind == ASTNodeKind::LiteralValue)
FISSION_NODE_KIND(NilLiteralNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::Nil)
FISSION_NODE_KIND(BooleanLiteralNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::Boolean)
FISSION_NODE_KIND(NumberLiteralNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::Number)
FISSION_NODE_KIND(IntegerLiteralNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::Integer)
FISSION_NODE_KIND(StringLiteralNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::String)
FISSION_NODE_KIND(TableLiteralNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::Table)
FISSION_NODE_KIND(VectorNode, node.nodeKind == ASTNodeKind::LiteralValue && node.literalKind == LiteralNodeKind::Vector)
FISSION_NODE_KIND(FunctionDeclarationNode, node.nodeKind == ASTNodeKind::FunctionDeclarationNode)
FISSION_NODE_KIND(ClassDeclarationNode, node.nodeKind == ASTNodeKind::ClassDeclaration)
FISSION_NODE_KIND(NoExpressionNode, node.nodeKind == ASTNodeKind::NoExpression)
FISSION_NODE_KIND(NameCallExpressionNode, node.nodeKind == ASTNodeKind::MethodCallExpression)
FISSION_NODE_KIND(CallExpressionNode, node.nodeKind == ASTNodeKind::CallExpression)
FISSION_NODE_KIND(VarArgExpression, node.nodeKind == ASTNodeKind::VarArgExpression)
FISSION_NODE_KIND(ExpressionStatementNode, node.nodeKind == ASTNodeKind::ExpressionStatement)
FISSION_NODE_KIND(ReturnStatementNode, node.nodeKind == ASTNodeKind::ReturnExpression)
FISSION_NODE_KIND(BreakStatementNode, node.nodeKind == ASTNodeKind::BreakStatement)
FISSION_NODE_KIND(ContinueStatementNode, node.nodeKind == ASTNodeKind::ContinueStatement)
FISSION_NODE_KIND(ForNumericNode, node.nodeKind == ASTNodeKind::ForNumeric)
FISSION_NODE_KIND(ForGeneralNode, node.nodeKind == ASTNodeKind::ForGeneral)
#undef FISSION_NODE_KIND

template <typename T, typename U> std::shared_ptr<T> NodeCast(const std::shared_ptr<U> &node) {
    if constexpr (requires(const ASTNode &n) { NodeKindMatch<T>::Matches(n); })
        return node && NodeKindMatch<T>::Matches(*node) ? std::shared_ptr<T>(node, static_cast<T *>(static_cast<ASTNode *>(node.get()))) : nullptr;
    else
        return std::dynamic_pointer_cast<T>(node);
}

// NodeCast without the reference count; valid while `node` keeps the node alive
template <typename T, typename U> T *NodeAs(const std::shared_ptr<U> &node) {
    if constexpr (requires(const ASTNode &n) { NodeKindMatch<T>::Matches(n); })
        return node && NodeKindMatch<T>::Matches(*node) ? static_cast<T *>(static_cast<ASTNode *>(node.get())) : nullptr;
    else
        return dynamic_cast<T *>(node.get());
}