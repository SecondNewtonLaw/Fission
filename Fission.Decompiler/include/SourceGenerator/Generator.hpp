//
// Created by Dottik on 1/12/2025.
//

#pragma once
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Nodes/RootNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "AbstractSyntaxTree/Visitor.hpp"
#include "SafetyGuard.hpp"
#include "Utf8Text.hpp"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <format>
#include <memory>
#include <numbers>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

class SourceGenerator : public Visitor {
  public:
    std::stringstream buffer;
    size_t dwIndentationLevel = 0;
    static constexpr size_t kIndentationSpaceCount = 4;
    // Past this depth the leading whitespace dominates the output (a nested-table bomb costs O(depth) bytes per
    // line), so deeper levels share the cap. Structure is still visible through the braces themselves.
    static constexpr size_t kMaxIndentationLevel = 16;
    // Split table literals that exceed this column.
    static constexpr size_t kTableInlineColumnLimit = 80;

    // Wrap children below this precedence; zero denotes statement context.
    int m_minPrecedence = 0;
    int m_optionalParens = 0;

    // The scope being printed; a block without `do` prints into the one around it.
    struct LexicalBlock {
        bool printed = false;
        // its last statement leaves it, and Luau takes nothing after
        bool closed = false;
    };
    LexicalBlock m_block;
    // the call that stands as a statement of its own
    const ASTNode *m_statementCall = nullptr;

    // Cached one-line table renderings; `multiline` once a newline or the column limit is certain, after which `text` is partial.
    struct TableInlineForm {
        std::string text;
        bool multiline = false;
    };
    std::unordered_map<const TableLiteralNode *, TableInlineForm> m_tableInlineCache;
    int m_measuring = 0;
    bool m_measureMultiline = false;
    std::string m_vectorConstructorAlias;
    bool m_sawVectorConstant = false;
    bool m_packHoistedImpls = false;
    bool m_hoistedImplTableEmitted = false;
    std::string m_hoistedImplTable;
    std::unordered_set<const ASTNode *> m_hoistedImplReads;
    bool m_sawClassSyntax = false;
    bool m_sawExportSyntax = false;

    bool SawVectorConstant() const { return m_sawVectorConstant; }
    // syntax the Luau parser takes only behind a flag
    bool SawClassSyntax() const { return m_sawClassSyntax; }
    bool SawExportSyntax() const { return m_sawExportSyntax; }

    void ReleaseRetainedState() {
        buffer = std::stringstream{};
        // clear() keeps the bucket array on libstdc++; swap it out so the allocation is released.
        decltype(m_tableInlineCache){}.swap(m_tableInlineCache);
        m_vectorConstructorAlias.clear();
        m_vectorConstructorAlias.shrink_to_fit();
        decltype(m_hoistedImplReads){}.swap(m_hoistedImplReads);
        dwIndentationLevel = 0;
        m_minPrecedence = 0;
        m_optionalParens = 0;
        m_block = {};
        m_statementCall = nullptr;
        m_measuring = 0;
        m_measureMultiline = false;
        m_classMethod = false;
        m_superTempCounter = 0;
    }

    // Luau precedence from lparser.cpp; lower numbers bind less tightly.
    static int OperatorPrecedence(const std::string &op) {
        if (op == "or")
            return 1;
        if (op == "and")
            return 2;
        if (op == "<" || op == ">" || op == "<=" || op == ">=" || op == "==" || op == "~=")
            return 3;
        if (op == "..")
            return 4;
        if (op == "+" || op == "-")
            return 5;
        if (op == "*" || op == "/" || op == "//" || op == "%")
            return 6;
        if (op == "^")
            return 8;
        return 0;
    }

    static bool IsRightAssociative(const std::string &op) { return op == ".." || op == "^"; }

    static constexpr int kUnaryPrec = 7;
    static constexpr int kOptionalParenDepth = 32;

    // Treat concatenation chains as associative for rendering.
    static bool IsAssociative(const std::string &op) { return op == "or" || op == "and" || op == ".."; }

    // `a and (b and false)` still tests b; `a and b and false` is a constant the compiler evaluates `a and b` for
    static bool EndsInConstant(const std::shared_ptr<Expression> &expr, const std::string &op) {
        auto at = expr;
        for (auto binary = NodeCast<BinaryExpressionNode>(at); binary && binary->op == op; binary = NodeCast<BinaryExpressionNode>(at))
            at = binary->right;
        if (const auto unary = NodeCast<UnaryExpressionNode>(at))
            at = unary->operand;
        return at && at->nodeKind == ASTNodeKind::LiteralValue;
    }

    // Emit a child under a temporary minimum precedence.
    template <typename Node> void EmitWithPrecedence(int minPrec, Node *child) {
        const int saved = m_minPrecedence;
        m_minPrecedence = minPrec;
        child->Accept(this);
        m_minPrecedence = saved;
    }

    // Parenthesize non-prefix expressions before index, member, call, or method suffixes.
    static bool IsPrefixSafe(const std::shared_ptr<Expression> &e) {
        return NodeCast<IdentifierExpressionNode>(e) != nullptr || NodeCast<IndexExpressionNode>(e) != nullptr ||
               NodeCast<MemberExpressionNode>(e) != nullptr || NodeCast<CallExpressionNode>(e) != nullptr ||
               NodeCast<NameCallExpressionNode>(e) != nullptr;
    }

    static bool ShouldEmitTypeAnnotation(const std::shared_ptr<Expression> &type) {
        auto id = NodeCast<IdentifierExpressionNode>(type);
        return !id || !id->identifier || id->identifier->name != "nil";
    }
    // `("a%*b"):format(x)` renders as an interpolated string literal, which is not a prefix
    // expression: as a method/call receiver it must be parenthesized (`` `a{x}b`:m() `` is invalid).
    static bool RendersAsInterpolation(const std::shared_ptr<Expression> &e) {
        auto nameCall = NodeCast<NameCallExpressionNode>(e);
        if (!nameCall || nameCall->bIsVariadicCall || nameCall->arguments.empty())
            return false;
        if (!AsLiteral<StringLiteralNode>(nameCall->calledOn))
            return false;
        auto method = NodeCast<IdentifierExpressionNode>(nameCall->callWhat);
        return method && method->identifier && method->identifier->name == "format";
    }

    void EmitPrefix(const std::shared_ptr<Expression> &e) {
        // A truncated vararg already renders as `(...)`; wrapping it again gives `((...))`.
        if (const auto vararg = NodeCast<VarArgExpression>(e); vararg && vararg->bAdjustToOne) {
            vararg->Accept(this);
            return;
        }
        if (e == nullptr || (IsPrefixSafe(e) && !RendersAsInterpolation(e))) {
            if (e != nullptr)
                e->Accept(this);
            return;
        }
        buffer << "(";
        EmitWithPrecedence(0, e.get());
        buffer << ")";
    }

    std::string GetIndentation() {
        return std::string(std::min(this->dwIndentationLevel, kMaxIndentationLevel) * kIndentationSpaceCount, ' ');
    } // NOLINT(*-return-braced-init-list)

    void NextLine() { buffer << "\n"; }
    void IncreaseIndentation() { ++this->dwIndentationLevel; }
    void DecreaseIndentation() {
        ASSERT(this->dwIndentationLevel > 0, "indentation out of range. Overpopped");
        this->dwIndentationLevel--;
    }

    static bool IsReservedLuauWord(const std::string &s) {
        static const std::unordered_set<std::string> kKeywords = {"and", "break",    "do",     "else", "elseif", "end",   "false",
                                                                  "for", "function", "if",     "in",   "local",  "nil",   "not",
                                                                  "or",  "repeat",   "return", "then", "true",   "until", "while"};
        return kKeywords.contains(s);
    }

    bool IsLegalLuauIndex(const std::string &str) {
        if (str.empty() || isdigit(static_cast<unsigned char>(str[0])))
            return false;
        if (IsReservedLuauWord(str)) // `t.function` is illegal; caller falls back to `t["function"]`
            return false;
        return std::ranges::all_of(str, [](const char c) { return isalnum(static_cast<unsigned char>(c)) || c == '_'; });
    }

    void EmitQuotedString(const std::string &value) {
        buffer << "\"";
        EmitStringBody(value, '"');
        buffer << "\"";
    }

    // `quote` is escaped; an interpolated (backtick) body also escapes `{`.
    void EmitStringBody(const std::string &value, char quote) {
        const size_t n = value.size();
        // valid UTF-8 keeps its visible characters raw; only its controls are escaped, as code points
        const bool text = Fission::IsValidUtf8(value);
        for (size_t i = 0; i < n;) {
            const unsigned char c = static_cast<unsigned char>(value[i]);
            if (c == static_cast<unsigned char>(quote) || (quote == '`' && c == '{')) {
                buffer << '\\' << static_cast<char>(c);
                ++i;
                continue;
            }
            switch (c) {
            case '\\':
                buffer << "\\\\";
                ++i;
                continue;
            case '\n':
                buffer << "\\n";
                ++i;
                continue;
            case '\r':
                buffer << "\\r";
                ++i;
                continue;
            case '\t':
                buffer << "\\t";
                ++i;
                continue;
            default:
                break;
            }
            // Escape control bytes and DEL as fixed-width decimals.
            if (c < 0x20 || c == 0x7f) {
                buffer << std::format("\\{:03}", static_cast<int>(c));
                ++i;
                continue;
            }
            if (c < 0x80) { // printable ASCII
                buffer << static_cast<char>(c);
                ++i;
                continue;
            }
            if (const int len = text ? Fission::ValidUtf8Length(value, i) : 0; len > 0) {
                if (const char32_t point = Fission::Utf8CodePoint(value, i, len); Fission::IsUtf8Control(point))
                    buffer << std::format("\\u{{{:x}}}", static_cast<uint32_t>(point));
                else
                    buffer.write(value.data() + i, len);
                i += static_cast<size_t>(len);
            } else {
                buffer << std::format("\\{:03}", static_cast<int>(c));
                ++i;
            }
        }
    }

    // Luau lowers `` `a{x}b` `` to `("a%*b"):format(x)` with literal `%` doubled; read that call back as the interpolation.
    bool TryEmitInterpolation(NameCallExpressionNode *lpNode) {
        const auto format = AsLiteral<StringLiteralNode>(lpNode->calledOn);
        const auto method = NodeCast<IdentifierExpressionNode>(lpNode->callWhat);
        if (!format || !method || !method->identifier || method->identifier->name != "format" || lpNode->bIsVariadicCall || lpNode->arguments.empty())
            return false;
        std::vector<std::string> texts(1);
        for (size_t i = 0; i < format->value.size(); ++i) {
            if (format->value[i] != '%') {
                texts.back() += format->value[i];
                continue;
            }
            if (i + 1 >= format->value.size())
                return false;
            if (format->value[++i] == '%')
                texts.back() += '%';
            else if (format->value[i] == '*')
                texts.emplace_back();
            else
                return false;
        }
        if (texts.size() != lpNode->arguments.size() + 1)
            return false;
        buffer << '`';
        for (size_t i = 0; i < lpNode->arguments.size(); ++i) {
            EmitStringBody(texts[i], '`');
            std::stringstream valueBuf;
            valueBuf.swap(buffer);
            // each `{}` takes one value
            bool ignored = false;
            auto *const call = NodeAs<CallExpressionNode>(lpNode->arguments[i]);
            auto *const method = NodeAs<NameCallExpressionNode>(lpNode->arguments[i]);
            bool &adjusted = call ? call->bAdjustToOne : method ? method->bAdjustToOne : ignored;
            const bool kept = std::exchange(adjusted, false);
            EmitWithPrecedence(0, lpNode->arguments[i].get());
            adjusted = kept;
            valueBuf.swap(buffer);
            const std::string value = valueBuf.str();
            // Luau rejects `{{` inside an interpolated string
            buffer << (value.starts_with('{') ? "{ " : "{") << value << '}';
        }
        EmitStringBody(texts.back(), '`');
        buffer << '`';
        return true;
    }

    void Visit(NoExpressionNode *lpNode) override { (void)lpNode; }

    enum class StatementGroup { Compound, Call, Plain, Exit };

    static bool IsInlineFunction(const std::shared_ptr<Expression> &expression) {
        const auto function = NodeCast<FunctionDeclarationNode>(expression);
        return function && function->bAnonymousInline;
    }

    static StatementGroup GroupOf(const std::shared_ptr<ASTNode> &statement) {
        if (NodeCast<ReturnStatementNode>(statement) || statement->nodeKind == ASTNodeKind::BreakStatement ||
            statement->nodeKind == ASTNodeKind::ContinueStatement)
            return StatementGroup::Exit;
        if (const auto block = NodeCast<BlockStatementNode>(statement))
            return block->bEmitAsDoBlock ? StatementGroup::Compound : StatementGroup::Plain;
        if (NodeCast<IfStatementNode>(statement) || NodeCast<WhileStatementNode>(statement) || NodeCast<RepeatStatementNode>(statement) ||
            NodeCast<ForNumericNode>(statement) || NodeCast<ForGeneralNode>(statement) || NodeCast<FunctionDeclarationNode>(statement) ||
            NodeCast<ClassDeclarationNode>(statement))
            return StatementGroup::Compound;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return IsInlineFunction(declaration->value) ? StatementGroup::Compound : StatementGroup::Plain;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement))
            return IsInlineFunction(assignment->right) ? StatementGroup::Compound : StatementGroup::Plain;
        const auto expression = NodeCast<ExpressionStatementNode>(statement);
        const auto call = expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr;
        const auto nameCall = expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr;
        if (!call && !nameCall)
            return StatementGroup::Plain;
        const auto &arguments = call ? call->arguments : nameCall->arguments;
        if (std::ranges::any_of(arguments, IsInlineFunction))
            return StatementGroup::Compound;
        return (call ? call->rets : nameCall->rets).empty() ? StatementGroup::Call : StatementGroup::Plain;
    }

    // Blank lines set off compound and multi-line statements, and a run of calls from the statements around it.
    struct StatementSpacing {
        bool seen = false;
        bool decided = false;
        bool multiline = false;
        StatementGroup group = StatementGroup::Plain;
        std::streampos start{};

        bool NeedsBlankBefore(StatementGroup next) const {
            if (!seen)
                return false;
            if (multiline || next == StatementGroup::Compound)
                return true;
            return group != next && group != StatementGroup::Exit && next != StatementGroup::Exit;
        }
    };

    template <typename Body> void BeginStatement(StatementSpacing &spacing, const Body &body, size_t index) {
        if (!spacing.decided) {
            size_t next = index;
            while (next < body.size() && (!body[next] || NodeCast<CommentNode>(body[next])))
                ++next;
            // a comment leads the statement it annotates
            if (next < body.size() && spacing.NeedsBlankBefore(GroupOf(body[next])))
                this->NextLine();
            spacing.decided = true;
        }
        spacing.start = buffer.tellp();
    }

    void EndStatement(StatementSpacing &spacing, const std::shared_ptr<ASTNode> &statement) {
        if (NodeCast<CommentNode>(statement))
            return;
        const auto emitted = buffer.view().substr(static_cast<size_t>(spacing.start));
        spacing.seen = true;
        spacing.decided = false;
        spacing.group = GroupOf(statement);
        spacing.multiline = std::ranges::count(emitted, '\n') > 1;
    }

    // A line opening with `(` would read as arguments for what ends the line above it; a block may not open with `;`.
    void SeparateFromPrevious(std::streampos start) {
        const auto emitted = buffer.view().substr(static_cast<size_t>(start));
        const size_t first = emitted.find_first_not_of(" \n");
        if (first == std::string_view::npos || emitted.substr(first).starts_with("--"))
            return;
        if (m_block.printed && emitted[first] == '(') {
            const std::string text(emitted.substr(first));
            buffer.seekp(start + static_cast<std::streamoff>(first));
            buffer << ';' << text;
        }
        m_block.printed = true;
    }

    // Luau has no bare expression statements: anything but a call is stored where no one sees it.
    void EmitExpressionStatement(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        switch (expression->nodeKind) {
        case ASTNodeKind::CallExpression:
        case ASTNodeKind::MethodCallExpression:
            m_statementCall = expression.get();
            expression->Accept(this);
            return;
        case ASTNodeKind::CompoundAssignment:
        case ASTNodeKind::Comment:
        case ASTNodeKind::NoExpression:
            expression->Accept(this);
            return;
        case ASTNodeKind::FunctionDeclarationNode:
            if (!static_cast<const FunctionDeclarationNode *>(expression.get())->bAnonymousInline) {
                expression->Accept(this);
                return;
            }
            break;
        default:
            break;
        }
        buffer << this->GetIndentation() << "do local _ = ";
        EmitWithPrecedence(0, expression.get());
        buffer << " end";
        this->NextLine();
    }

    void EmitStatement(StatementSpacing &spacing, const std::vector<std::shared_ptr<Statement>> &body, size_t index) {
        const auto &statement = body[index];
        BeginStatement(spacing, body, index);
        if (const auto *block = NodeAs<BlockStatementNode>(statement); block && !block->bEmitAsDoBlock) {
            EmitStatements(block->body);
        } else {
            if (const auto expression = AsExpression(statement))
                EmitExpressionStatement(expression);
            else
                statement->Accept(this);
            SeparateFromPrevious(spacing.start);
            m_block.closed = m_block.closed || statement->nodeKind == ASTNodeKind::BreakStatement || statement->nodeKind == ASTNodeKind::ContinueStatement ||
                             statement->nodeKind == ASTNodeKind::ReturnExpression;
        }
        EndStatement(spacing, statement);
    }

    // Prints into the block at hand, up to the statement that leaves it.
    void EmitStatements(const std::vector<std::shared_ptr<Statement>> &body) {
        StatementSpacing spacing;
        for (size_t i = 0; i < body.size() && !m_block.closed; ++i)
            if (body[i])
                EmitStatement(spacing, body, i);
    }

    // The block a statement or a function encloses, one level in.
    void EmitBody(const std::shared_ptr<BlockStatementNode> &body) {
        this->IncreaseIndentation();
        if (body)
            EmitWithPrecedence(0, body.get());
        this->DecreaseIndentation();
    }

    void EmitList(const std::vector<std::shared_ptr<Expression>> &values) {
        for (size_t i = 0; i < values.size(); ++i) {
            if (i > 0)
                buffer << ", ";
            EmitWithPrecedence(0, values[i].get());
        }
    }

    void Visit(RootNode *lpNode) override {
        const auto &body = lpNode->programBody;
        bool aliased = m_vectorConstructorAlias.empty();
        StatementSpacing spacing;
        for (size_t i = 0; i < body.size(); ++i) {
            const bool comment = NodeCast<CommentNode>(body[i]) != nullptr;
            if (!body[i] || (m_block.closed && !comment))
                continue;
            if (m_packHoistedImpls && !m_hoistedImplTableEmitted && IsHoistedImpl(body[i].get())) {
                m_hoistedImplTableEmitted = m_block.printed = true;
                buffer << "local " << m_hoistedImplTable << " = {}\n\n";
            }
            if (!aliased && !comment) {
                aliased = m_block.printed = true;
                buffer << "local " << m_vectorConstructorAlias << " = " << vectorConstructor << "\n";
            }
            EmitStatement(spacing, body, i);
        }
    }

    void Visit(Identifier *lpNode) override { buffer << RestoreReservedNames(lpNode->name); }

    static bool IsSelfIdentifier(const std::shared_ptr<Expression> &expression) {
        const auto id = NodeCast<IdentifierExpressionNode>(expression);
        return id && id->identifier && id->identifier->name == "self";
    }

    void EmitFunctionArguments(FunctionDeclarationNode *lpNode) {
        const bool classMethod = std::exchange(m_classMethod, false);
        for (int32_t i = 0; i < lpNode->argumentCount; i++) {
            const auto &argument = lpNode->argumentsNames.at(i);
            // Luau rejects a type annotation on a method's `self`
            if (classMethod && i == 0 && argument->type && IsSelfIdentifier(argument->argumentName))
                argument->argumentName->Accept(this);
            else
                argument->Accept(this);
            if (i < (lpNode->argumentCount - 1))
                buffer << ", ";
        }
        if (lpNode->bIsVarArg) {
            if (lpNode->argumentCount > 0)
                buffer << ", ";
            buffer << "...";
        }
    }

    // From the parameters to `end`; the text up to the opening parenthesis is out.
    void EmitFunctionRest(FunctionDeclarationNode *lpNode) {
        EmitFunctionArguments(lpNode);
        buffer << ")";
        this->NextLine();
        EmitBody(lpNode->lpFunctionBody);
        buffer << this->GetIndentation() << "end";
    }

    // An attribute belongs right before `function`.
    void EmitFunctionValue(FunctionDeclarationNode *lpNode) {
        buffer << (lpNode->bNative ? "@native function(" : "function(");
        EmitFunctionRest(lpNode);
    }

    void Visit(FunctionDeclarationNode *lpNode) override {
        const auto name = RestoreReservedNames(lpNode->functionName);
        if (m_classMethod) {
            // class members take neither attributes nor `local`
            buffer << this->GetIndentation() << (lpNode->bPrivateMember ? "private function " : "function ") << name << "(";
            EmitFunctionRest(lpNode);
            this->NextLine();
            return;
        }

        // Caller owns punctuation around an inline anonymous function.
        if (lpNode->bAnonymousInline) {
            if (m_measuring > 0) {
                m_measureMultiline = true; // a body always spans lines
                return;
            }
            EmitFunctionValue(lpNode);
            return;
        }

        buffer << this->GetIndentation();
        if (m_packHoistedImpls && lpNode->bIsHoistedImpl) {
            buffer << m_hoistedImplTable << "[\"" << name << "\"] = ";
            EmitFunctionValue(lpNode);
        } else if (lpNode->bAnonymousInSource && !lpNode->bExported && name.find(':') == std::string::npos) {
            // the body reads the local it is stored into, so the name must be in scope before it
            if (lpNode->bIsLocalDeclaration && lpNode->bCapturesSelf)
                buffer << "local " << name << "\n" << this->GetIndentation() << name << " = ";
            else
                buffer << (lpNode->bIsLocalDeclaration ? "local " : "") << name << " = ";
            EmitFunctionValue(lpNode);
        } else {
            if (lpNode->bNative)
                buffer << "@native ";
            if (lpNode->bExported) {
                m_sawExportSyntax = true;
                buffer << "export ";
            } else if (lpNode->bIsLocalDeclaration)
                buffer << "local ";
            else if (lpNode->bPrivateMember)
                buffer << "private ";
            buffer << "function " << name << "(";
            EmitFunctionRest(lpNode);
        }
        this->NextLine();
    }

    // Emit Luau class syntax.
    // `extends` accepts a class-reference expression (a name, with member/index suffixes), not an
    // arbitrary expression. Anything else is bound to a local first.
    static bool IsClassReference(const std::shared_ptr<Expression> &expression) {
        if (const auto id = NodeCast<IdentifierExpressionNode>(expression); id && id->identifier)
            return true;
        if (const auto member = NodeCast<MemberExpressionNode>(expression))
            return IsClassReference(member->table);
        if (const auto index = NodeCast<IndexExpressionNode>(expression))
            return IsClassReference(index->left);
        return false;
    }

    void Visit(ClassDeclarationNode *lpNode) override {
        m_sawClassSyntax = true;
        std::string superName;
        if (lpNode->superclass && !IsClassReference(lpNode->superclass)) {
            superName = std::format("__fission_super_{}", m_superTempCounter++);
            buffer << this->GetIndentation() << "local " << superName << " = ";
            EmitPrefix(lpNode->superclass);
            this->NextLine();
        }
        buffer << this->GetIndentation();
        if (lpNode->bExported)
            buffer << "export ";
        else if (lpNode->bLocal)
            buffer << "local ";
        if (lpNode->bOpen)
            buffer << "open ";
        buffer << "class " << lpNode->className;
        if (lpNode->superclass) {
            buffer << " extends ";
            if (!superName.empty()) {
                buffer << superName;
            } else {
                EmitPrefix(lpNode->superclass);
            }
        }
        this->NextLine();

        this->IncreaseIndentation();
        for (const auto &prop : lpNode->propertyNames) {
            buffer << this->GetIndentation() << "public " << prop;
            this->NextLine();
        }
        for (const auto &prop : lpNode->privatePropertyNames) {
            buffer << this->GetIndentation() << "private " << prop;
            this->NextLine();
        }
        for (const auto &method : lpNode->methods)
            if (method) {
                m_classMethod = true;
                method->Accept(this); // renders `function name(self, ...) ... end` at the class-body indent.
            }
        this->DecreaseIndentation();

        buffer << this->GetIndentation() << "end";
        this->NextLine();
    }

    bool m_classMethod = false;
    // Drop informational comments but retain warnings.
    bool bOmitInformationalComments = false;
    // Roblox compiles `Vector3.new` to vector constants; stock Luau only has `vector.create`.
    std::string vectorConstructor = "Vector3.new";
    // `math.huge` and `math.pi` read the library table, so they are only emitted when nothing in the chunk can change what that holds.
    bool m_bNamesMathConstants = false;
    int m_superTempCounter = 0;

    void Visit(CommentNode *lpNode) override {

        if (bOmitInformationalComments && lpNode->bIsInformational)
            return;

        // Comments quote debug names and other bytecode-controlled text: escape what could end the comment or break the encoding.
        const bool utf8 = Fission::IsUtf8Text(lpNode->comment);
        std::string text;
        for (const char ch : lpNode->comment) {
            const auto c = static_cast<unsigned char>(ch);
            if ((c < 0x20 && c != '\n' && c != '\t') || c == 0x7f || (c >= 0x80 && !utf8))
                text += std::format("\\{:03}", static_cast<int>(c));
            else
                text.push_back(ch);
        }

        if (text.find('\n') == std::string::npos) {
            buffer << this->GetIndentation() << "-- " << RestoreReservedNames(text);
            if (lpNode->bNewLine)
                this->NextLine();
            return;
        }

        std::string indent = this->GetIndentation();
        std::string level;
        while (text.find("]" + level + "]") != std::string::npos)
            level += '=';
        buffer << indent << "--[" << level << "[ ";

        for (size_t i = 0; i < text.length(); ++i) {
            buffer << text[i];

            if (text[i] == '\n' && i != text.length() - 1) {
                buffer << indent;
            }
        }

        if (*text.rbegin() != '\n')
            this->NextLine();

        buffer << indent << "]" << level << "]";

        if (lpNode->bNewLine)
            this->NextLine();
    }

    void Visit(FunctionArgumentExpression *lpNode) override {
        lpNode->argumentName->Accept(this);
        if (lpNode->type) {
            buffer << ": ";
            lpNode->type.value()->Accept(this);
        }
    }

    // Where a call sits decides its form; its own flag speaks only for one printed by itself.
    template <typename Call> bool StandsAlone(const Call *call) {
        const bool placed = std::exchange(m_statementCall, nullptr) == call;
        return placed || !call->inlineCall;
    }

    template <typename Call> void EmitResults(const Call &call) {
        if (call.rets.empty())
            return;
        if (call.bIsLocalDeclaration)
            buffer << (call.bConst ? "const " : "local ");
        for (size_t i = 0; i < call.rets.size(); ++i) {
            if (i > 0)
                buffer << ", ";
            call.rets[i]->Accept(this);
            const auto *name = NodeAs<IdentifierExpressionNode>(call.rets[i]);
            if (call.bIsLocalDeclaration && i < call.retTypes.size() && call.retTypes[i] != nullptr && ShouldEmitTypeAnnotation(call.retTypes[i]) &&
                !(name && name->identifier->name == "_")) {
                buffer << ": ";
                call.retTypes[i]->Accept(this);
            }
        }
        buffer << " = ";
    }

    void Visit(CallExpressionNode *lpNode) override {
        const bool statement = StandsAlone(lpNode);
        if (statement && lpNode->bSpreadsVarArgs && lpNode->rets.empty())
            return;
        if (statement) {
            buffer << this->GetIndentation();
            EmitResults(*lpNode);
        }
        if (lpNode->bSpreadsVarArgs) {
            buffer << "...";
        } else {
            const bool wrapOne = !statement && lpNode->bAdjustToOne;
            if (wrapOne)
                buffer << "("; // truncate a multiret call to one value in a spread position
            EmitPrefix(lpNode->callee);
            buffer << "(";
            EmitList(lpNode->arguments);
            buffer << (wrapOne ? "))" : ")");
        }
        if (statement)
            this->NextLine();
    }

    void Visit(UnaryExpressionNode *lpNode) override {
        (void)lpNode;
        const bool wrap = kUnaryPrec < m_minPrecedence;
        if (wrap)
            buffer << "(";
        // Separate adjacent minus tokens; Luau lexes `--` as a comment.
        std::stringstream operandBuf;
        operandBuf.swap(buffer);
        // Unary operators bind tighter than every operator except exponentiation.
        EmitWithPrecedence(kUnaryPrec, lpNode->operand.get());
        operandBuf.swap(buffer);
        const std::string operand = operandBuf.str();
        buffer << lpNode->op;
        if (!lpNode->op.empty() && lpNode->op.back() == '-' && !operand.empty() && operand.front() == '-')
            buffer << ' ';
        const bool integerNegation = lpNode->op == "-" && dynamic_cast<IntegerLiteralNode *>(lpNode->operand.get());
        if (integerNegation)
            buffer << '(';
        buffer << operand;
        if (integerNegation)
            buffer << ')';
        if (wrap)
            buffer << ")";
    }

    void Visit(IndexExpressionNode *lpNode) override {
        (void)lpNode;
        EmitPrefix(lpNode->left);
        buffer << "[";
        if (auto str = AsLiteral<StringLiteralNode>(lpNode->right)) {
            EmitQuotedString(str->value);
        } else {
            std::stringstream keyBuf;
            keyBuf.swap(buffer);
            EmitWithPrecedence(0, lpNode->right.get());
            keyBuf.swap(buffer);
            const std::string key = keyBuf.str();
            // `t[[[a` would lex as a long string opener
            if (!key.empty() && key.front() == '[')
                buffer << ' ';
            buffer << key;
        }
        buffer << "]";
    }

    void Visit(MemberExpressionNode *lpNode) override {
        (void)lpNode;
        // Walk long member chains iteratively to bound stack use.
        std::vector<MemberExpressionNode *> chain;
        MemberExpressionNode *cur = lpNode;
        while (cur != nullptr) {
            chain.push_back(cur);
            auto inner = NodeCast<MemberExpressionNode>(cur->table);
            if (!inner)
                break;
            cur = inner.get();
        }

        // Emit the base once, then unwind suffixes.
        MemberExpressionNode *innermost = chain.back();
        if (innermost->table != nullptr)
            EmitPrefix(innermost->table);

        // Use bracket syntax for keys that are not legal identifiers.
        for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
            MemberExpressionNode *node = *it;
            if (node->table != nullptr) {
                if (auto lpStringLiteral = AsLiteral<StringLiteralNode>(node->key); lpStringLiteral && IsLegalLuauIndex(lpStringLiteral->value)) {
                    buffer << "." << lpStringLiteral->value;
                    continue;
                }
            }
            buffer << "[";
            if (auto str = AsLiteral<StringLiteralNode>(node->key))
                EmitQuotedString(str->value);
            else
                EmitWithPrecedence(11, node->key.get());
            buffer << "]";
        }
    }

    void Visit(ReturnStatementNode *lpNode) override {
        buffer << this->GetIndentation() << "return";
        if (!lpNode->returnValues.empty())
            buffer << " ";
        EmitList(lpNode->returnValues);
        this->NextLine();
    }

    void Visit(ExpressionStatementNode *lpNode) override { EmitExpressionStatement(lpNode->expression); }

    void Visit(BreakStatementNode *lpNode) override {
        (void)lpNode;
        buffer << this->GetIndentation() << "break";
        this->NextLine();
    }

    void Visit(ContinueStatementNode *lpNode) override {
        (void)lpNode;
        buffer << this->GetIndentation() << "continue";
        this->NextLine();
    }

    void Visit(BlockStatementNode *lpNode) override {
        // Preserve explicit register-reuse scopes.
        const bool asDo = lpNode->bEmitAsDoBlock;
        if (asDo) {
            buffer << this->GetIndentation() << "do";
            this->NextLine();
            this->IncreaseIndentation();
        }
        const auto enclosing = std::exchange(m_block, LexicalBlock{});
        EmitStatements(lpNode->body);
        m_block = enclosing;
        if (asDo) {
            this->DecreaseIndentation();
            buffer << this->GetIndentation() << "end";
            this->NextLine();
        }
    }

    void Visit(WhileStatementNode *lpNode) override {
        buffer << this->GetIndentation() << "while ";
        lpNode->condition->Accept(this);
        buffer << " do";
        this->NextLine();
        EmitBody(lpNode->body);
        buffer << this->GetIndentation() << "end";
        this->NextLine();
    }

    void Visit(IfStatementNode *lpNode) override {
        // Flatten single-if else branches into elseif chains.
        const IfStatementNode *cur = lpNode;
        for (const char *keyword = "if ";; keyword = "elseif ") {
            buffer << this->GetIndentation() << keyword;
            cur->condition->Accept(this);
            buffer << " then";
            this->NextLine();
            EmitBody(cur->thenBranch);

            const auto &rest = cur->elseBranch;
            if (rest && rest->body.size() == 1)
                if (const auto *next = NodeAs<IfStatementNode>(rest->body.front())) {
                    cur = next;
                    continue;
                }
            if ((rest && !rest->body.empty()) || cur->bEmptyElse) {
                buffer << this->GetIndentation() << "else";
                this->NextLine();
                EmitBody(rest);
            }
            break;
        }
        buffer << this->GetIndentation() << "end";
        this->NextLine();
    }

    void Visit(AssignmentStatementNode *lpNode) override {
        (void)lpNode;
        // `function f()` names its prototype `f`; `f = function()` leaves it nameless
        const auto target = NodeCast<IdentifierExpressionNode>(lpNode->left);
        if (const auto function = NodeCast<FunctionDeclarationNode>(lpNode->right);
            target && target->identifier && function && lpNode->extraLeft.empty() && lpNode->extraRight.empty() && !function->bAnonymousInSource &&
            function->functionName == target->identifier->name) {
            buffer << this->GetIndentation() << (function->bNative ? "@native function " : "function ") << RestoreReservedNames(function->functionName) << "(";
            EmitFunctionRest(function.get());
            this->NextLine();
            return;
        }
        buffer << this->GetIndentation();
        // Assignment targets never wrap; values use statement precedence.
        EmitWithPrecedence(0, lpNode->left.get());
        for (const auto &target : lpNode->extraLeft) {
            buffer << ", ";
            EmitWithPrecedence(0, target.get());
        }
        buffer << " = ";
        EmitWithPrecedence(0, lpNode->right.get());
        for (const auto &value : lpNode->extraRight) {
            buffer << ", ";
            EmitWithPrecedence(0, value.get());
        }
        this->NextLine();
    }

    void Visit(BinaryExpressionNode *lpNode) override {
        (void)lpNode;
        // Walk deep binary left spines iteratively to bound stack use.
        const int savedMin = m_minPrecedence;
        struct SpineEntry {
            BinaryExpressionNode *node;
            int leftMin;
            int rightMin;
            bool wrap;
            bool optional;
        };
        std::vector<SpineEntry> spine;
        BinaryExpressionNode *cur = lpNode;
        while (true) {
            const int prec = OperatorPrecedence(cur->op);
            const bool rightAssoc = IsRightAssociative(cur->op);
            const bool wrap = prec < m_minPrecedence;
            int leftMin = rightAssoc ? prec + 1 : prec;
            int rightMin = cur->op == "=" ? 0 : rightAssoc ? prec : prec + 1;
            bool optional = false;
            if (IsAssociative(cur->op)) {
                if (auto rb = NodeCast<BinaryExpressionNode>(cur->right); rb && rb->op == cur->op) {
                    // the kept parentheses only shape bytecode; past the cap they would outnest the Luau parser
                    optional = cur->op != ".." && EndsInConstant(cur->right, cur->op) && m_optionalParens < kOptionalParenDepth;
                    if (!optional)
                        rightMin = prec;
                }
                // `(a .. b) .. c` concatenates `a .. b` first; without parentheses it would reparse as `a .. (b .. c)`
                if (auto lb = NodeCast<BinaryExpressionNode>(cur->left); lb && lb->op == cur->op && !rightAssoc)
                    leftMin = prec;
            }
            spine.push_back({cur, leftMin, rightMin, wrap, optional});
            auto lb = NodeCast<BinaryExpressionNode>(cur->left);
            if (!lb)
                break;
            // Match recursive precedence propagation.
            m_minPrecedence = leftMin;
            cur = lb.get();
        }

        for (auto it = spine.begin(); it != spine.end(); ++it)
            if (it->wrap)
                buffer << "(";

        const auto &innermost = spine.back();
        m_minPrecedence = innermost.leftMin;
        innermost.node->left->Accept(this);
        for (auto it = spine.rbegin(); it != spine.rend(); ++it) {
            buffer << " " << it->node->op << " ";
            m_optionalParens += it->optional;
            EmitWithPrecedence(it->rightMin, it->node->right.get());
            m_optionalParens -= it->optional;
            if (it->wrap)
                buffer << ")";
        }

        m_minPrecedence = savedMin;
    }

    void Visit(IfExpressionNode *lpNode) override {
        // If-expressions need parentheses inside operators; nested else arms form elseif chains.
        const bool wrap = m_minPrecedence > 0;
        if (wrap)
            buffer << "(";
        IfExpressionNode *cur = lpNode;
        buffer << "if ";
        EmitWithPrecedence(1, cur->condition.get());
        buffer << " then ";
        EmitWithPrecedence(1, cur->thenExpr.get());
        while (auto elseIf = NodeCast<IfExpressionNode>(cur->elseExpr)) {
            buffer << " elseif ";
            EmitWithPrecedence(1, elseIf->condition.get());
            buffer << " then ";
            EmitWithPrecedence(1, elseIf->thenExpr.get());
            cur = elseIf.get();
        }
        buffer << " else ";
        EmitWithPrecedence(1, cur->elseExpr.get());
        if (wrap)
            buffer << ")";
    }

    void Visit(StringLiteralNode *lpNode) override {
        (void)lpNode;

        if (lpNode->bUseParenthesis)
            buffer << "(";

        // Use long brackets only when contents cannot terminate or invalidate the literal.
        const std::string &v = lpNode->value;
        // A trailing bracket would fuse with the delimiter.
        // Long brackets write bytes verbatim; only ASCII is safe in a UTF-8 source. Anything else
        // (including lone high bytes) goes through the quoted form, which escapes byte-for-byte.
        // Up to three line breaks read better escaped, which is how programs write them.
        const bool longSafe = std::ranges::count(v, '\n') >= 4 && v.find("]]") == std::string::npos && v.back() != ']' &&
                              std::ranges::all_of(v, [](unsigned char c) { return (c >= 0x20 && c < 0x7f) || c == '\n' || c == '\t'; });
        if (longSafe)
            buffer << (v.front() == '\n' ? "[[\n" : "[[") << v << "]]"; // a line break right after the bracket is not part of the string
        else
            EmitQuotedString(v);

        if (lpNode->bUseParenthesis)
            buffer << ")";
    }

    void Visit(NumberLiteralNode *lpNode) override {
        // Floating-point predicates can fold to false under fast-math.
        const uint64_t bits = std::bit_cast<uint64_t>(lpNode->value);
        const uint64_t magnitude = bits & 0x7fffffffffffffffULL;
        // a leading minus lexes as unary, which binds looser than `^`; `0 / 0` folds to the NaN with the sign bit set
        const bool nan = magnitude > 0x7ff0000000000000ULL;
        const bool infinite = magnitude == 0x7ff0000000000000ULL;
        const bool leadingMinus = nan ? !(bits >> 63) : (bits >> 63) && (!infinite || m_bNamesMathConstants);
        const bool wrap = lpNode->bUseParenthesis || (leadingMinus && kUnaryPrec < m_minPrecedence);
        if (wrap)
            buffer << "(";
        if (nan)
            buffer << ((bits >> 63) ? "(0 / 0)" : "-(0 / 0)");
        else if (infinite && m_bNamesMathConstants)
            buffer << ((bits >> 63) ? "-math.huge" : "math.huge");
        else if (infinite)
            buffer << ((bits >> 63) ? "(-1 / 0)" : "(1 / 0)");
        else if (magnitude == std::bit_cast<uint64_t>(std::numbers::pi) && m_bNamesMathConstants)
            buffer << ((bits >> 63) ? "-math.pi" : "math.pi");
        else {
            // `3e6`, not `3e+06`
            auto text = std::format("{}", lpNode->value);
            if (auto at = text.find('e'); at != std::string::npos) {
                if (text[++at] == '+')
                    text.erase(at, 1);
                else if (text[at] == '-')
                    ++at;
                while (at + 1 < text.size() && text[at] == '0')
                    text.erase(at, 1);
            }
            buffer << text;
        }
        if (wrap)
            buffer << ")";
    }

    void Visit(BooleanLiteralNode *lpNode) override {
        (void)lpNode;
        if (lpNode->bUseParenthesis)
            buffer << "(";
        buffer << (lpNode->value ? "true" : "false");
        if (lpNode->bUseParenthesis)
            buffer << ")";
    }

    void Visit(IdentifierExpressionNode *lpNode) override {
        (void)lpNode;
        if (m_packHoistedImpls && m_hoistedImplReads.contains(lpNode)) {
            buffer << m_hoistedImplTable << "[\"" << RestoreReservedNames(lpNode->identifier->name) << "\"]";
            return;
        }
        lpNode->identifier->Accept(this);
    }

    static bool IsHoistedImpl(const Statement *statement) {
        return statement && statement->nodeKind == ASTNodeKind::FunctionDeclarationNode &&
               static_cast<const FunctionDeclarationNode *>(statement)->bIsHoistedImpl;
    }

    // The lifted bodies outnumber the locals a chunk may have: they become fields of one table, and so does every use of one.
    void PackHoistedImpls(const RootNode &root) {
        m_packHoistedImpls = true;
        std::unordered_set<std::string> impls;
        for (const auto &statement : root.programBody)
            if (IsHoistedImpl(statement.get()))
                impls.insert(static_cast<const FunctionDeclarationNode *>(statement.get())->functionName);
        const Fission::ScopeMap names{root.programBody};
        const auto taken = [&](const Fission::ScopeMap::Occurrence &occurrence) { return names.NameOf(occurrence) == m_hoistedImplTable; };
        while (std::ranges::any_of(names.Occurrences(), taken))
            m_hoistedImplTable += '_';
        for (const auto &occurrence : names.Occurrences()) {
            if (!occurrence.node || occurrence.node->nodeKind != ASTNodeKind::IdentifierExpression || occurrence.global)
                continue;
            // one body may use another declared further down
            if (occurrence.binding == Fission::ScopeMap::kNone ? impls.contains(names.NameOf(occurrence))
                                                               : IsHoistedImpl(names.Bindings()[occurrence.binding].declaration))
                m_hoistedImplReads.insert(occurrence.node);
        }
    }

    std::string GenerateSource(RootNode *lpRoot, std::string vectorConstructorAlias = {}) {
        // A SourceGenerator instance is reused across decompiles.
        buffer.str("");
        buffer.clear();
        m_vectorConstructorAlias = std::move(vectorConstructorAlias);
        m_sawVectorConstant = m_sawClassSyntax = m_sawExportSyntax = false;
        m_packHoistedImpls = false;
        m_hoistedImplTableEmitted = false;
        m_hoistedImplTable = "__fission_impls";
        m_hoistedImplReads.clear();
        if (std::ranges::count_if(lpRoot->programBody, [](const std::shared_ptr<Statement> &statement) { return IsHoistedImpl(statement.get()); }) > 64)
            PackHoistedImpls(*lpRoot);
        dwIndentationLevel = 0;
        m_minPrecedence = 0;
        m_optionalParens = 0;
        m_block = {};
        m_statementCall = nullptr;
        m_measuring = 0;
        m_measureMultiline = false;
        m_classMethod = false;
        m_superTempCounter = 0;
        m_tableInlineCache.clear();
        lpRoot->Accept(this);
        return buffer.str();
    }

    void Visit(VariableDeclarationNode *lpNode) override {
        (void)lpNode;
        buffer << this->GetIndentation();
        if (lpNode->bExported) {
            m_sawExportSyntax = true;
            buffer << "export ";
        }
        buffer << (lpNode->bConst ? "const " : "local ");
        lpNode->identifier->Accept(this);
        if (lpNode->type && ShouldEmitTypeAnnotation(*lpNode->type)) {
            buffer << ": ";
            lpNode->type.value()->Accept(this);
        }
        for (size_t index = 0; index < lpNode->extraIdentifiers.size(); ++index) {
            buffer << ", ";
            lpNode->extraIdentifiers[index]->Accept(this);
            if (index < lpNode->extraTypes.size() && lpNode->extraTypes[index] && ShouldEmitTypeAnnotation(lpNode->extraTypes[index])) {
                buffer << ": ";
                lpNode->extraTypes[index]->Accept(this);
            }
        }
        const auto isNil = [](const std::shared_ptr<Expression> &value) { return value && NodeCast<NilLiteralNode>(value); };
        const bool bare = !lpNode->bConst && !lpNode->bExported && isNil(lpNode->value) && std::ranges::all_of(lpNode->extraValues, isNil);
        if (lpNode->value != nullptr && !bare) {
            buffer << " = ";
            lpNode->value->Accept(this);
            for (const auto &value : lpNode->extraValues) {
                buffer << ", ";
                value->Accept(this);
            }
        }
        this->NextLine();
    }
    void Visit(NilLiteralNode *lpNode) override {
        (void)lpNode;
        if (lpNode->bUseParenthesis)
            buffer << "(";
        buffer << "nil";
        if (lpNode->bUseParenthesis)
            buffer << ")";
    }

    // Table entries use primary-expression precedence.
    void EmitTableEntry(const std::shared_ptr<Expression> &entry) {
        // Only assignment nodes encode keyed entries; other binary expressions remain values.
        if (auto lpBinExpr = NodeCast<BinaryExpressionNode>(entry); lpBinExpr && lpBinExpr->op == "=") {
            if (auto str = AsLiteral<StringLiteralNode>(lpBinExpr->left)) {
                buffer << "[";
                EmitQuotedString(str->value);
                buffer << "] " << lpBinExpr->op << " ";
                lpBinExpr->right->Accept(this);
                return;
            }
        }
        entry->Accept(this);
    }

    // Render entries separately to choose inline or multi-line layout.
    // Stops as soon as a newline or the column limit is certain, so each table is measured in bounded work.
    TableInlineForm RenderTableEntriesInline(const std::vector<std::shared_ptr<Expression>> &entries) {
        std::stringstream scratch;
        scratch.swap(buffer); // buffer now empty; the real output is parked in `scratch`
        const int savedMin = m_minPrecedence;
        const bool savedMultiline = m_measureMultiline;
        m_minPrecedence = 0;
        m_measureMultiline = false;
        ++m_measuring;
        TableInlineForm form;
        for (size_t i = 0; i < entries.size(); ++i) {
            EmitTableEntry(entries[i]);
            if (m_measureMultiline || static_cast<size_t>(buffer.tellp()) + 4 > kTableInlineColumnLimit) {
                form.multiline = true;
                break;
            }
            if (i + 1 < entries.size())
                buffer << ", ";
        }
        --m_measuring;
        m_measureMultiline = savedMultiline;
        m_minPrecedence = savedMin;
        form.text = buffer.str();
        form.multiline = form.multiline || form.text.find('\n') != std::string::npos;
        buffer.swap(scratch); // restore the real output stream
        return form;
    }

    void Visit(TableLiteralNode *lpNode) override {
        // Enforce the decompile budget during table measurement.
        Fission::CheckDecompileDeadline();
        if (lpNode->bUseParenthesis)
            buffer << "(";

        if (lpNode->expressions.empty()) {
            buffer << "{}";
            if (lpNode->bUseParenthesis)
                buffer << ")";
            return;
        }

        // Cache inline forms so nested width measurement remains linear.
        auto cached = m_tableInlineCache.find(lpNode);
        if (cached == m_tableInlineCache.end())
            cached = m_tableInlineCache.emplace(lpNode, RenderTableEntriesInline(lpNode->expressions)).first;
        const TableInlineForm &inlineForm = cached->second;
        const size_t indentWidth = dwIndentationLevel * kIndentationSpaceCount;
        // Split nested blocks or forms that exceed the estimated column limit.
        const bool multiline = inlineForm.multiline || (indentWidth + inlineForm.text.size() + 4) > kTableInlineColumnLimit;

        if (m_measuring > 0 && multiline) {
            m_measureMultiline = true; // the enclosing table cannot stay on one line either
            return;
        }

        if (!multiline) {
            buffer << "{ " << inlineForm.text << " }";
        } else {
            buffer << "{";
            this->NextLine();
            this->IncreaseIndentation();
            const int savedMin = m_minPrecedence;
            m_minPrecedence = 0;
            for (const auto &entry : lpNode->expressions) {
                buffer << this->GetIndentation();
                EmitTableEntry(entry);
                buffer << ","; // trailing comma on each line; luau permits a dangling separator
                this->NextLine();
            }
            m_minPrecedence = savedMin;
            this->DecreaseIndentation();
            buffer << this->GetIndentation() << "}";
        }

        if (lpNode->bUseParenthesis)
            buffer << ")";
    }

    void Visit(NameCallExpressionNode *lpNode) override {
        const bool statement = StandsAlone(lpNode);
        if (statement) {
            buffer << this->GetIndentation();
            EmitResults(*lpNode);
        }
        // a string is one value and no statement
        if ((statement && lpNode->rets.size() != 1) || !TryEmitInterpolation(lpNode)) {
            const bool wrapOne = !statement && lpNode->bAdjustToOne;
            if (wrapOne)
                buffer << "("; // truncate a multiret method call to one value in a spread position
            EmitPrefix(lpNode->calledOn);
            buffer << ":";
            lpNode->callWhat->Accept(this);
            buffer << "(";
            EmitList(lpNode->arguments);
            buffer << (wrapOne ? "))" : ")");
        }
        if (statement)
            this->NextLine();
    }

    void Visit(ForNumericNode *lpNode) override {
        buffer << this->GetIndentation();
        buffer << "for ";
        lpNode->loopVariable->Accept(this);
        buffer << " = ";
        lpNode->startVariable->Accept(this);
        buffer << ", ";
        lpNode->maxIncreased->Accept(this);
        // an omitted step compiles to the same `LOADN 1`
        const auto step = AsLiteral<NumberLiteralNode>(lpNode->increaseBy);
        if (lpNode->increaseBy && (!step || step->value != 1)) {
            buffer << ", ";
            lpNode->increaseBy->Accept(this);
        }
        buffer << " do";
        this->NextLine();
        EmitBody(lpNode->lpLoopBody);
        buffer << this->GetIndentation();
        buffer << "end";
        this->NextLine();
    }

    void Visit(ForGeneralNode *lpNode) override {
        buffer << this->GetIndentation() << "for ";
        for (size_t i = 0; i < lpNode->loopVariables.size(); ++i) {
            if (i > 0)
                buffer << ", ";
            lpNode->loopVariables[i]->Accept(this);
        }
        buffer << " in ";
        lpNode->generator->Accept(this);
        if (lpNode->state || lpNode->index) {
            buffer << ", ";
            if (lpNode->state)
                lpNode->state->Accept(this);
            else
                buffer << "nil";
        }
        if (lpNode->index) {
            buffer << ", ";
            lpNode->index->Accept(this);
        }
        buffer << " do";
        this->NextLine();
        EmitBody(lpNode->body);
        buffer << this->GetIndentation() << "end";
        this->NextLine();
    }

    void Visit(CompoundBinaryExpressionNode *lpNode) override {
        (void)lpNode;
        buffer << this->GetIndentation();
        // Luau lacks compound logical assignments.
        const std::string &op = lpNode->op;
        const bool compoundable = op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^" || op == "..";
        if (compoundable) {
            lpNode->left->Accept(this);
            buffer << " " << op << "= ";
            lpNode->right->Accept(this);
        } else {
            const int prec = OperatorPrecedence(op);
            lpNode->left->Accept(this);
            buffer << " = ";
            EmitWithPrecedence(prec, lpNode->left.get());
            buffer << " " << op << " ";
            EmitWithPrecedence(prec + 1, lpNode->right.get());
        }
        this->NextLine();
    }

    void Visit(RepeatStatementNode *lpNode) override {
        (void)lpNode;
        buffer << this->GetIndentation() << "repeat";
        this->NextLine();
        EmitBody(lpNode->body);
        buffer << this->GetIndentation() << "until ";
        if (lpNode->condition)
            EmitWithPrecedence(0, lpNode->condition.get());
        else
            buffer << "true"; // a missing condition is malformed; emit a parseable placeholder
        this->NextLine();
    }

    void Visit(VarArgExpression *lpNode) override {
        if (lpNode->bAdjustToOne)
            buffer << "(";
        buffer << "..."; /* legitimately. */
        if (lpNode->bAdjustToOne)
            buffer << ")";
    }

    void Visit(TableBinaryExpressionNode *lpNode) override {
        // Computed table keys require brackets; values do not.
        (void)lpNode;
        buffer << "[";
        std::stringstream keyBuf;
        keyBuf.swap(buffer);
        lpNode->left->Accept(this);
        keyBuf.swap(buffer);
        const std::string key = keyBuf.str();
        if (!key.empty() && key.front() == '[')
            buffer << ' ';
        buffer << key;
        buffer << "] " << lpNode->op << " ";
        lpNode->right->Accept(this);
    }
    void Visit(IntegerLiteralNode *lpNode) override {
        // The experimental integer type is gone; integral values are ordinary numbers now.
        const bool wrap = lpNode->bUseParenthesis || (lpNode->value < 0 && kUnaryPrec < m_minPrecedence);
        if (wrap)
            buffer << "(";
        buffer << std::format("{}", lpNode->value);
        if (wrap)
            buffer << ")";
    }

    void Visit(VectorNode *lpNode) override {
        m_sawVectorConstant = true;
        const auto emitComponent = [&](auto component) {
            const double value = static_cast<double>(component);
            const uint64_t bits = std::bit_cast<uint64_t>(value);
            const uint64_t magnitude = bits & 0x7fffffffffffffffULL;
            if (magnitude > 0x7ff0000000000000ULL) {
                // Luau folds `0 / 0` to the negative quiet NaN. A NaN constant with the sign bit
                // clear needs a unary minus to recompile to the same bit pattern (and therefore the
                // same vector constant).
                buffer << ((bits >> 63) ? "(0 / 0)" : "-(0 / 0)");
            } else if (magnitude == 0x7ff0000000000000ULL) {
                if (m_bNamesMathConstants)
                    buffer << ((bits >> 63) ? "-math.huge" : "math.huge");
                else {
                    NumberLiteralNode literal{value};
                    literal.Accept(this);
                }
            } else {
                buffer << std::format("{}", component);
            }
        };
        std::visit(
            [&](const auto &components) {
                const auto [x, y, z, w] = components;
                (void)w;
                // a vector constant only comes from the constructor; `Vector3.zero` and the axes are imports
                buffer << (m_vectorConstructorAlias.empty() ? vectorConstructor : m_vectorConstructorAlias) << "(";
                emitComponent(x);
                buffer << ", ";
                emitComponent(y);
                buffer << ", ";
                emitComponent(z);
                buffer << ")";
            },
            lpNode->components
        );
    }
};
