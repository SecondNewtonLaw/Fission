//
// Created by Dottik on 14/12/2026.
//

// `local v; if x < L then v = L elseif x > U then v = U else v = x end` over a value proven a number is `math.clamp(x, L, U)`,
// and the two-way picks between a pair of numbers are `math.min`, `math.max` and `math.abs`. Each rewrite keeps the exact
// result of the branches, NaN and signed zero included, as Luau's library computes it.
// A search loop over a table only ever filled as a sequence of primitives is `table.find`.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SafetyGuard.hpp"
#include "SourceGenerator/Generator.hpp"

#include <cmath>
#include <algorithm>
#include <functional>
#include <initializer_list>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

class LibraryIdiomFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        const auto shadowed = Shadowed(statements, {"math", "table"});
        m_mathFree = (shadowed & 1) == 0;
        m_tableFree = (shadowed & 2) == 0;
        WalkBlock(statements);
    }

  protected:
    // `lo < hi`, or `lo <= hi` when not strict
    struct Comparison {
        std::shared_ptr<Expression> lo, hi;
        bool strict = true;
    };

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        if (!expression || expression->nodeKind != ASTNodeKind::IdentifierExpression)
            return nullptr;
        const auto &identifier = std::static_pointer_cast<IdentifierExpressionNode>(expression)->identifier;
        return identifier && !identifier->bIsGlobal ? &identifier->name : nullptr;
    }

    static bool IsGlobal(const std::shared_ptr<Expression> &expression, const std::string &name) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->bIsGlobal && identifier->identifier->name == name;
    }

    static std::optional<double> Literal(const std::shared_ptr<Expression> &expression) {
        if (const auto negated = NodeCast<UnaryExpressionNode>(expression); negated && negated->op == "-") {
            const auto value = Literal(negated->operand);
            return value ? std::optional{-*value} : std::nullopt;
        }
        const auto literal = AsLiteral<NumberLiteralNode>(expression);
        if (!literal || !Fission::IsFiniteDouble(literal->value))
            return std::nullopt;
        return literal->value;
    }

    static bool Shadows(const std::vector<std::shared_ptr<Statement>> &statements, const std::string &global) { return Shadowed(statements, {global}) != 0; }

    // bit i set when a local somewhere is named `globals[i]`
    static uint32_t Shadowed(const std::vector<std::shared_ptr<Statement>> &statements, std::initializer_list<std::string_view> globals) {
        ShadowScan scan{std::span(globals.begin(), globals.size())};
        scan.Block(statements);
        return scan.found;
    }

  private:
    struct ShadowScan {
        std::span<const std::string_view> globals;
        uint32_t found = 0;

        bool Done() const { return found == (uint32_t{1} << globals.size()) - 1; }

        void Name(const std::string *named) {
            if (!named)
                return;
            for (size_t i = 0; i < globals.size(); ++i)
                if (*named == globals[i])
                    found |= uint32_t{1} << i;
        }

        void Expression(const std::shared_ptr<::Expression> &node) {
            if (Done() || !node)
                return;
            if (const auto *named = NameOf(node)) {
                Name(named);
                return;
            }
            if (node->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto *closure = static_cast<FunctionDeclarationNode *>(node.get());
                for (const auto &[_, argument] : closure->argumentsNames)
                    if (argument)
                        Name(NameOf(argument->argumentName));
                if (closure->lpFunctionBody)
                    Block(closure->lpFunctionBody->body);
                return;
            }
            ForEachSubExpression(node, [&](const std::shared_ptr<::Expression> &child) { Expression(child); });
        }

        void Block(const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &statement : body) {
                if (Done() || !statement)
                    return;
                if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
                    Expression(declaration->identifier);
                    for (const auto &extra : declaration->extraIdentifiers)
                        Expression(extra);
                }
                if (const auto *generic = NodeAs<ForGeneralNode>(statement))
                    for (const auto &variable : generic->loopVariables)
                        Expression(variable);
                if (const auto *numeric = NodeAs<ForNumericNode>(statement))
                    Expression(numeric->loopVariable);
                ForEachStatementExpression(statement, [&](const std::shared_ptr<::Expression> &expression) { Expression(expression); });
                if (const auto standalone = AsExpression(statement))
                    Expression(standalone);
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { Block(nested); });
            }
        }
    };

  protected:
    // every statement of the function, closures aside; true when `visit` asks to stop
    static bool AnyStatement(const std::vector<std::shared_ptr<Statement>> &body, const std::function<bool(const std::shared_ptr<Statement> &)> &visit) {
        for (const auto &statement : body) {
            if (!statement)
                continue;
            if (visit(statement))
                return true;
            bool stop = false;
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { stop = stop || AnyStatement(nested, visit); });
            if (stop)
                return true;
        }
        return false;
    }

    static bool ClosureMentions(const std::shared_ptr<Statement> &statement, const std::string &name) {
        bool found = false;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (found || !node)
                return;
            if (const auto closure = NodeCast<FunctionDeclarationNode>(node)) {
                if (closure->lpFunctionBody)
                    for (const auto &inner : closure->lpFunctionBody->body)
                        found = found || DeclarationHoister::Mentions(inner, name);
                return;
            }
            ForEachSubExpression(node, expression);
        };
        ForEachStatementExpression(statement, expression);
        if (const auto standalone = AsExpression(statement))
            expression(standalone);
        return found;
    }

    // `statement` stores into `name` itself, or into one of its fields
    static bool Stores(const std::shared_ptr<Statement> &statement, const std::string &name, const bool field) {
        bool found = false;
        const auto target = [&](const std::shared_ptr<Expression> &left) {
            if (const auto *named = NameOf(left))
                found = found || (!field && *named == name);
            const auto index = NodeCast<IndexExpressionNode>(left);
            const auto member = NodeCast<MemberExpressionNode>(left);
            const auto *base = index ? NameOf(index->left) : member ? NameOf(member->table) : nullptr;
            found = found || (field && base && *base == name);
        };
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            target(assignment->left);
            for (const auto &extra : assignment->extraLeft)
                target(extra);
        } else if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement))
            target(compound->left);
        else if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement); wrapped && NodeCast<CompoundBinaryExpressionNode>(wrapped->expression))
            target(NodeCast<CompoundBinaryExpressionNode>(wrapped->expression)->left);
        if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement)) {
            const auto call = NodeCast<CallExpressionNode>(wrapped->expression);
            if (call && call->bIsLocalDeclaration)
                for (const auto &result : call->rets)
                    found = found || (!field && NameOf(result) && *NameOf(result) == name);
        }
        if (const auto generic = NodeCast<ForGeneralNode>(statement))
            for (const auto &variable : generic->loopVariables)
                found = found || (!field && NameOf(variable) && *NameOf(variable) == name);
        if (const auto numeric = NodeCast<ForNumericNode>(statement))
            found = found || (!field && NameOf(numeric->loopVariable) && *NameOf(numeric->loopVariable) == name);
        return found;
    }

    using Path = std::vector<std::pair<const std::vector<std::shared_ptr<Statement>> *, size_t>>;

    static bool Named(const std::shared_ptr<Expression> &expression, const std::string &name) { return NameOf(expression) && *NameOf(expression) == name; }

    // the value `statement` binds a new local `name` to, null when unknown; nothing when it binds no such local
    static std::optional<std::shared_ptr<Expression>> Declares(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (Named(declaration->identifier, name))
                return declaration->value;
            if (std::ranges::any_of(declaration->extraIdentifiers, [&](const auto &extra) { return Named(extra, name); }))
                return std::shared_ptr<Expression>{};
            return std::nullopt;
        }
        const auto wrapped = NodeCast<ExpressionStatementNode>(statement);
        if (const auto call = wrapped ? NodeCast<CallExpressionNode>(wrapped->expression) : nullptr; call && call->bIsLocalDeclaration) {
            for (const auto &result : call->rets) {
                if (!Named(result, name))
                    continue;
                if (call->rets.size() != 1)
                    return std::shared_ptr<Expression>{};
                auto value = Fission::MakeShared<CallExpressionNode>(*call);
                value->rets.clear();
                return std::shared_ptr<Expression>{value};
            }
        }
        if (const auto function = NodeCast<FunctionDeclarationNode>(AsExpression(statement)); function && function->bIsLocalDeclaration && function->functionName == name)
            return std::shared_ptr<Expression>{};
        return std::nullopt;
    }

    struct Binding {
        std::shared_ptr<Expression> value;
        // down to the declaring statement, or to the loop that binds it
        Path path;
        bool loop = false;
    };

    // the local `name` means where `path` ends, within the function
    static std::optional<Binding> Resolve(const std::string &name, const Path &path) {
        for (size_t level = path.size(); level-- > 0;) {
            const auto &[block, index] = path[level];
            if (level + 1 < path.size()) {
                const auto &holder = (*block)[index];
                bool bound = false;
                if (const auto generic = NodeCast<ForGeneralNode>(holder))
                    bound = std::ranges::any_of(generic->loopVariables, [&](const auto &variable) { return Named(variable, name); });
                if (const auto numeric = NodeCast<ForNumericNode>(holder))
                    bound = Named(numeric->loopVariable, name);
                if (bound)
                    return Binding{nullptr, Path(path.begin(), path.begin() + static_cast<std::ptrdiff_t>(level) + 1), true};
            }
            for (size_t at = index; at-- > 0;)
                if (auto value = Declares((*block)[at], name)) {
                    Path where(path.begin(), path.begin() + static_cast<std::ptrdiff_t>(level));
                    where.emplace_back(block, at);
                    return Binding{*value, std::move(where)};
                }
        }
        return std::nullopt;
    }

    // the statements a declaration's scope covers until another declaration of the name shadows it
    static std::vector<std::shared_ptr<Statement>> Reach(const std::string &name, const Path &where) {
        const auto &[block, at] = where.back();
        std::vector<std::shared_ptr<Statement>> reach;
        for (size_t index = at + 1; index < block->size() && !((*block)[index] && Declares((*block)[index], name)); ++index)
            if ((*block)[index])
                reach.push_back((*block)[index]);
        return reach;
    }

    static bool Steady(const std::string &name, const Path &where) {
        return !AnyStatement(Reach(name, where), [&](const std::shared_ptr<Statement> &statement) {
            return Stores(statement, name, false) || ClosureMentions(statement, name);
        });
    }

    // a local table built from numbers alone, only ever walked by `ipairs`, indexed or measured
    bool NumericTable(const std::string &name, const Path &path) const {
        const auto binding = Resolve(name, path);
        const auto table = binding && !binding->loop ? AsLiteral<TableLiteralNode>(binding->value) : nullptr;
        if (!table || !Steady(name, binding->path) ||
            !std::ranges::all_of(table->expressions, [&](const auto &entry) { return Number(entry, binding->path); }))
            return false;
        bool ok = true;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (!ok || !node)
                return;
            if (Named(node, name)) {
                ok = false;
                return;
            }
            if (const auto call = NodeCast<CallExpressionNode>(node);
                call && IsGlobal(call->callee, "ipairs") && call->arguments.size() == 1 && Named(call->arguments.front(), name))
                return;
            if (const auto index = NodeCast<IndexExpressionNode>(node); index && Named(index->left, name)) {
                expression(index->right);
                return;
            }
            if (const auto length = NodeCast<UnaryExpressionNode>(node); length && length->op == "#" && Named(length->operand, name))
                return;
            ForEachSubExpression(node, expression);
        };
        AnyStatement(Reach(name, binding->path), [&](const std::shared_ptr<Statement> &statement) {
            ok = ok && !Stores(statement, name, true);
            ForEachStatementExpression(statement, expression);
            if (const auto standalone = AsExpression(statement))
                expression(standalone);
            return !ok;
        });
        return ok;
    }

    static bool SelectCount(const std::shared_ptr<Expression> &expression) {
        const auto call = NodeCast<CallExpressionNode>(expression);
        const auto key = call && call->arguments.size() == 2 ? AsLiteral<StringLiteralNode>(call->arguments.front()) : nullptr;
        return key && key->value == "#" && IsGlobal(call->callee, "select") && NodeCast<VarArgExpression>(call->arguments.back());
    }

    bool Number(const std::shared_ptr<Expression> &expression) const { return Number(expression, m_here); }

    // `expression`, read where `path` ends, always evaluates to a number, calling nothing but `select("#", ...)`
    bool Number(const std::shared_ptr<Expression> &expression, const Path &path) const {
        if (!expression || m_depth > 64)
            return false;
        ++m_depth;
        struct Leave {
            int &depth;
            ~Leave() { --depth; }
        } leave{m_depth};
        if (AsLiteral<NumberLiteralNode>(expression) || SelectCount(expression))
            return true;
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression))
            return unary->op == "-" && Number(unary->operand, path);
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression) {
            static constexpr std::string_view arithmetic[] = {"+", "-", "*", "/", "%", "//", "^"};
            return std::ranges::contains(arithmetic, binary->op) && Number(binary->left, path) && Number(binary->right, path);
        }
        const auto *name = NameOf(expression);
        const auto binding = name ? Resolve(*name, path) : std::nullopt;
        if (!binding)
            return false;
        if (binding->loop)
            return NumericLoop((*binding->path.back().first)[binding->path.back().second], binding->path);
        return binding->value && Steady(*name, binding->path) && Number(binding->value, binding->path);
    }
    // no call but within a proven number
    bool Plain(const std::shared_ptr<Expression> &expression) const {
        if (SelectCount(expression))
            return false;
        bool plain = true;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { plain = plain && Plain(child); });
        return plain && Number(expression);
    }

    bool Same(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) const {
        if (!a || !b)
            return false;
        const auto render = [](const std::shared_ptr<Expression> &expression) {
            SourceGenerator generator;
            generator.bOmitInformationalComments = true;
            expression->Accept(&generator);
            return generator.buffer.str();
        };
        return a->nodeKind == b->nodeKind && render(a) == render(b);
    }

    static std::optional<Comparison> Compare(const std::shared_ptr<Expression> &condition) {
        const auto binary = NodeCast<BinaryExpressionNode>(condition);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return std::nullopt;
        if (binary->op == "<" || binary->op == "<=")
            return Comparison{binary->left, binary->right, binary->op == "<"};
        if (binary->op == ">" || binary->op == ">=")
            return Comparison{binary->right, binary->left, binary->op == ">"};
        return std::nullopt;
    }

    // the value the arms of `if` give `name`, as a pick when they branch again
    static std::shared_ptr<Expression> ArmValue(const std::shared_ptr<BlockStatementNode> &arm, const std::string &name) {
        if (!arm || arm->body.size() != 1)
            return nullptr;
        if (const auto nested = NodeCast<IfStatementNode>(arm->body.front()))
            return PickOf(*nested, name);
        const auto assignment = NodeCast<AssignmentStatementNode>(arm->body.front());
        if (!assignment || !assignment->extraLeft.empty() || !NameOf(assignment->left) || *NameOf(assignment->left) != name ||
            DeclarationHoister::ExpressionMentions(assignment->right, name))
            return nullptr;
        // `c and K or e` with K never false or nil picks like `if c then K else e`
        if (const auto alternative = NodeCast<BinaryExpressionNode>(assignment->right);
            alternative && alternative->nodeKind == ASTNodeKind::BinaryExpression && alternative->op == "or")
            if (const auto both = NodeCast<BinaryExpressionNode>(alternative->left);
                both && both->nodeKind == ASTNodeKind::BinaryExpression && both->op == "and" && AsLiteral<NumberLiteralNode>(both->right))
                return Fission::MakeShared<IfExpressionNode>(both->left, both->right, alternative->right);
        return assignment->right;
    }

    static std::shared_ptr<Expression> PickOf(const IfStatementNode &branch, const std::string &name) {
        auto then = ArmValue(branch.thenBranch, name), otherwise = ArmValue(branch.elseBranch, name);
        if (!then || !otherwise || DeclarationHoister::ExpressionMentions(branch.condition, name))
            return nullptr;
        return Fission::MakeShared<IfExpressionNode>(branch.condition, then, otherwise);
    }

    static std::shared_ptr<Expression> MathCall(const std::string &function, std::vector<std::shared_ptr<Expression>> arguments) {
        auto math = Fission::MakeShared<Identifier>("math");
        math->bIsGlobal = true;
        const auto callee = Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<IdentifierExpressionNode>(math), function);
        for (auto &argument : arguments)
            argument = CloneExpression(argument);
        return Fission::MakeShared<CallExpressionNode>(callee, std::move(arguments), std::vector<std::shared_ptr<Expression>>{}, false, true);
    }

    static std::shared_ptr<BinaryExpressionNode> Difference(const std::shared_ptr<Expression> &expression) {
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        return binary && binary->nodeKind == ASTNodeKind::BinaryExpression && binary->op == "-" ? binary : nullptr;
    }

    static bool NonzeroLiteral(const std::shared_ptr<Expression> &expression) {
        const auto value = Literal(expression);
        return value && *value != 0;
    }

    std::shared_ptr<Expression> Fold(const IfExpressionNode &pick) const {
        const auto comparison = Compare(pick.condition);
        if (!comparison)
            return nullptr;
        const auto &[lo, hi, strict] = *comparison;
        // `x < L ? L : (x > U ? U : x)`, either bound first
        if (const auto inner = NodeCast<IfExpressionNode>(pick.elseExpr)) {
            const auto second = Compare(inner->condition);
            if (!second || !strict || !second->strict)
                return nullptr;
            std::shared_ptr<Expression> value = inner->elseExpr, lower, upper;
            for (const auto &[test, result] : {std::pair{*comparison, pick.thenExpr}, std::pair{*second, inner->thenExpr}}) {
                if (Same(test.lo, value) && Same(test.hi, result) && Literal(result) && !lower)
                    lower = result;
                else if (Same(test.hi, value) && Same(test.lo, result) && Literal(result) && !upper)
                    upper = result;
                else
                    return nullptr;
            }
            if (!lower || !upper || *Literal(lower) > *Literal(upper) || !Plain(value))
                return nullptr;
            return MathCall("clamp", {value, lower, upper});
        }
        const auto &then = pick.thenExpr, &otherwise = pick.elseExpr;
        if (!Plain(lo) || !Plain(hi))
            return nullptr;
        if (strict && Same(then, lo) && Same(otherwise, hi))
            return MathCall("min", {hi, lo});
        if (strict && Same(then, hi) && Same(otherwise, lo))
            return MathCall("max", {lo, hi});
        // `hi - lo` where the test holds, `lo - hi` where not: a zero difference is never negative with a nonzero literal side
        const auto forward = Difference(then), backward = Difference(otherwise);
        if (forward && backward && Same(forward->left, hi) && Same(forward->right, lo) && Same(backward->left, lo) && Same(backward->right, hi) &&
            (NonzeroLiteral(lo) || NonzeroLiteral(hi)))
            return MathCall("abs", {then});
        // a zero floor on `x - C`, the test comparing x against the nonzero literal C
        const auto zero = [](const std::shared_ptr<Expression> &expression) {
            const auto value = Literal(expression);
            return value && *value == 0 && !std::signbit(*value);
        };
        const auto shifted = zero(then) ? backward : zero(otherwise) ? forward : nullptr;
        if (!shifted || !NonzeroLiteral(shifted->right))
            return nullptr;
        const bool below = Same(lo, shifted->left) && Same(hi, shifted->right);
        const bool above = Same(lo, shifted->right) && Same(hi, shifted->left);
        if (!below && !above)
            return nullptr;
        const auto floor = Fission::MakeShared<NumberLiteralNode>(0.0);
        // with the zero on the true side the difference leads, so NaN passes through as the branch does; otherwise zero leads
        if (zero(then))
            return MathCall(below ? "max" : "min", {otherwise, floor});
        return MathCall(below ? "min" : "max", {floor, then});
    }

    struct Range {
        double lo, hi;
        bool integer;
    };
    static constexpr double kExact = 9007199254740992.0;
    static constexpr double kIndexLimit = 2147483647.0;

    static std::optional<Range> Checked(double lo, double hi, bool integer) {
        if (Fission::IsNaNDouble(lo) || Fission::IsNaNDouble(hi) || lo > hi)
            return std::nullopt;
        return Range{lo, hi, integer && lo >= -kExact && hi <= kExact};
    }

    // every expression `visit` sees in `statements`, closure bodies included; `visit` returns the children left to search
    static bool EveryExpression(const std::vector<std::shared_ptr<Statement>> &statements,
                                const std::function<bool(const std::shared_ptr<Expression> &)> &visit,
                                const std::function<bool(const std::shared_ptr<Statement> &)> &statementOk) {
        bool ok = true;
        std::function<void(const std::vector<std::shared_ptr<Statement>> &)> block;
        std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (ok && node && !visit(node))
                ok = false;
        };
        block = [&](const std::vector<std::shared_ptr<Statement>> &body) {
            AnyStatement(body, [&](const std::shared_ptr<Statement> &statement) {
                ok = ok && statementOk(statement);
                ForEachStatementExpression(statement, expression);
                if (const auto standalone = AsExpression(statement))
                    expression(standalone);
                return !ok;
            });
        };
        block(statements);
        return ok;
    }

    // `name` is only read by index or measured in `statements`, closures included, and never written or passed on
    static bool OnlyRead(const std::vector<std::shared_ptr<Statement>> &statements, const std::string &name) {
        const std::function<bool(const std::shared_ptr<Statement> &)> unwritten = [&](const std::shared_ptr<Statement> &statement) {
            return !Stores(statement, name, true) && !Stores(statement, name, false) && !Declares(statement, name);
        };
        std::function<bool(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &node) {
            if (Named(node, name))
                return false;
            if (const auto closure = NodeCast<FunctionDeclarationNode>(node))
                return !closure->lpFunctionBody || EveryExpression(closure->lpFunctionBody->body, visit, unwritten);
            if (const auto index = NodeCast<IndexExpressionNode>(node); index && Named(index->left, name))
                return visit(index->right);
            if (const auto length = NodeCast<UnaryExpressionNode>(node); length && length->op == "#" && Named(length->operand, name))
                return true;
            bool ok = true;
            ForEachSubExpression(node, [&](const std::shared_ptr<Expression> &child) { ok = ok && visit(child); });
            return ok;
        };
        return EveryExpression(statements, visit, unwritten);
    }

    // a table literal of number, string and boolean literals, never written after: indexing it within its length finds one
    std::optional<double> LiteralList(const std::string &name, const Path &path) const {
        const auto binding = Resolve(name, path);
        const auto table = binding && !binding->loop ? AsLiteral<TableLiteralNode>(binding->value) : nullptr;
        if (!table || table->expressions.empty() || !std::ranges::all_of(table->expressions, [](const auto &entry) {
                return AsLiteral<NumberLiteralNode>(entry) || AsLiteral<StringLiteralNode>(entry) || AsLiteral<BooleanLiteralNode>(entry);
            }))
            return std::nullopt;
        if (!OnlyRead(Reach(name, binding->path), name))
            return std::nullopt;
        return static_cast<double>(table->expressions.size());
    }

    // `expression` evaluates to a number, string or boolean, which no metamethod compares
    bool Primitive(const std::shared_ptr<Expression> &expression, const Path &path) const {
        if (Number(expression, path) || AsLiteral<StringLiteralNode>(expression) || AsLiteral<BooleanLiteralNode>(expression))
            return true;
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression) {
            static constexpr std::string_view comparison[] = {"==", "~=", "<", "<=", ">", ">="};
            return std::ranges::contains(comparison, binary->op);
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression)) {
            const auto member = NodeCast<MemberExpressionNode>(call->callee);
            return member && IsGlobal(member->table, "string") && member->key && AsLiteral<StringLiteralNode>(member->key) &&
                   AsLiteral<StringLiteralNode>(member->key)->value == "char";
        }
        if (const auto index = NodeCast<IndexExpressionNode>(expression); index && NameOf(index->left)) {
            const auto size = LiteralList(*NameOf(index->left), path);
            const auto at = RangeOf(index->right, path);
            return size && at && at->integer && at->lo >= 1 && at->hi <= *size;
        }
        return false;
    }

    // every mention of `name` in `statements`, closures included, is compared by `==` or `~=`: `name[x]` with `indexed`,
    // `name` itself otherwise; besides that an indexed name may be measured, stored into, or searched by `table.find`
    static bool ComparedOnly(const std::vector<std::shared_ptr<Statement>> &statements, const std::string &name, const bool indexed) {
        boost::unordered_flat_set<const Expression *> allowed;
        const std::function<bool(const std::shared_ptr<Statement> &)> statementOk = [&](const std::shared_ptr<Statement> &statement) {
            if (const auto store = NodeCast<AssignmentStatementNode>(statement); store && indexed)
                if (const auto slot = NodeCast<IndexExpressionNode>(store->left); slot && Named(slot->left, name))
                    allowed.insert(slot.get());
            return !Declares(statement, name);
        };
        const auto compared = [&](const std::shared_ptr<Expression> &operand) {
            if (!indexed)
                return Named(operand, name);
            const auto slot = NodeCast<IndexExpressionNode>(operand);
            return slot && Named(slot->left, name);
        };
        std::function<bool(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &node) {
            if (!node || (!indexed && allowed.contains(node.get())))
                return true;
            if (Named(node, name))
                return false;
            if (const auto closure = NodeCast<FunctionDeclarationNode>(node))
                return !closure->lpFunctionBody || EveryExpression(closure->lpFunctionBody->body, visit, statementOk);
            if (const auto slot = NodeCast<IndexExpressionNode>(node); slot && Named(slot->left, name))
                return allowed.contains(slot.get()) && visit(slot->right);
            if (const auto length = NodeCast<UnaryExpressionNode>(node); length && length->op == "#" && Named(length->operand, name))
                return indexed;
            if (const auto binary = NodeCast<BinaryExpressionNode>(node); binary && binary->nodeKind == ASTNodeKind::BinaryExpression && (binary->op == "==" || binary->op == "~="))
                for (const auto &operand : {binary->left, binary->right})
                    if (compared(operand))
                        allowed.insert(operand.get());
            if (const auto call = NodeCast<CallExpressionNode>(node); call && call->arguments.size() >= 2) {
                const auto member = NodeCast<MemberExpressionNode>(call->callee);
                const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
                if (key && key->value == "find" && IsGlobal(member->table, "table")) {
                    const auto &subject = call->arguments[indexed ? 0 : 1];
                    if (Named(subject, name))
                        return std::ranges::all_of(call->arguments, [&](const auto &argument) { return argument == subject || visit(argument); });
                }
            }
            bool ok = true;
            ForEachSubExpression(node, [&](const std::shared_ptr<Expression> &child) { ok = ok && visit(child); });
            return ok;
        };
        return EveryExpression(statements, visit, statementOk);
    }

    // `L[e]`, with `e` within a local list `L` of table constructors whose entries only ever reach compares, through the
    // sequence `sequence` or a local of `L`'s block: no entry ever gains a metatable, so comparing one calls nothing
    bool SealedTable(const std::shared_ptr<Expression> &value, const Path &path, const std::string &sequence) const {
        const auto read = NodeCast<IndexExpressionNode>(value);
        const auto *list = read ? NameOf(read->left) : nullptr;
        const auto binding = list ? Resolve(*list, path) : std::nullopt;
        const auto table = binding && !binding->loop ? AsLiteral<TableLiteralNode>(binding->value) : nullptr;
        if (!table || table->expressions.empty() || !std::ranges::all_of(table->expressions, [](const auto &entry) { return AsLiteral<TableLiteralNode>(entry) != nullptr; }))
            return false;
        const auto at = RangeOf(read->right, path);
        if (!at || !at->integer || at->lo < 1 || at->hi > static_cast<double>(table->expressions.size()))
            return false;
        const auto reach = Reach(*list, binding->path);
        boost::unordered_flat_set<const Expression *> feeds;
        std::vector<std::string> holders;
        const auto entry = [&](const std::shared_ptr<Expression> &expression) {
            const auto slot = NodeCast<IndexExpressionNode>(expression);
            return slot && Named(slot->left, *list) && !DeclarationHoister::ExpressionMentions(slot->right, *list) ? slot : nullptr;
        };
        const std::function<bool(const std::shared_ptr<Statement> &)> statementOk = [&](const std::shared_ptr<Statement> &statement) {
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement); declaration && declaration->extraIdentifiers.empty())
                if (const auto slot = entry(declaration->value); slot && NameOf(declaration->identifier)) {
                    if (std::ranges::find(reach, statement) == reach.end())
                        return false;
                    feeds.insert(slot.get());
                    holders.push_back(*NameOf(declaration->identifier));
                }
            if (const auto store = NodeCast<AssignmentStatementNode>(statement); store && store->extraLeft.empty())
                if (const auto target = NodeCast<IndexExpressionNode>(store->left); target && Named(target->left, sequence))
                    if (const auto slot = entry(store->right))
                        feeds.insert(slot.get());
            return true;
        };
        std::function<bool(const std::shared_ptr<Expression> &)> visit = [&](const std::shared_ptr<Expression> &node) {
            if (!node)
                return true;
            if (Named(node, *list))
                return false;
            if (const auto closure = NodeCast<FunctionDeclarationNode>(node))
                return !closure->lpFunctionBody || EveryExpression(closure->lpFunctionBody->body, visit, statementOk);
            if (const auto slot = NodeCast<IndexExpressionNode>(node); slot && Named(slot->left, *list))
                return feeds.contains(slot.get()) && visit(slot->right);
            bool ok = true;
            ForEachSubExpression(node, [&](const std::shared_ptr<Expression> &child) { ok = ok && visit(child); });
            return ok;
        };
        if (!EveryExpression(reach, visit, statementOk))
            return false;
        for (const auto &holder : holders) {
            const auto declared = std::ranges::find_if(reach, [&](const auto &statement) { return Declares(statement, holder).has_value(); });
            std::vector<std::shared_ptr<Statement>> after;
            for (auto it = declared + 1; it != reach.end() && !Declares(*it, holder); ++it)
                after.push_back(*it);
            if (!ComparedOnly(after, holder, false))
                return false;
        }
        return true;
    }

    struct Sequence {
        Path where;
        size_t fill;
        double lo, hi;
    };

    // a local table built empty and filled once, `for k = 1, E do t[k] = v end` with v primitive or a sealed table, else only
    // read: it always holds exactly the values 1..#t
    std::optional<Sequence> SequenceOf(const std::string &name, const Path &path) const {
        const auto binding = Resolve(name, path);
        const auto table = binding && !binding->loop ? AsLiteral<TableLiteralNode>(binding->value) : nullptr;
        if (!table || !table->expressions.empty())
            return std::nullopt;
        const auto &[block, at] = binding->path.back();
        std::optional<Sequence> found;
        bool sealed = false;
        size_t end = at + 1;
        for (size_t index = at + 1; index < block->size(); end = ++index) {
            const auto &statement = (*block)[index];
            if (!statement)
                continue;
            if (Declares(statement, name))
                break;
            Path here(binding->path.begin(), binding->path.end() - 1);
            here.emplace_back(block, index);
            const auto loop = NodeCast<ForNumericNode>(statement);
            const auto *counter = loop ? NameOf(loop->loopVariable) : nullptr;
            const auto start = loop ? Literal(loop->startVariable) : std::nullopt;
            const auto step = loop && loop->increaseBy ? Literal(loop->increaseBy) : std::optional<double>{1};
            const auto store = loop && loop->lpLoopBody && loop->lpLoopBody->body.size() == 1 ? NodeCast<AssignmentStatementNode>(loop->lpLoopBody->body.front()) : nullptr;
            const auto slot = store && store->extraLeft.empty() ? NodeCast<IndexExpressionNode>(store->left) : nullptr;
            if (counter && start == 1 && step == 1 && slot && Named(slot->left, name) && Named(slot->right, *counter) && !found &&
                !DeclarationHoister::ExpressionMentions(store->right, name) && !DeclarationHoister::ExpressionMentions(loop->maxIncreased, name)) {
                auto body = here;
                body.emplace_back(&loop->lpLoopBody->body, 0);
                const auto count = RangeOf(loop->maxIncreased, here);
                sealed = !Primitive(store->right, body);
                if ((sealed && !SealedTable(store->right, body, name)) || !count || count->hi > kIndexLimit)
                    return std::nullopt;
                found = Sequence{binding->path, index, std::max(0.0, std::floor(count->lo)), std::max(0.0, std::floor(count->hi))};
                continue;
            }
            if (!OnlyRead({statement}, name))
                return std::nullopt;
        }
        if (found && sealed &&
            !ComparedOnly(std::vector(block->begin() + static_cast<std::ptrdiff_t>(found->fill) + 1, block->begin() + static_cast<std::ptrdiff_t>(end)), name, true))
            return std::nullopt;
        return found;
    }

    // what `expression` evaluates to where `path` ends
    std::optional<Range> RangeOf(const std::shared_ptr<Expression> &expression, const Path &path) const {
        if (!expression || m_depth > 64)
            return std::nullopt;
        ++m_depth;
        struct Leave {
            int &depth;
            ~Leave() { --depth; }
        } leave{m_depth};
        if (const auto literal = AsLiteral<NumberLiteralNode>(expression))
            return Checked(literal->value, literal->value, std::floor(literal->value) == literal->value);
        if (SelectCount(expression))
            return Range{0, kIndexLimit, true};
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            if (unary->op == "#" && NameOf(unary->operand)) {
                if (const auto length = m_lengths.find(*NameOf(unary->operand)); length != m_lengths.end())
                    return length->second;
                const auto sequence = SequenceOf(*NameOf(unary->operand), path);
                if (!sequence)
                    return std::nullopt;
                const auto level = sequence->where.size() - 1;
                const bool after = path.size() > level && path[level].first == sequence->where.back().first && path[level].second > sequence->fill;
                return Range{after ? sequence->lo : 0, sequence->hi, true};
            }
            const auto operand = unary->op == "-" ? RangeOf(unary->operand, path) : std::nullopt;
            return operand ? Checked(-operand->hi, -operand->lo, operand->integer) : std::nullopt;
        }
        if (const auto binary = NodeCast<BinaryExpressionNode>(expression); binary && binary->nodeKind == ASTNodeKind::BinaryExpression) {
            const auto left = RangeOf(binary->left, path), right = RangeOf(binary->right, path);
            if (!left || !right)
                return std::nullopt;
            const bool integer = left->integer && right->integer;
            if (binary->op == "+")
                return Checked(left->lo + right->lo, left->hi + right->hi, integer);
            if (binary->op == "-")
                return Checked(left->lo - right->hi, left->hi - right->lo, integer);
            if (binary->op == "*") {
                const double products[] = {left->lo * right->lo, left->lo * right->hi, left->hi * right->lo, left->hi * right->hi};
                return Checked(*std::ranges::min_element(products), *std::ranges::max_element(products), integer);
            }
            const bool bounded = Fission::IsFiniteDouble(left->lo) && Fission::IsFiniteDouble(left->hi);
            if (binary->op == "%" && integer && bounded && right->lo >= 1 && Fission::IsFiniteDouble(right->hi))
                return Range{0, right->hi - 1, true};
            if (binary->op == "//" && integer && bounded && right->lo == right->hi && right->lo >= 1)
                return Range{std::floor(left->lo / right->lo), std::floor(left->hi / right->lo), true};
            return std::nullopt;
        }
        if (const auto call = NodeCast<CallExpressionNode>(expression); call && m_assumed && Named(call->callee, m_assumed->first))
            return m_assumed->second;
        const auto *name = NameOf(expression);
        const auto binding = name ? Resolve(*name, path) : std::nullopt;
        if (!binding)
            return std::nullopt;
        if (binding->loop) {
            const auto &holder = (*binding->path.back().first)[binding->path.back().second];
            const auto loop = NodeCast<ForNumericNode>(holder);
            const auto step = loop && loop->increaseBy ? Literal(loop->increaseBy) : std::optional<double>{1};
            if (!loop || step != 1 || !loop->lpLoopBody ||
                AnyStatement(loop->lpLoopBody->body, [&](const std::shared_ptr<Statement> &inner) { return Stores(inner, *name, false) || ClosureMentions(inner, *name); }))
                return std::nullopt;
            const auto start = RangeOf(loop->startVariable, binding->path), limit = RangeOf(loop->maxIncreased, binding->path);
            if (!start)
                return std::nullopt;
            return Checked(start->lo, limit ? std::max(start->hi, limit->hi) : std::numeric_limits<double>::max(), start->integer);
        }
        if (!binding->value || !Steady(*name, binding->path))
            return std::nullopt;
        return RangeOf(binding->value, binding->path);
    }

    static std::shared_ptr<Expression> TableFind(std::vector<std::shared_ptr<Expression>> arguments) {
        auto table = Fission::MakeShared<Identifier>("table");
        table->bIsGlobal = true;
        const auto callee = Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<IdentifierExpressionNode>(table), "find");
        for (auto &argument : arguments)
            argument = CloneExpression(argument);
        return Fission::MakeShared<CallExpressionNode>(callee, std::move(arguments), std::vector<std::shared_ptr<Expression>>{}, false, true);
    }

    // `local function f(from) for i = from, #t do if t[i] == v then return i end end return d end` over a sequence t, with every
    // call passing an index of at least one, is `return table.find(t, v, from) or d`
    void FoldSearch(FunctionDeclarationNode &function, const std::string &name) {
        if (!m_tableFree || !function.lpFunctionBody || function.bIsVarArg)
            return;
        auto &body = function.lpFunctionBody->body;
        std::vector<std::shared_ptr<Statement>> code, comments;
        for (const auto &statement : body)
            (statement && statement->nodeKind == ASTNodeKind::Comment ? comments : code).push_back(statement);
        const auto loop = code.size() == 2 ? NodeCast<ForNumericNode>(code.front()) : nullptr;
        const auto done = code.size() == 2 ? NodeCast<ReturnStatementNode>(code.back()) : nullptr;
        if (!loop || !done || done->returnValues.size() != 1 || (loop->increaseBy && Literal(loop->increaseBy) != 1) || !loop->lpLoopBody || loop->lpLoopBody->body.size() != 1)
            return;
        const auto *counter = NameOf(loop->loopVariable);
        const auto length = NodeCast<UnaryExpressionNode>(loop->maxIncreased);
        const auto *table = length && length->op == "#" ? NameOf(length->operand) : nullptr;
        const auto test = NodeCast<IfStatementNode>(loop->lpLoopBody->body.front());
        const auto equal = test ? NodeCast<BinaryExpressionNode>(test->condition) : nullptr;
        if (!counter || !table || !equal || equal->nodeKind != ASTNodeKind::BinaryExpression || equal->op != "==" || !test->thenBranch ||
            test->thenBranch->body.size() != 1 || (test->elseBranch && !test->elseBranch->body.empty()))
            return;
        const auto found = NodeCast<ReturnStatementNode>(test->thenBranch->body.front());
        if (!found || found->returnValues.size() != 1 || !Named(found->returnValues.front(), *counter))
            return;
        auto element = equal->left, target = equal->right;
        if (!NodeCast<IndexExpressionNode>(element))
            std::swap(element, target);
        const auto slot = NodeCast<IndexExpressionNode>(element);
        const auto *parameter = function.argumentCount == 1 && function.argumentsNames.contains(0) && function.argumentsNames.at(0)
                                    ? NameOf(function.argumentsNames.at(0)->argumentName)
                                    : nullptr;
        const auto first = Literal(loop->startVariable);
        const bool fromParameter = parameter && Named(loop->startVariable, *parameter);
        if (!slot || !Named(slot->left, *table) || !Named(slot->right, *counter) || (!fromParameter && !(first && *first >= 1 && *first == std::floor(*first))))
            return;
        const bool constant = AsLiteral<NumberLiteralNode>(target) || AsLiteral<StringLiteralNode>(target) || AsLiteral<BooleanLiteralNode>(target);
        const auto *value = NameOf(target);
        if (!constant && !(value && *value != *counter && *value != *table && !(parameter && *value == *parameter)))
            return;
        const auto sequence = SequenceOf(*table, m_path);
        if (!sequence)
            return;
        if (fromParameter) {
            m_lengths[*table] = Range{0, sequence->hi, true};
            const auto fallback = RangeOf(done->returnValues.front(), {});
            m_lengths.erase(*table);
            if (!fallback || !fallback->integer)
                return;
            m_assumed = std::pair{name, Range{std::min(1.0, fallback->lo), std::max(sequence->hi, fallback->hi), true}};
            const bool sound = CallsPassIndices(name);
            m_assumed.reset();
            if (!sound)
                return;
        }
        std::vector<std::shared_ptr<Expression>> arguments{Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(*table)), target};
        if (fromParameter)
            arguments.push_back(loop->startVariable);
        else if (*first != 1)
            arguments.push_back(loop->startVariable);
        auto search = Fission::MakeShared<BinaryExpressionNode>("or", TableFind(std::move(arguments)), done->returnValues.front());
        comments.push_back(Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{search}));
        body = std::move(comments);
    }

    // every mention of the local function `name` after its declaration is a direct call whose first argument is an index
    bool CallsPassIndices(const std::string &name) const {
        const auto &[block, at] = m_path.back();
        bool ok = true;
        std::function<void(const std::vector<std::shared_ptr<Statement>> &, const Path &)> walk;
        std::function<void(const std::shared_ptr<Expression> &, const Path &)> expression = [&](const std::shared_ptr<Expression> &node, const Path &path) {
            if (!ok || !node)
                return;
            if (Named(node, name) || (NodeCast<FunctionDeclarationNode>(node) && DeclarationHoister::ExpressionMentions(node, name))) {
                ok = false;
                return;
            }
            if (const auto call = NodeCast<CallExpressionNode>(node); call && Named(call->callee, name)) {
                const auto index = call->arguments.empty() ? std::nullopt : RangeOf(call->arguments.front(), path);
                ok = index && index->integer && index->lo >= 1 && index->hi <= kIndexLimit;
                for (const auto &argument : call->arguments)
                    expression(argument, path);
                return;
            }
            ForEachSubExpression(node, [&](const std::shared_ptr<Expression> &child) { expression(child, path); });
        };
        walk = [&](const std::vector<std::shared_ptr<Statement>> &statements, const Path &outer) {
            for (size_t index = 0; index < statements.size() && ok; ++index) {
                const auto &statement = statements[index];
                if (!statement)
                    continue;
                auto path = outer;
                path.emplace_back(&statements, index);
                if (Stores(statement, name, false)) {
                    ok = false;
                    return;
                }
                ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { expression(slot, path); });
                if (const auto standalone = AsExpression(statement))
                    expression(standalone, path);
                ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { walk(nested, path); });
            }
        };
        const Path prefix(m_path.begin(), m_path.end() - 1);
        for (size_t index = at + 1; index < block->size() && ok; ++index) {
            const auto &statement = (*block)[index];
            if (!statement)
                continue;
            if (Declares(statement, name))
                break;
            auto path = prefix;
            path.emplace_back(block, index);
            if (Stores(statement, name, false))
                return false;
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { expression(slot, path); });
            if (const auto standalone = AsExpression(statement))
                expression(standalone, path);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { walk(nested, path); });
        }
        return ok;
    }

    void FoldAt(std::vector<std::shared_ptr<Statement>> &statements, const size_t index) {
        const auto declaration = NodeCast<VariableDeclarationNode>(statements[index]);
        if (!declaration || declaration->value || !declaration->extraIdentifiers.empty() || declaration->bExported || index + 1 >= statements.size())
            return;
        const auto *name = NameOf(declaration->identifier);
        const auto branch = NodeCast<IfStatementNode>(statements[index + 1]);
        if (!name || !branch)
            return;
        const auto pick = m_mathFree ? NodeCast<IfExpressionNode>(PickOf(*branch, *name)) : nullptr;
        if (!pick)
            return;
        m_here = m_path;
        m_here.emplace_back(&statements, index + 1);
        const auto folded = Fold(*pick);
        if (!folded)
            return;
        declaration->value = folded;
        statements.erase(statements.begin() + static_cast<std::ptrdiff_t>(index + 1));
    }

    void WalkExpression(const std::shared_ptr<Expression> &expression) {
        if (const auto closure = NodeCast<FunctionDeclarationNode>(expression); closure && closure->lpFunctionBody) {
            auto path = std::exchange(m_path, {});
            WalkBlock(closure->lpFunctionBody->body);
            m_path = std::move(path);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }

    // a loop whose variable holds a number on every pass: a numeric loop, or `ipairs` over a table of numbers, with the
    // variable never written in the body
    bool NumericLoop(const std::shared_ptr<Statement> &statement, const Path &path) const {
        const auto unwritten = [&](const std::shared_ptr<Expression> &variable, const std::shared_ptr<BlockStatementNode> &body) {
            const auto *name = NameOf(variable);
            return name && body && !AnyStatement(body->body, [&](const std::shared_ptr<Statement> &inner) {
                return Stores(inner, *name, false) || ClosureMentions(inner, *name);
            });
        };
        if (const auto numeric = NodeCast<ForNumericNode>(statement))
            return unwritten(numeric->loopVariable, numeric->lpLoopBody);
        const auto generic = NodeCast<ForGeneralNode>(statement);
        const auto call = generic && generic->loopVariables.size() == 2 && !generic->state && !generic->index ? NodeCast<CallExpressionNode>(generic->generator) : nullptr;
        if (!call || !IsGlobal(call->callee, "ipairs") || call->arguments.size() != 1 || !NameOf(call->arguments.front()) ||
            !unwritten(generic->loopVariables.back(), generic->body))
            return false;
        return NumericTable(*NameOf(call->arguments.front()), path);
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &statements) {
        for (size_t index = 0; index < statements.size(); ++index) {
            Fission::CheckDecompileDeadline();
            const auto statement = statements[index];
            if (!statement)
                continue;
            m_path.emplace_back(&statements, index);
            if (const auto function = NodeCast<FunctionDeclarationNode>(AsExpression(statement)); function && function->bIsLocalDeclaration)
                FoldSearch(*function, function->functionName);
            else if (const auto declaration = NodeCast<VariableDeclarationNode>(statement);
                     declaration && NameOf(declaration->identifier) && NodeCast<FunctionDeclarationNode>(declaration->value) && declaration->extraIdentifiers.empty())
                FoldSearch(*NodeCast<FunctionDeclarationNode>(declaration->value), *NameOf(declaration->identifier));
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { WalkExpression(slot); });
            if (const auto standalone = AsExpression(statement))
                WalkExpression(standalone);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { WalkBlock(nested); });
            m_path.pop_back();
            FoldAt(statements, index);
        }
    }

    Path m_path, m_here;
    bool m_mathFree = true, m_tableFree = true;
    // lengths taken as given while a closure's result is bounded, and the bound assumed for a local function's results
    std::unordered_map<std::string, Range> m_lengths;
    std::optional<std::pair<std::string, Range>> m_assumed;
    mutable int m_depth = 0;
};
