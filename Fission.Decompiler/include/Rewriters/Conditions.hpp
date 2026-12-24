//
// Created by Dottik on 22/12/2026.
//

// Exact rewrites of tests and of the values `and`, `or` and `if` choose between.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "SourceGenerator/Generator.hpp"

#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace Fission::Conditions {

inline bool IsComparison(const std::string &op) { return op == "==" || op == "~=" || op == "<" || op == "<=" || op == ">" || op == ">="; }

inline std::shared_ptr<BinaryExpressionNode> AsLogical(const std::shared_ptr<Expression> &expression, const char *op) {
    auto binary = NodeCast<BinaryExpressionNode>(expression);
    return binary && binary->op == op ? binary : nullptr;
}

// The operand of a `not`; null for anything else.
inline std::shared_ptr<Expression> NotOperand(const std::shared_ptr<Expression> &expression) {
    const auto *unary = NodeAs<UnaryExpressionNode>(expression);
    return unary && unary->op == "not " ? unary->operand : nullptr;
}

// Whether the value is exactly true or false, whatever the operands hold.
inline bool IsBoolean(const std::shared_ptr<Expression> &expression) {
    if (AsLiteral<BooleanLiteralNode>(expression) || NotOperand(expression))
        return true;
    const auto *binary = NodeAs<BinaryExpressionNode>(expression);
    if (!binary)
        return false;
    if (binary->op == "and" || binary->op == "or")
        return IsBoolean(binary->left) && IsBoolean(binary->right);
    return IsComparison(binary->op);
}

// Whether the value is exactly true wherever it is truthy: `x and x > 1`.
inline bool IsTrueWhenTruthy(const std::shared_ptr<Expression> &expression) {
    if (const auto both = AsLogical(expression, "and"))
        return IsTrueWhenTruthy(both->right);
    if (const auto either = AsLogical(expression, "or"))
        return IsTrueWhenTruthy(either->left) && IsTrueWhenTruthy(either->right);
    return IsBoolean(expression);
}

// Whether the value is exactly false wherever it is falsy: `x or x > 1`.
inline bool IsFalseWhenFalsy(const std::shared_ptr<Expression> &expression) {
    if (const auto either = AsLogical(expression, "or"))
        return IsFalseWhenFalsy(either->right);
    if (const auto both = AsLogical(expression, "and"))
        return IsFalseWhenFalsy(both->left) && IsFalseWhenFalsy(both->right);
    return IsBoolean(expression);
}

// `made` tests what `test` did, on the same lines
inline std::shared_ptr<Expression> OnLinesOf(const std::shared_ptr<Expression> &test, const std::shared_ptr<Expression> &made) {
    if (made->linesBehind < 0)
        made->linesBehind = test->linesBehind;
    return made;
}

// The value of `not expression`.
inline std::shared_ptr<Expression> Negated(const std::shared_ptr<Expression> &expression) {
    if (const auto operand = NotOperand(expression); operand && IsBoolean(operand))
        return OnLinesOf(expression, operand);
    if (const auto literal = AsLiteral<BooleanLiteralNode>(expression))
        return OnLinesOf(expression, MakeShared<BooleanLiteralNode>(!literal->value));
    if (const auto *compare = NodeAs<BinaryExpressionNode>(expression); compare && (compare->op == "==" || compare->op == "~="))
        return OnLinesOf(expression, MakeShared<BinaryExpressionNode>(compare->op == "==" ? "~=" : "==", compare->left, compare->right));
    return OnLinesOf(expression, MakeShared<UnaryExpressionNode>("not ", expression));
}

// As Negated, for a place that only tests the value.
inline std::shared_ptr<Expression> Inverted(const std::shared_ptr<Expression> &condition) {
    const auto operand = NotOperand(condition);
    return operand ? OnLinesOf(condition, operand) : Negated(condition);
}

inline bool IsOrder(const std::string &op) { return op == "<" || op == "<=" || op == ">" || op == ">="; }

// Whether an order comparison sits in an and/or tree, where its negation is not exact.
inline bool HoldsOrder(const std::shared_ptr<Expression> &expression) {
    const auto *binary = NodeAs<BinaryExpressionNode>(expression);
    if (!binary)
        return false;
    if (binary->op == "and" || binary->op == "or")
        return HoldsOrder(binary->left) || HoldsOrder(binary->right);
    return IsOrder(binary->op);
}

inline void Terms(const std::shared_ptr<Expression> &expression, const char *op, std::vector<std::shared_ptr<Expression>> &terms) {
    if (const auto group = AsLogical(expression, op)) {
        Terms(group->left, op, terms);
        Terms(group->right, op, terms);
    } else {
        terms.push_back(expression);
    }
}

inline std::shared_ptr<Expression> Chain(const char *op, const std::vector<std::shared_ptr<Expression>> &terms) {
    auto chain = terms.front();
    for (size_t i = 1; i < terms.size(); ++i)
        chain = MakeShared<BinaryExpressionNode>(op, chain, terms[i]);
    return chain;
}

inline std::shared_ptr<Expression> NegatedGroup(const std::shared_ptr<Expression> &group);

// The truth of `not term`; only truth matters in a test.
inline std::shared_ptr<Expression> NegatedTerm(const std::shared_ptr<Expression> &term) {
    if (AsLogical(term, "and") || AsLogical(term, "or"))
        return NegatedGroup(term);
    return Inverted(term);
}

// `not (t1 and t2 ...)` as `not t1 or not t2 ...`, and `not (t1 or t2 ...)` as `not t1 and not t2 ...`.
inline std::shared_ptr<Expression> NegatedGroup(const std::shared_ptr<Expression> &group) {
    const bool conjunction = AsLogical(group, "and") != nullptr;
    std::vector<std::shared_ptr<Expression>> terms;
    Terms(group, conjunction ? "and" : "or", terms);
    for (auto &term : terms)
        term = NegatedTerm(term);
    return Chain(conjunction ? "or" : "and", terms);
}

// `not (a ~= 1 and b ~= 2)` as `a == 1 or b == 2`: null where a term is another comparison or, for a value, the `not`
// of what is no boolean, or where that would take more negations. `tested`: only the truth of the value matters.
inline std::shared_ptr<Expression> FlippedGroup(const std::shared_ptr<Expression> &expression, const bool tested) {
    const auto *negation = NodeAs<UnaryExpressionNode>(expression);
    const auto group = NotOperand(expression);
    if ((!AsLogical(group, "and") && !AsLogical(group, "or")) || negation->bComputed)
        return nullptr;
    size_t plain = 0, negated = 0;
    const auto count = [&](const auto &self, const std::shared_ptr<Expression> &term) -> bool {
        if (const auto operand = NotOperand(term))
            return ++negated, tested || IsBoolean(operand);
        const auto *binary = NodeAs<BinaryExpressionNode>(term);
        if (binary && (binary->op == "and" || binary->op == "or"))
            return self(self, binary->left) && self(self, binary->right);
        plain += !binary;
        return !binary || binary->op == "==" || binary->op == "~=";
    };
    return count(count, group) && plain <= negated + 1 ? NegatedGroup(group) : nullptr;
}

inline bool IsNotEqual(const std::shared_ptr<Expression> &term) {
    const auto *binary = NodeAs<BinaryExpressionNode>(term);
    return binary && binary->op == "~=";
}

inline bool IsOrderNegation(const std::shared_ptr<Expression> &term) {
    const auto *compare = NodeAs<BinaryExpressionNode>(NotOperand(term));
    return compare && IsOrder(compare->op);
}

// Or-terms with the `not` terms around the first `not (a < b)` as one `not (t1 and t2 ..)`; null if that is one term.
inline std::shared_ptr<Expression> SpelledOrderGroup(const std::vector<std::shared_ptr<Expression>> &terms) {
    size_t first = 0;
    while (first < terms.size() && !IsOrderNegation(terms[first]))
        ++first;
    if (first == terms.size())
        return nullptr;
    size_t begin = first;
    while (begin > 0 && NotOperand(terms[begin - 1]))
        --begin;
    size_t end = first + 1;
    while (end < terms.size() && (NotOperand(terms[end]) || IsNotEqual(terms[end])))
        ++end;
    if (end - begin < 2)
        return nullptr;
    std::vector<std::shared_ptr<Expression>> group;
    for (size_t i = begin; i < end; ++i)
        group.push_back(NegatedTerm(terms[i]));
    std::vector<std::shared_ptr<Expression>> spelled(terms.begin(), terms.begin() + static_cast<std::ptrdiff_t>(begin));
    spelled.push_back(MakeShared<UnaryExpressionNode>("not ", Chain("and", group)));
    spelled.insert(spelled.end(), terms.begin() + static_cast<std::ptrdiff_t>(end), terms.end());
    return Chain("or", spelled);
}

// Spells `not (and/or group)` in a test, and the same within its and/or terms, as the negated terms.
inline std::shared_ptr<Expression> SpelledTest(const std::shared_ptr<Expression> &test) {
    if (const auto operand = NotOperand(test); operand && (AsLogical(operand, "and") || AsLogical(operand, "or")) && !HoldsOrder(operand))
        return NegatedGroup(operand);
    // `not (a and not (b <= 0) and ..)` is `not a or b <= 0 or ..`
    if (const auto operand = NotOperand(test); AsLogical(operand, "and")) {
        std::vector<std::shared_ptr<Expression>> terms;
        Terms(operand, "and", terms);
        if (std::ranges::any_of(terms, IsOrderNegation)) {
            for (auto &term : terms)
                term = HoldsOrder(term) ? MakeShared<UnaryExpressionNode>("not ", term) : NegatedTerm(term);
            const auto grouped = SpelledOrderGroup(terms);
            return grouped ? grouped : Chain("or", terms);
        }
    }
    const auto *binary = NodeAs<BinaryExpressionNode>(test);
    if (!binary || (binary->op != "and" && binary->op != "or"))
        return test;
    if (binary->op == "or") {
        std::vector<std::shared_ptr<Expression>> terms;
        Terms(test, "or", terms);
        std::vector<std::shared_ptr<Expression>> spelled;
        bool changed = false;
        for (const auto &term : terms) {
            const auto once = SpelledTest(term);
            changed = changed || once != term;
            Terms(once, "or", spelled);
        }
        if (auto grouped = SpelledOrderGroup(spelled))
            return grouped;
        if (!changed)
            return test;
        return Chain("or", spelled);
    }
    const auto left = SpelledTest(binary->left);
    const auto right = SpelledTest(binary->right);
    if (left == binary->left && right == binary->right)
        return test;
    return MakeShared<BinaryExpressionNode>(binary->op, left, right);
}

inline std::string Rendered(const std::shared_ptr<Expression> &expression) {
    SourceGenerator generator;
    // the banner over a closure tells apart copies of one
    generator.bOmitInformationalComments = true;
    if (expression)
        expression->Accept(&generator);
    return generator.buffer.str();
}

// Whether both are the same node, the same name, or the same closure.
inline bool SameOperand(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) {
    if (a == b)
        return true;
    const auto *left = NodeAs<IdentifierExpressionNode>(a);
    const auto *right = NodeAs<IdentifierExpressionNode>(b);
    if (left || right)
        return left && right && left->identifier && right->identifier && left->identifier->name == right->identifier->name &&
               left->identifier->bIsGlobal == right->identifier->bIsGlobal;
    return NodeAs<FunctionDeclarationNode>(a) && NodeAs<FunctionDeclarationNode>(b) && Rendered(a) == Rendered(b);
}

// Whether two arms, only one of which ever runs, are copies of one expression.
inline bool SameArm(const std::shared_ptr<Expression> &a, const std::shared_ptr<Expression> &b) {
    return SameOperand(a, b) || (a && b && a->nodeKind == b->nodeKind && a->nodeKind != ASTNodeKind::IdentifierExpression && Rendered(a) == Rendered(b));
}

inline void OrTerms(const std::shared_ptr<Expression> &expression, std::vector<std::shared_ptr<Expression>> &terms) {
    if (const auto either = AsLogical(expression, "or")) {
        OrTerms(either->left, terms);
        OrTerms(either->right, terms);
    } else {
        terms.push_back(expression);
    }
}

inline std::shared_ptr<Expression> OrChain(const std::vector<std::shared_ptr<Expression>> &terms) {
    auto chain = terms.front();
    for (size_t i = 1; i < terms.size(); ++i)
        chain = MakeShared<BinaryExpressionNode>("or", chain, terms[i]);
    return chain;
}

// The `or` terms of `expression` ahead of a trailing run that spells `tail`, however either is nested.
inline std::optional<std::vector<std::shared_ptr<Expression>>>
TermsBeforeTail(const std::shared_ptr<Expression> &expression, const std::vector<std::shared_ptr<Expression>> &tail) {
    std::vector<std::shared_ptr<Expression>> terms;
    OrTerms(expression, terms);
    if (terms.size() <= tail.size())
        return std::nullopt;
    const size_t lead = terms.size() - tail.size();
    for (size_t i = 0; i < tail.size(); ++i)
        if (!SameArm(terms[lead + i], tail[i]))
            return std::nullopt;
    terms.resize(lead);
    return terms;
}

// `if c then x or y else y` is `c and x or y`, and `if c then y else x and y` is `(c or x) and y`; so with the arms swapped and
// `c` negated. No path reads an operand twice.
inline std::shared_ptr<Expression> Simplify(const std::shared_ptr<Expression> &expression) {
    const auto choice = NodeCast<IfExpressionNode>(expression);
    if (!choice)
        return expression;
    const auto thenExpr = Simplify(choice->thenExpr);
    const auto elseExpr = Simplify(choice->elseExpr);
    // a test storing its own outcome
    if (const auto yes = AsLiteral<BooleanLiteralNode>(thenExpr), no = AsLiteral<BooleanLiteralNode>(elseExpr);
        yes && no && yes->value != no->value && IsBoolean(choice->condition))
        return yes->value ? choice->condition : Negated(choice->condition);
    const auto merged = [](const bool negated, const std::shared_ptr<Expression> &condition, const std::shared_ptr<Expression> &yes,
                           const std::shared_ptr<Expression> &no) -> std::shared_ptr<Expression> {
        const auto test = [&] { return negated ? Negated(condition) : condition; };
        std::vector<std::shared_ptr<Expression>> tail;
        OrTerms(no, tail);
        if (const auto rest = TermsBeforeTail(yes, tail)) {
            tail.insert(tail.begin(), MakeShared<BinaryExpressionNode>("and", test(), OrChain(*rest)));
            return OrChain(tail);
        }
        if (const auto both = AsLogical(no, "and"); both && SameArm(both->right, yes))
            return MakeShared<BinaryExpressionNode>("and", MakeShared<BinaryExpressionNode>("or", test(), both->left), yes);
        return nullptr;
    };
    if (auto whole = merged(false, choice->condition, thenExpr, elseExpr))
        return whole;
    if (auto whole = merged(true, choice->condition, elseExpr, thenExpr))
        return whole;
    return MakeShared<IfExpressionNode>(choice->condition, thenExpr, elseExpr);
}

} // namespace Fission::Conditions
