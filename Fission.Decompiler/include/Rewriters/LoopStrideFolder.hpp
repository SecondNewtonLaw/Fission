//
// Created by Dottik on 14/12/2026.
//

// A numeric loop whose whole body runs only where a test of its index holds steps over just those indices, when the test
// picks an arithmetic progression of them: `if (#t - i) % 3 == 0`, `if i % 2 == 1`, `if i > 1 and i < #t`, `if (i - 1) % 4 == n % 4`.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/LibraryIdiomFolder.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

class LoopStrideFolder : private LibraryIdiomFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        const Fission::ScopeMap map{statements};
        m_map = &map;
        CheckLibraries(map);
        WalkBlock(statements);
        m_map = nullptr;
    }

  private:
    // `#t + offset` over a sealed local table t, or the integer `offset` when there is no length
    struct Affine {
        std::shared_ptr<Expression> length;
        double offset = 0;
    };
    // `sign * i + term` equals `residue` modulo `modulus`, or `i` is at least (lower) or at most (upper) `term`
    struct Constraint {
        enum class Kind { Congruent, Lower, Upper } kind;
        int sign = 1;
        Affine term;
        double modulus = 0, residue = 0;
        // the residue is `value % modulus` of an integer read before the loop, rather than `residue`
        std::shared_ptr<Expression> value = nullptr;
    };

    static std::optional<double> Integer(const std::shared_ptr<Expression> &expression) {
        if (const auto negated = NodeCast<UnaryExpressionNode>(expression); negated && negated->op == "-") {
            const auto value = Integer(negated->operand);
            return value ? std::optional{-*value} : std::nullopt;
        }
        const auto literal = AsLiteral<NumberLiteralNode>(expression);
        if (!literal || !Fission::IsFiniteDouble(literal->value) || std::floor(literal->value) != literal->value || std::fabs(literal->value) > 1e9)
            return std::nullopt;
        return literal->value;
    }

    // the table whose length the value counts from; kNone for a plain number
    [[nodiscard]] uint32_t MeasuredBy(const Affine &value) const {
        const auto *length = NodeAs<UnaryExpressionNode>(value.length);
        return length ? m_map->Of(length->operand) : Fission::ScopeMap::kNone;
    }

    [[nodiscard]] bool Comparable(const Affine &lhs, const Affine &rhs) const { return MeasuredBy(lhs) == MeasuredBy(rhs); }

    // a local only ever indexed or measured, declared from a constructor and held by no closure: it has no metatable, and nothing
    // but a store into it can change its length
    [[nodiscard]] bool Sealed(const uint32_t table) const {
        if (table == Fission::ScopeMap::kNone)
            return false;
        const auto &variable = m_map->Bindings()[table];
        return AsLiteral<TableLiteralNode>(variable.value) && variable.writes == 0 && !variable.escapes && m_map->IsPrivate(table);
    }

    std::optional<Affine> ParseAffine(const std::shared_ptr<Expression> &expression) const {
        if (const auto value = Integer(expression))
            return Affine{nullptr, *value};
        if (const auto *length = NodeAs<UnaryExpressionNode>(expression); length && length->op == "#")
            return Sealed(m_map->Of(length->operand)) ? std::optional{Affine{expression, 0}} : std::nullopt;
        const auto binary = NodeCast<BinaryExpressionNode>(expression);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression || (binary->op != "+" && binary->op != "-"))
            return std::nullopt;
        const auto base = ParseAffine(binary->left);
        const auto step = Integer(binary->right);
        if (!base || !step)
            return std::nullopt;
        return Affine{base->length, base->offset + (binary->op == "+" ? *step : -*step)};
    }

    // the constraints `condition` puts on `index`, negated for a guard that skips the body; false when it says anything else
    bool Parse(const std::shared_ptr<Expression> &condition, const uint32_t index, const bool negated, std::vector<Constraint> &out) const {
        if (const auto inverted = NodeCast<UnaryExpressionNode>(condition); inverted && inverted->op == "not ")
            return Parse(inverted->operand, index, !negated, out);
        const auto binary = NodeCast<BinaryExpressionNode>(condition);
        if (!binary || binary->nodeKind != ASTNodeKind::BinaryExpression)
            return false;
        if (binary->op == (negated ? "or" : "and"))
            return Parse(binary->left, index, negated, out) && Parse(binary->right, index, negated, out);
        std::string op = binary->op;
        if (negated) {
            static const std::vector<std::pair<std::string, std::string>> flipped{{"<", ">="}, {"<=", ">"}, {">", "<="}, {">=", "<"}, {"==", "~="}, {"~=", "=="}};
            const auto found = std::ranges::find(flipped, op, &std::pair<std::string, std::string>::first);
            if (found == flipped.end())
                return false;
            op = found->second;
        }
        auto left = binary->left, right = binary->right;
        if (op == "==") {
            const auto remainder = [&](const std::shared_ptr<Expression> &side) -> std::shared_ptr<BinaryExpressionNode> {
                const auto modulo = NodeCast<BinaryExpressionNode>(side);
                return modulo && modulo->nodeKind == ASTNodeKind::BinaryExpression && modulo->op == "%" && Integer(modulo->right) ? modulo : nullptr;
            };
            const auto fixed = [&](const std::shared_ptr<Expression> &side) {
                const auto modulo = remainder(side);
                const uint32_t value = modulo ? m_map->Of(modulo->left) : Fission::ScopeMap::kNone;
                return Integer(side) || (value != Fission::ScopeMap::kNone && value != index);
            };
            if (!fixed(right))
                std::swap(left, right);
            const auto modulo = remainder(left);
            const auto modulus = modulo ? Integer(modulo->right) : std::nullopt;
            const auto read = Integer(right) ? nullptr : remainder(right);
            const auto residue = read ? std::optional{0.0} : Integer(right);
            if (!residue || !modulus || *modulus < 1 || *residue < 0 || *residue >= *modulus || (read && (!fixed(right) || Integer(read->right) != modulus)))
                return false;
            Constraint congruence{Constraint::Kind::Congruent, 1, Affine{}, *modulus, *residue, read ? read->left : nullptr};
            const auto term = NodeCast<BinaryExpressionNode>(modulo->left);
            if (m_map->Of(modulo->left) == index) {
                out.push_back(congruence);
                return true;
            }
            if (!term || term->nodeKind != ASTNodeKind::BinaryExpression || (term->op != "+" && term->op != "-"))
                return false;
            if (m_map->Of(term->left) == index) {
                const auto offset = Integer(term->right);
                if (!offset)
                    return false;
                congruence.term = Affine{nullptr, term->op == "+" ? *offset : -*offset};
            } else if (m_map->Of(term->right) == index) {
                const auto offset = ParseAffine(term->left);
                if (!offset)
                    return false;
                congruence.sign = term->op == "+" ? 1 : -1;
                congruence.term = *offset;
            } else
                return false;
            out.push_back(congruence);
            return true;
        }
        if (op != "<" && op != "<=" && op != ">" && op != ">=")
            return false;
        if (m_map->Of(right) == index) {
            std::swap(left, right);
            op = op == "<" ? ">" : op == "<=" ? ">=" : op == ">" ? "<" : "<=";
        }
        const auto bound = ParseAffine(right);
        if (m_map->Of(left) != index || !bound)
            return false;
        Constraint constraint{op == ">" || op == ">=" ? Constraint::Kind::Lower : Constraint::Kind::Upper, 1, *bound};
        if (op == ">")
            constraint.term.offset += 1;
        else if (op == "<")
            constraint.term.offset -= 1;
        out.push_back(constraint);
        return true;
    }

    static std::shared_ptr<Expression> Render(const Affine &value) {
        if (!value.length)
            return Fission::MakeShared<NumberLiteralNode>(value.offset);
        auto length = CloneExpression(value.length);
        if (value.offset == 0)
            return length;
        return Fission::MakeShared<BinaryExpressionNode>(value.offset > 0 ? "+" : "-", length, Fission::MakeShared<NumberLiteralNode>(std::fabs(value.offset)));
    }

    void Fold(ForNumericNode &loop, const Path &path) const {
        const uint32_t index = m_map->Of(loop.loopVariable);
        const auto span = m_map->SpanOf(&loop);
        auto &body = loop.lpLoopBody->body;
        const auto stepValue = loop.increaseBy ? Integer(loop.increaseBy) : std::optional<double>{1};
        if (index == Fission::ScopeMap::kNone || !m_map->IsConstant(index) || !span || !stepValue || std::fabs(*stepValue) != 1 || body.empty())
            return;
        const int step = static_cast<int>(*stepValue);
        // `if c then B end`, or `if c then continue end; B`
        const auto guard = NodeCast<IfStatementNode>(body.front());
        if (!guard || !guard->thenBranch || (guard->elseBranch && !guard->elseBranch->body.empty()))
            return;
        const bool skips = body.size() > 1 && guard->thenBranch->body.size() == 1 && NodeCast<ContinueStatementNode>(guard->thenBranch->body.front());
        if (!skips && body.size() != 1)
            return;
        auto start = ParseAffine(loop.startVariable), limit = ParseAffine(loop.maxIncreased);
        if (!start || !limit)
            return;
        std::vector<std::shared_ptr<Statement>> kept = skips ? std::vector(body.begin() + 1, body.end()) : guard->thenBranch->body;
        std::vector<Constraint> constraints;
        if (kept.empty() || !Parse(guard->condition, index, skips, constraints) || constraints.empty())
            return;
        const auto steady = [&](const Affine &value) {
            bool stored = false;
            if (const uint32_t table = MeasuredBy(value); table != Fission::ScopeMap::kNone)
                m_map->ForEachIn(table, *span, [&](const Fission::ScopeMap::Occurrence &use) { stored |= use.use == Fission::ScopeMap::Use::FieldWrite; });
            return !stored;
        };
        if (!steady(*start) || !steady(*limit) || !std::ranges::all_of(constraints, [&](const Constraint &constraint) { return steady(constraint.term); }))
            return;
        const auto congruent = std::ranges::count_if(constraints, [](const Constraint &constraint) { return constraint.kind == Constraint::Kind::Congruent; });
        int stride = step;
        if (congruent) {
            if (congruent != 1 || constraints.size() != 1)
                return;
            const auto &congruence = constraints.front();
            if (congruence.value) {
                // ascending from s, the first index with `i + c` on `v % m` is `(v - c - s) % m + s`
                const auto range = RangeOf(congruence.value, path);
                if (step != 1 || congruence.sign != 1 || start->length || congruence.term.length || !range || !range->integer || range->lo < -kExact / 2 ||
                    range->hi > kExact / 2)
                    return;
                const double shift = -congruence.term.offset - start->offset;
                const double wrapped = shift - std::floor(shift / congruence.modulus) * congruence.modulus;
                auto value = CloneExpression(congruence.value);
                if (wrapped != 0)
                    value = Fission::MakeShared<BinaryExpressionNode>("+", value, Fission::MakeShared<NumberLiteralNode>(wrapped));
                std::shared_ptr<Expression> first =
                    Fission::MakeShared<BinaryExpressionNode>("%", value, Fission::MakeShared<NumberLiteralNode>(congruence.modulus));
                if (start->offset != 0)
                    first = Fission::MakeShared<BinaryExpressionNode>(start->offset > 0 ? "+" : "-", first, Fission::MakeShared<NumberLiteralNode>(std::fabs(start->offset)));
                loop.startVariable = first;
                loop.maxIncreased = Render(*limit);
                loop.increaseBy = Fission::MakeShared<NumberLiteralNode>(congruence.modulus);
                body = std::move(kept);
                return;
            }
            // the progression starts at the first index whose term already sits on the residue
            if (!(congruence.sign == 1 ? !start->length && !congruence.term.length : Comparable(*start, congruence.term)))
                return;
            const double base = congruence.term.offset + congruence.sign * start->offset;
            const double distance = (congruence.residue - base) * congruence.sign * step;
            const double first = distance - std::floor(distance / congruence.modulus) * congruence.modulus;
            start->offset += first * step;
            stride = step * static_cast<int>(congruence.modulus);
        } else {
            for (const auto &constraint : constraints) {
                // a lower bound moves the first index of an ascending loop, and the last of a descending one
                auto &edge = (constraint.kind == Constraint::Kind::Lower) == (step > 0) ? *start : *limit;
                if (!Comparable(edge, constraint.term))
                    return;
                edge.offset = constraint.kind == Constraint::Kind::Lower ? std::max(edge.offset, constraint.term.offset)
                                                                         : std::min(edge.offset, constraint.term.offset);
            }
        }
        loop.startVariable = Render(*start);
        loop.maxIncreased = Render(*limit);
        if (stride != step || loop.increaseBy)
            loop.increaseBy = Fission::MakeShared<NumberLiteralNode>(static_cast<double>(stride));
        body = std::move(kept);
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

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &statements) {
        for (size_t index = 0; index < statements.size(); ++index) {
            Fission::CheckDecompileDeadline();
            const auto &statement = statements[index];
            if (!statement)
                continue;
            m_path.emplace_back(&statements, index);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &slot) { WalkExpression(slot); });
            if (const auto standalone = AsExpression(statement))
                WalkExpression(standalone);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &nested) { WalkBlock(nested); });
            if (const auto loop = NodeCast<ForNumericNode>(statement); loop && loop->lpLoopBody)
                Fold(*loop, m_path);
            m_path.pop_back();
        }
    }

    const Fission::ScopeMap *m_map = nullptr;
};
