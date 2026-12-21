//
// Created by Dottik on 14/12/2026.
//

// A numeric loop whose whole body runs only where a test of its index holds steps over just those indices, when the test
// picks an arithmetic progression of them: `if (#t - i) % 3 == 0`, `if i % 2 == 1`, `if i > 1 and i < #t`, `if (i - 1) % 4 == n % 4`.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FloatingPointClassify.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "Rewriters/LibraryIdiomFolder.hpp"
#include "SafetyGuard.hpp"

#include <cmath>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <vector>

class LoopStrideFolder : private LibraryIdiomFolder {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { WalkFunction(statements); }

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

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        if (!expression || expression->nodeKind != ASTNodeKind::IdentifierExpression)
            return nullptr;
        const auto &identifier = std::static_pointer_cast<IdentifierExpressionNode>(expression)->identifier;
        return identifier && !identifier->bIsGlobal ? &identifier->name : nullptr;
    }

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

    static const std::string *LengthOf(const Affine &value) {
        const auto length = NodeCast<UnaryExpressionNode>(value.length);
        return length ? NameOf(length->operand) : nullptr;
    }

    static bool Comparable(const Affine &lhs, const Affine &rhs) {
        const auto *left = LengthOf(lhs), *right = LengthOf(rhs);
        return (!lhs.length && !rhs.length) || (left && right && *left == *right);
    }

    struct Scope {
        std::vector<std::shared_ptr<Statement>> &body;
        struct Uses {
            int constructed = 0;
            bool exposed = false;
        };
        struct Index {
            boost::unordered_flat_map<std::string, Uses> names;
            bool everythingExposed = false;
        };
        std::optional<Index> index = std::nullopt;
    };

    static Scope::Index IndexUses(const std::vector<std::shared_ptr<Statement>> &scope) {
        Scope::Index out;
        const auto expose = [&](const std::shared_ptr<Expression> &node) {
            if (const auto *named = NameOf(node))
                out.names[*named].exposed = true;
        };
        const std::function<void(const std::shared_ptr<Expression> &)> expression = [&](const std::shared_ptr<Expression> &node) {
            if (!node)
                return;
            expose(node);
            if (const auto closure = NodeCast<FunctionDeclarationNode>(node)) {
                if (closure->lpFunctionBody)
                    for (const auto &statement : closure->lpFunctionBody->body) {
                        const auto mentioned = DeclarationHoister::MentionedNames(statement);
                        out.everythingExposed = out.everythingExposed || !mentioned;
                        if (mentioned)
                            for (const auto &name : *mentioned)
                                out.names[name].exposed = true;
                    }
                return;
            }
            if (const auto index = NodeCast<IndexExpressionNode>(node); index && NameOf(index->left)) {
                expression(index->right);
                return;
            }
            if (const auto member = NodeCast<MemberExpressionNode>(node); member && NameOf(member->table)) {
                if (const auto *key = NameOf(member->key); !key || *key != *NameOf(member->table))
                    expression(member->key);
                return;
            }
            if (const auto length = NodeCast<UnaryExpressionNode>(node); length && length->op == "#" && NameOf(length->operand))
                return;
            ForEachSubExpression(node, expression);
        };
        const std::function<void(const std::vector<std::shared_ptr<Statement>> &)> block = [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &statement : body) {
                if (!statement)
                    return;
                if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                    if (AsLiteral<TableLiteralNode>(declaration->value) && NameOf(declaration->identifier))
                        ++out.names[*NameOf(declaration->identifier)].constructed;
                    else
                        expose(declaration->identifier);
                    std::ranges::for_each(declaration->extraIdentifiers, expose);
                    expression(declaration->value);
                    std::ranges::for_each(declaration->extraValues, expression);
                    continue;
                }
                if (const auto generic = NodeCast<ForGeneralNode>(statement))
                    std::ranges::for_each(generic->loopVariables, expose);
                if (const auto numeric = NodeCast<ForNumericNode>(statement))
                    expose(numeric->loopVariable);
                ForEachStatementExpression(statement, expression);
                if (const auto standalone = AsExpression(statement))
                    expression(standalone);
                ForEachChildBlock(statement, block);
            }
        };
        block(scope);
        return out;
    }

    // a local only ever indexed or measured, declared once from a constructor and held by no closure: it has no metatable,
    // and nothing but a store into it can change its length. Folding a loop removes uses and adds none, so the index stays sound.
    bool Sealed(const std::string &name) const {
        if (!m_scope->index)
            m_scope->index = IndexUses(m_scope->body);
        if (m_scope->index->everythingExposed)
            return false;
        const auto uses = m_scope->index->names.find(name);
        return uses != m_scope->index->names.end() && !uses->second.exposed && uses->second.constructed == 1;
    }

    // `statement` stores into `name` itself, or into one of its fields
    static bool Writes(const std::shared_ptr<Statement> &statement, const std::string &name, const bool field) {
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
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                found = found || Writes(inner, name, field);
        });
        return found;
    }

    std::optional<Affine> ParseAffine(const std::shared_ptr<Expression> &expression) const {
        if (const auto value = Integer(expression))
            return Affine{nullptr, *value};
        if (const auto length = NodeCast<UnaryExpressionNode>(expression); length && length->op == "#" && NameOf(length->operand)) {
            if (!Sealed(*NameOf(length->operand)))
                return std::nullopt;
            return Affine{expression, 0};
        }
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
    bool Parse(const std::shared_ptr<Expression> &condition, const std::string &index, const bool negated, std::vector<Constraint> &out) const {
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
                return Integer(side) || (modulo && NameOf(modulo->left) && !DeclarationHoister::Mentions(modulo->left, index));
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
            const auto *named = NameOf(modulo->left);
            const auto term = NodeCast<BinaryExpressionNode>(modulo->left);
            if (named && *named == index) {
                out.push_back(congruence);
                return true;
            }
            if (!term || term->nodeKind != ASTNodeKind::BinaryExpression || (term->op != "+" && term->op != "-"))
                return false;
            const auto *lhs = NameOf(term->left), *rhs = NameOf(term->right);
            if (lhs && *lhs == index) {
                const auto offset = Integer(term->right);
                if (!offset)
                    return false;
                congruence.term = Affine{nullptr, term->op == "+" ? *offset : -*offset};
            } else if (rhs && *rhs == index) {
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
        if (const auto *named = NameOf(right); named && *named == index) {
            std::swap(left, right);
            op = op == "<" ? ">" : op == "<=" ? ">=" : op == ">" ? "<" : "<=";
        }
        const auto *named = NameOf(left);
        const auto bound = ParseAffine(right);
        if (!named || *named != index || !bound)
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
        const auto *index = NameOf(loop.loopVariable);
        auto &body = loop.lpLoopBody->body;
        const auto stepValue = loop.increaseBy ? Integer(loop.increaseBy) : std::optional<double>{1};
        if (!index || !stepValue || std::fabs(*stepValue) != 1 || body.empty())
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
        if (kept.empty() || !Parse(guard->condition, *index, skips, constraints) || constraints.empty())
            return;
        const auto steady = [&](const Affine &value) {
            const auto *table = LengthOf(value);
            return !table || std::ranges::none_of(kept, [&](const std::shared_ptr<Statement> &statement) { return Writes(statement, *table, true); });
        };
        if (std::ranges::any_of(kept, [&](const std::shared_ptr<Statement> &statement) { return Writes(statement, *index, false); }) || !steady(*start) ||
            !steady(*limit) || !std::ranges::all_of(constraints, [&](const Constraint &constraint) { return steady(constraint.term); }))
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
                if (step != 1 || congruence.sign != 1 || start->length || congruence.term.length || !range || !range->integer)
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
            const auto modulo = [](double value, double modulus) { return value - std::floor(value / modulus) * modulus; };
            int first = -1;
            for (int skip = 0; skip < static_cast<int>(congruence.modulus) && first < 0; ++skip)
                if (modulo(base + congruence.sign * skip * step, congruence.modulus) == congruence.residue)
                    first = skip;
            if (first < 0)
                return;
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
            WalkFunction(closure->lpFunctionBody->body);
            m_path = std::move(path);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }

    void WalkFunction(std::vector<std::shared_ptr<Statement>> &body) {
        Scope scope{body};
        auto *outer = std::exchange(m_scope, &scope);
        WalkBlock(body);
        m_scope = outer;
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

    Scope *m_scope = nullptr;
};
