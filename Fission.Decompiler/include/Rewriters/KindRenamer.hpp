// Names a generated local after the kind of value it holds (boolean -> flag, number -> value, ...).
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class KindRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        auto map = ScopeAwareRenamer::Resolve(statements);
        std::vector<Root> roots;
        CollectRoots(map, statements, 0, WholeOf(map, 0), roots);
        // a function without an auto-named declaration never gains one: renames only replace auto names
        std::vector<char> plain(map.Functions().size()), settled(map.Functions().size());
        Sites sites;
        std::unordered_map<uint32_t, FunctionNames> functions;
        for (const auto &root : roots) {
            FunctionNames &names = functions[root.function];
            const Block &owner = BodyOf(map, statements, root.function);
            NameScope(map, *root.body, root.function, root.span, owner, names, sites);
            const auto [first, last] = NestedIn(map, root);
            for (uint32_t function = first; function < last; ++function) {
                if (settled[function]) {
                    function = map.Functions()[function].last;
                    continue;
                }
                const auto *node = map.Functions()[function].node;
                plain[function] = !node->lpFunctionBody || !NameScope(map, node->lpFunctionBody->body, function, WholeOf(map, function), owner, names, sites);
            }
            for (uint32_t function = last; function-- > first;) {
                bool below = plain[function] != 0;
                for (uint32_t inner = function + 1; below && inner <= map.Functions()[function].last; inner = map.Functions()[inner].last + 1)
                    below = settled[inner] != 0;
                settled[function] = below;
            }
        }
    }

  private:
    using Block = std::vector<std::shared_ptr<Statement>>;

    // a block and the function it is in; what follows an `until` belongs to the body before it
    struct Root {
        const Block *body;
        uint32_t function;
        Fission::ScopeMap::Span span;
    };

    static Fission::ScopeMap::Span WholeOf(const Fission::ScopeMap &map, uint32_t function) {
        return {map.Functions()[function].begin, map.Functions()[function].end};
    }

    static const Block &BodyOf(const Fission::ScopeMap &map, const Block &chunk, uint32_t function) {
        const auto *node = map.Functions()[function].node;
        return node ? node->lpFunctionBody->body : chunk;
    }

    // the functions inside a block, as a range of ids
    static std::pair<uint32_t, uint32_t> NestedIn(const Fission::ScopeMap &map, const Root &root) {
        const auto idAt = [&](uint32_t point) {
            return static_cast<uint32_t>(std::ranges::lower_bound(map.Functions(), point, {}, &Fission::ScopeMap::Function::begin) - map.Functions().begin());
        };
        return {idAt(root.span.begin + 1), idAt(root.span.end)};
    }

    // every block, an enclosing one before those in it
    static void CollectRoots(
        const Fission::ScopeMap &map, const Block &body, uint32_t function, const Fission::ScopeMap::Span &span, std::vector<Root> &roots
    ) {
        roots.push_back({&body, function, span});
        for (const auto &statement : body) {
            if (const auto expression = AsExpression(statement)) {
                CollectClosures(map, expression, roots);
                continue;
            }
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { CollectClosures(map, expression, roots); });
            ForEachChildBlock(statement, [&](const Block &inner) {
                if (const auto held = SpanOf(map, *statement, inner))
                    CollectRoots(map, inner, function, *held, roots);
            });
        }
    }

    static void CollectClosures(const Fission::ScopeMap &map, const std::shared_ptr<Expression> &expression, std::vector<Root> &roots) {
        if (const auto *closure = NodeAs<FunctionDeclarationNode>(expression)) {
            if (const auto id = map.FunctionOf(closure); id && closure->lpFunctionBody)
                CollectRoots(map, closure->lpFunctionBody->body, *id, WholeOf(map, *id), roots);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { CollectClosures(map, child, roots); });
    }

    // where the names of a block of `statement` are
    static std::optional<Fission::ScopeMap::Span> SpanOf(const Fission::ScopeMap &map, const Statement &statement, const Block &block) {
        std::optional<Fission::ScopeMap::Span> span;
        for (const auto &inner : block)
            if (const auto here = inner ? map.SpanOf(inner.get()) : std::nullopt)
                span = Fission::ScopeMap::Span{span ? span->begin : here->begin, here->end};
        if (span && statement.nodeKind == ASTNodeKind::RepeatStatement)
            if (const auto whole = map.SpanOf(&statement))
                span->end = whole->end;
        return span;
    }

    // Names found by kind, in the order the scope first mentions them.
    struct Kinds {
        std::vector<std::pair<std::string, std::string>> found;
        std::unordered_map<std::string, size_t> at;

        std::string &Of(const std::string &name) {
            const auto [entry, fresh] = at.try_emplace(name, found.size());
            if (fresh)
                found.emplace_back(name, "");
            return found[entry->second].second;
        }
        void Merge(const std::string &name, const std::string &kind) {
            std::string &stored = Of(name);
            stored = stored.empty() || stored == kind ? kind : "mixed";
        }
    };

    // per block, the statements below it that Collect reads (its own kinds, not a block), in walk order. Kept only while
    // a target was auto-named: renames turn auto names into leaves and never back, and Collect re-reads the names
    using Sites = boost::unordered_node_map<const Block *, std::vector<std::shared_ptr<Statement>>>;

    static bool IsSite(const std::shared_ptr<Statement> &statement) {
        switch (statement->nodeKind) {
        case ASTNodeKind::VariableDeclaration:
        case ASTNodeKind::AssignmentStatement:
        case ASTNodeKind::ExpressionStatement:
        case ASTNodeKind::CompoundAssignment:
            return true;
        default:
            return false;
        }
    }

    static bool NamesAuto(const std::shared_ptr<Statement> &statement) {
        Kinds kinds;
        Collect(statement, kinds);
        return !kinds.found.empty();
    }

    static const std::vector<std::shared_ptr<Statement>> &SitesOf(const Block &block, Sites &sites) {
        if (const auto found = sites.find(&block); found != sites.end())
            return found->second;
        std::vector<std::shared_ptr<Statement>> collected;
        for (const auto &statement : block) {
            if (!statement)
                continue;
            if (IsSite(statement)) {
                if (NamesAuto(statement))
                    collected.push_back(statement);
                continue;
            }
            ForEachChildBlock(statement, [&](const Block &inner) {
                const auto &below = SitesOf(inner, sites);
                collected.insert(collected.end(), below.begin(), below.end());
            });
        }
        return sites.emplace(&block, std::move(collected)).first->second;
    }

    // Names already present in a function body; sibling functions may reuse them. Shared by every block of the function, so a
    // nested block never takes a name an enclosing one binds: the name-keyed passes after this one would merge the two locals.
    // Collected on first need, only the leaf-shaped ones every lookup asks about.
    struct FunctionNames {
        boost::unordered_flat_set<std::string> occupied;
        bool occupiedReady = false;
        std::unordered_set<std::string> claimed;
        // occupied and claimed only grow, so a leaf's first free suffix never moves back
        std::unordered_map<std::string, size_t> firstFreeSuffix;
    };

    // Whether `scope`, a block or a whole function between two points, held any auto name to look at. `owner` is the body `names` is about.
    static bool NameScope(
        Fission::ScopeMap &map, const Block &scope, uint32_t function, const Fission::ScopeMap::Span &span, const Block &owner, FunctionNames &names,
        Sites &sites
    ) {
        Kinds kinds;
        for (const auto &statement : scope) {
            if (!statement || IsSite(statement)) {
                Collect(statement, kinds);
                continue;
            }
            ForEachChildBlock(statement, [&](const Block &inner) {
                for (const auto &site : SitesOf(inner, sites))
                    Collect(site, kinds);
            });
        }
        if (kinds.found.empty())
            return false;
        if (!names.occupiedReady) {
            LeafShaped shaped{names.occupied};
            for (const auto &statement : owner)
                ScopeAwareRenamer::CollectIdentifierNames(statement, shaped);
            names.occupiedReady = true;
        }
        ScopeAwareRenamer::Candidates candidates;
        for (const auto &[name, kind] : kinds.found) {
            const std::string leaf = LeafFor(kind);
            if (!names.occupied.contains(leaf) && names.claimed.insert(leaf).second) {
                candidates.emplace_back(name, leaf);
                continue;
            }
            auto &next = names.firstFreeSuffix.try_emplace(leaf, 2).first->second;
            for (; next < 1000; ++next) {
                std::string candidate = leaf + std::to_string(next);
                if (names.occupied.contains(candidate) || names.claimed.contains(candidate))
                    continue;
                names.claimed.insert(candidate);
                candidates.emplace_back(name, std::move(candidate));
                ++next;
                break;
            }
        }
        ScopeAwareRenamer::Name(
            map, function, span, candidates, false, [&](const std::string &name, uint32_t) { return names.occupied.contains(name); },
            [&](const std::string &name) { names.occupied.insert(name); }
        );
        return true;
    }

    // a leaf, or a leaf followed by digits: the only names `occupied` is asked about
    struct LeafShaped {
        boost::unordered_flat_set<std::string> &names;
        void insert(const std::string &name) {
            static const boost::unordered_flat_set<std::string> leaves = {LeafFor("boolean"), LeafFor("string"), LeafFor("table"), LeafFor("value")};
            size_t end = name.size();
            while (end > 0 && std::isdigit(static_cast<unsigned char>(name[end - 1])))
                --end;
            if (end != 0 && leaves.contains(end == name.size() ? name : name.substr(0, end)))
                names.insert(name);
        }
    };

    static bool IsAutoName(const std::string &name) { return ScopeAwareRenamer::IsCapturedPlaceholder(name) || ScopeAwareRenamer::IsRegisterName(name); }

    // one placeholder per kind, numbered past the first: a kind says nothing about what the value means
    static std::string LeafFor(const std::string &kind) {
        if (kind == "boolean")
            return "flag";
        if (kind == "string")
            return "text";
        if (kind == "table")
            return "data";
        return "value";
    }

    static std::string KindOf(const std::shared_ptr<Expression> &value) {
        if (!value)
            return {};
        switch (value->nodeKind) {
        case ASTNodeKind::LiteralValue:
            if (AsLiteral<BooleanLiteralNode>(value))
                return "boolean";
            if (AsLiteral<NumberLiteralNode>(value) || AsLiteral<IntegerLiteralNode>(value))
                return "number";
            if (AsLiteral<StringLiteralNode>(value))
                return "string";
            if (AsLiteral<TableLiteralNode>(value))
                return "table";
            return {};
        case ASTNodeKind::TableBinaryExpression:
            return "table";
        case ASTNodeKind::BinaryExpression: {
            const auto binary = std::static_pointer_cast<BinaryExpressionNode>(value);
            // both yield an operand: `and` its guarded right one, `or` either side
            if (binary->op == "and")
                return KindOf(binary->right);
            if (binary->op == "or") {
                const std::string left = KindOf(binary->left), right = KindOf(binary->right);
                if (left == right || right.empty() || right == "value")
                    return left;
                return left.empty() || left == "value" ? right : std::string{};
            }
            if (binary->op == "..")
                return "string";
            if (binary->op == "==" || binary->op == "~=" || binary->op == "<" || binary->op == ">" || binary->op == "<=" || binary->op == ">=")
                return "boolean";
            if (binary->op == "+" || binary->op == "-" || binary->op == "*" || binary->op == "/" || binary->op == "%" || binary->op == "^" ||
                binary->op == "//")
                return "number";
            return {};
        }
        case ASTNodeKind::UnaryExpression:
            return std::static_pointer_cast<UnaryExpressionNode>(value)->op == "not " ? "boolean" : "number";
        case ASTNodeKind::MemberExpression:
        case ASTNodeKind::IndexExpression:
            return "value";
        case ASTNodeKind::VarArgExpression:
            return "value";
        case ASTNodeKind::IfExpression: {
            const std::string thenKind = KindOf(std::static_pointer_cast<IfExpressionNode>(value)->thenExpr);
            return thenKind == KindOf(std::static_pointer_cast<IfExpressionNode>(value)->elseExpr) ? thenKind : std::string{};
        }
        case ASTNodeKind::CallExpression:
        case ASTNodeKind::MethodCallExpression: {
            const auto call = NodeCast<CallExpressionNode>(value);
            if (call) {
                if (const auto callee = NodeCast<IdentifierExpressionNode>(call->callee); callee && callee->identifier) {
                    const std::string &name = callee->identifier->name;
                    if (name == "tostring" || name == "type" || name == "typeof")
                        return "string";
                    if (name == "tonumber" || name == "rawlen")
                        return "number";
                    if (name == "table.clone" || name == "table.create")
                        return "table";
                    if (name == "pairs" || name == "ipairs" || name == "next")
                        return "table";
                }
            }
            const auto member = call ? NodeCast<MemberExpressionNode>(call->callee) : nullptr;
            const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
            if (key && (key->value == "format" || key->value == "sub" || key->value == "gsub" || key->value == "lower" || key->value == "upper" ||
                        key->value == "concat" || key->value == "rep"))
                return "string";
            if (key && (key->value == "floor" || key->value == "ceil" || key->value == "abs" || key->value == "min" || key->value == "max" ||
                        key->value == "sqrt" || key->value == "round" || key->value == "time" || key->value == "clock" || key->value == "len" ||
                        key->value == "find" || key->value == "match" || key->value == "byte"))
                return "number";
            if (key && (key->value == "clone" || key->value == "create" || key->value == "GetChildren" || key->value == "GetDescendants" ||
                        key->value == "FindFirstChild" || key->value == "WaitForChild" || key->value == "GetService"))
                return "table";
            if (key && (key->value == "IsA" || key->value == "IsDescendantOf" || key->value == "HasTag"))
                return "boolean";
            return "value";
        }
        default:
            return {};
        }
    }

    // the auto name `target` spells, or null
    static const std::string *AutoNameOf(const std::shared_ptr<Expression> &target) {
        const auto *identifier = NodeAs<IdentifierExpressionNode>(target);
        return identifier && identifier->identifier && IsAutoName(identifier->identifier->name) ? &identifier->identifier->name : nullptr;
    }

    static void Collect(const std::shared_ptr<Statement> &statement, Kinds &kinds) {
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            if (const std::string *name = AutoNameOf(declaration->identifier))
                kinds.Of(*name) = KindOf(declaration->value);
        } else if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement)) {
            if (const std::string *name = AutoNameOf(assignment->left))
                kinds.Merge(*name, KindOf(assignment->right));
        } else if (const auto *held = NodeAs<ExpressionStatementNode>(statement)) {
            const std::vector<std::shared_ptr<Expression>> *rets = nullptr;
            if (const auto *call = NodeAs<CallExpressionNode>(held->expression); call && call->bIsLocalDeclaration)
                rets = &call->rets;
            else if (const auto *method = NodeAs<NameCallExpressionNode>(held->expression); method && method->bIsLocalDeclaration)
                rets = &method->rets;
            for (size_t index = 0; rets && index < rets->size(); ++index)
                if (const std::string *name = AutoNameOf((*rets)[index]))
                    kinds.Merge(*name, index == 0 ? KindOf(held->expression) : "value");
        } else if (const auto *compound = NodeAs<CompoundBinaryExpressionNode>(statement)) {
            if (const std::string *name = AutoNameOf(compound->left))
                kinds.Merge(*name, compound->op == "..=" ? "string" : "number");
        } else {
            ForEachChildBlock(statement, [&](const Block &body) {
                for (const auto &child : body)
                    Collect(child, kinds);
            });
        }
    }
};
