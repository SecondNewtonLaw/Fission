// Names a generated local after the kind of value it holds (boolean -> flag, number -> value, ...).
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <cctype>
#include <functional>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class KindRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        std::vector<std::pair<std::vector<std::shared_ptr<Statement>> *, const Block *>> roots;
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> seen;
        CollectScopes(statements, &statements, roots, seen);
        // a scope without an auto-named declaration never gains one: renames only replace auto names
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> withoutKinds;
        ScopeAwareRenamer::ScopeMemo memo{[&](const std::vector<std::shared_ptr<Statement>> &scope) { return withoutKinds.contains(&scope); }, {}, {}};
        Sites sites;
        std::unordered_map<const Block *, FunctionNames> functions;
        for (auto [body, function] : roots) {
            // an `until` condition sees the repeat body's locals, so it renames with them
            const auto condition = m_repeatConditions.find(body);
            if (condition != m_repeatConditions.end())
                body->push_back(Fission::MakeShared<ExpressionStatementNode>(condition->second));
            RunRoot(*body, *function, functions[function], memo, withoutKinds, sites);
            if (condition != m_repeatConditions.end())
                body->pop_back();
        }
    }

  private:
    std::unordered_map<const std::vector<std::shared_ptr<Statement>> *, std::shared_ptr<Expression>> m_repeatConditions;

    using Block = std::vector<std::shared_ptr<Statement>>;

    void CollectScopes(
        const Block &statements, const Block *function, std::vector<std::pair<Block *, const Block *>> &roots,
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> &seen
    ) {
        if (!seen.insert(&statements).second)
            return;
        roots.emplace_back(const_cast<Block *>(&statements), function);

        std::function<void(const std::shared_ptr<Expression> &)> collectExpression;
        collectExpression = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression)
                return;
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
                if (function->lpFunctionBody)
                    CollectScopes(function->lpFunctionBody->body, &function->lpFunctionBody->body, roots, seen);
                return;
            }
            ForEachSubExpression(expression, collectExpression);
        };

        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->lpFunctionBody)
                    CollectScopes(function->lpFunctionBody->body, &function->lpFunctionBody->body, roots, seen);
                continue;
            }
            if (statement->nodeKind == ASTNodeKind::RepeatStatement)
                if (const auto repeat = std::static_pointer_cast<RepeatStatementNode>(statement); repeat->body && repeat->condition)
                    m_repeatConditions.emplace(&repeat->body->body, repeat->condition);
            ForEachStatementExpression(statement, collectExpression);
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { CollectScopes(body, function, roots, seen); });
        }
    }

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
        std::unordered_map<std::string, std::string> kinds;
        std::unordered_map<std::string, int> sources;
        Collect(statement, kinds, sources);
        return !sources.empty();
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
    // Collected on first need, only the leaf-shaped ones every lookup asks about. The renamer's own used-name set is this one:
    // it would be collected at the same tree state, and every name it claims later is claimed here first.
    struct FunctionNames {
        boost::unordered_flat_set<std::string> occupied;
        bool occupiedReady = false;
        std::unordered_set<std::string> claimed;
        // occupied and claimed only grow, so a leaf's first free suffix never moves back
        std::unordered_map<std::string, size_t> firstFreeSuffix;
    };

    static void RunRoot(
        std::vector<std::shared_ptr<Statement>> &body, const Block &function, FunctionNames &names, ScopeAwareRenamer::ScopeMemo &memo,
        std::unordered_set<const std::vector<std::shared_ptr<Statement>> *> &withoutKinds, Sites &sites
    ) {
        auto &occupied = names.occupied;
        auto &occupiedReady = names.occupiedReady;
        auto &claimed = names.claimed;
        auto &firstFreeSuffix = names.firstFreeSuffix;
        ScopeAwareRenamer::Run(body, [&](const std::vector<std::shared_ptr<Statement>> &scope) {
            std::unordered_map<std::string, std::string> kinds;
            std::unordered_map<std::string, int> sources;
            for (const auto &statement : scope) {
                if (!statement || IsSite(statement)) {
                    Collect(statement, kinds, sources);
                    continue;
                }
                ForEachChildBlock(statement, [&](const Block &inner) {
                    for (const auto &site : SitesOf(inner, sites))
                        Collect(site, kinds, sources);
                });
            }
            if (kinds.empty())
                withoutKinds.insert(&scope);
            std::vector<std::pair<std::string, std::string>> candidates;
            if (!kinds.empty() && !occupiedReady) {
                LeafShaped shaped{occupied};
                for (const auto &statement : function)
                    ScopeAwareRenamer::CollectIdentifierNames(statement, shaped);
                occupiedReady = true;
            }
            for (const auto &[name, kind] : kinds) {
                const std::vector<std::string> leaves = LeavesFor(kind == "mixed" ? "value" : kind);
                bool chosen = false;
                for (const std::string &leaf : leaves) {
                    if (occupied.contains(leaf) || claimed.contains(leaf))
                        continue;
                    claimed.insert(leaf);
                    candidates.emplace_back(name, leaf);
                    chosen = true;
                    break;
                }
                if (chosen || leaves.empty())
                    continue;
                auto &next = firstFreeSuffix.try_emplace(leaves.front(), 2).first->second;
                for (; next < 1000; ++next) {
                    std::string candidate = leaves.front() + std::to_string(next);
                    if (occupied.contains(candidate) || claimed.contains(candidate))
                        continue;
                    claimed.insert(candidate);
                    candidates.emplace_back(name, std::move(candidate));
                    ++next;
                    break;
                }
            }
            return candidates;
        }, false, nullptr, &memo, &occupied, &occupiedReady);
    }

    // a leaf, or a leaf followed by digits: the only names `occupied` is asked about
    struct LeafShaped {
        boost::unordered_flat_set<std::string> &names;
        void insert(const std::string &name) {
            static const boost::unordered_flat_set<std::string> leaves = [] {
                boost::unordered_flat_set<std::string> all;
                for (const char *kind : {"boolean", "number", "string", "table", "value"})
                    for (auto &leaf : LeavesFor(kind))
                        all.insert(std::move(leaf));
                return all;
            }();
            size_t end = name.size();
            while (end > 0 && std::isdigit(static_cast<unsigned char>(name[end - 1])))
                --end;
            if (end != 0 && leaves.contains(end == name.size() ? name : name.substr(0, end)))
                names.insert(name);
        }
    };

  private:
    static bool IsAutoName(const std::string &name) {
        if (name.size() > 8 && name.rfind("captured", 0) == 0 && std::isdigit(static_cast<unsigned char>(name[8])))
            return true;
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        for (size_t index = 1; index < name.size(); ++index)
            if (name[index] != '_' && !std::isdigit(static_cast<unsigned char>(name[index])))
                return false;
        return true;
    }

    static std::vector<std::string> LeavesFor(const std::string &kind) {
        std::vector<std::string> leaves;
        if (kind == "boolean")
            leaves = {"flag", "enabled", "condition", "active", "state", "ready", "valid", "ok", "success", "result"};
        else if (kind == "number")
            leaves = {"value", "amount", "count", "size", "index", "total", "number", "length", "position", "offset", "width", "height"};
        else if (kind == "string")
            leaves = {"text", "message", "format", "output", "string", "value", "label", "line"};
        else if (kind == "table")
            leaves = {"data", "object", "source", "target", "items", "list", "map", "set", "args", "props", "options", "config"};
        for (const std::string &common : {"value",  "result", "data",    "item",    "entry",  "node",    "record",  "output",   "input", "source",
                                          "target", "state",  "content", "payload", "object", "element", "current", "previous", "next",  "first"})
            if (std::ranges::find(leaves, common) == leaves.end())
                leaves.emplace_back(common);
        return leaves;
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
            if (binary->op == "and" || binary->op == "or") {
                const std::string left = KindOf(binary->left);
                return left == "boolean" ? left : "boolean";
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

    static void
    Collect(const std::shared_ptr<Statement> &statement, std::unordered_map<std::string, std::string> &kinds, std::unordered_map<std::string, int> &sources) {
        if (!statement)
            return;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier);
                identifier && identifier->identifier && IsAutoName(identifier->identifier->name)) {
                ++sources[identifier->identifier->name];
                kinds[identifier->identifier->name] = KindOf(declaration->value);
            }
            return;
        }
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(assignment->left);
                identifier && identifier->identifier && IsAutoName(identifier->identifier->name)) {
                ++sources[identifier->identifier->name];
                const std::string kind = KindOf(assignment->right);
                auto &stored = kinds[identifier->identifier->name];
                if (stored.empty() || stored == kind)
                    stored = kind;
                else
                    stored = "mixed";
            }
            return;
        }
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            const std::shared_ptr<Expression> call = expression->expression;
            const std::vector<std::shared_ptr<Expression>> *rets = nullptr;
            if (const auto callNode = NodeCast<CallExpressionNode>(call); callNode && callNode->bIsLocalDeclaration)
                rets = &callNode->rets;
            else if (const auto callNode = NodeCast<NameCallExpressionNode>(call); callNode && callNode->bIsLocalDeclaration)
                rets = &callNode->rets;
            if (rets) {
                for (size_t index = 0; index < rets->size(); ++index) {
                    const auto identifier = NodeCast<IdentifierExpressionNode>((*rets)[index]);
                    if (!identifier || !identifier->identifier || !IsAutoName(identifier->identifier->name))
                        continue;
                    ++sources[identifier->identifier->name];
                    const std::string kind = index == 0 ? KindOf(call) : "value";
                    auto &stored = kinds[identifier->identifier->name];
                    if (stored.empty() || stored == kind)
                        stored = kind;
                    else
                        stored = "mixed";
                }
            }
            return;
        }
        if (const auto compound = NodeCast<CompoundBinaryExpressionNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(compound->left);
                identifier && identifier->identifier && IsAutoName(identifier->identifier->name)) {
                ++sources[identifier->identifier->name];
                const std::string kind = compound->op == "..=" ? "string" : "number";
                auto &stored = kinds[identifier->identifier->name];
                if (stored.empty() || stored == kind)
                    stored = kind;
                else
                    stored = "mixed";
            }
            return;
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                Collect(child, kinds, sources);
        });
    }
};
