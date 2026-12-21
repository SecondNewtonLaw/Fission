// Names loop variables by convention while avoiding active nested bindings.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cctype>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

class LoopVariableRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        Names active;
        WalkBlock(statements, active);
    }

  private:
    // `active` is one set shared down the walk; every scope removes the names it added
    using Names = boost::unordered_flat_set<std::string>;

    // a picked name, optionally with a numeric suffix: the only names a body is asked about
    struct PickShaped {
        Names &names;
        std::string_view key = {};
        void insert(const std::string &name) {
            if (name == "_" || (!key.empty() && name == key)) {
                names.insert(name);
                return;
            }
            size_t end = name.size();
            while (end > 0 && std::isdigit(static_cast<unsigned char>(name[end - 1])))
                --end;
            if (end == 1 && std::string_view("ijklmnv").find(name[0]) != std::string_view::npos)
                names.insert(name);
        }
    };

    static void Undo(Names &active, const std::vector<std::string> &added) {
        for (const auto &name : added)
            active.erase(name);
    }
    // The lifter's loop-var auto-names: `i_<digits>` (numeric) and `v<digits>[_<digits>]` (generic).
    static bool IsLoopAutoName(const std::string &s) {
        if (s.size() >= 3 && s[0] == 'i' && s[1] == '_') {
            for (size_t i = 2; i < s.size(); ++i)
                if (!std::isdigit(static_cast<unsigned char>(s[i])))
                    return false;
            return true;
        }
        if (s.size() < 2 || s[0] != 'v' || !std::isdigit(static_cast<unsigned char>(s[1])))
            return false;
        size_t i = 1;
        while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i])))
            ++i;
        if (i == s.size())
            return true;
        if (s[i] != '_')
            return false;
        for (++i; i < s.size(); ++i)
            if (!std::isdigit(static_cast<unsigned char>(s[i])))
                return false;
        return i > 0;
    }

    static bool Taken(const std::string &c, const Names &active, const Names &bodyNames, const std::vector<std::string> &picked = {}) {
        return active.contains(c) || bodyNames.contains(c) || std::ranges::find(picked, c) != picked.end();
    }

    // Prefer i through n, then append numeric suffixes.
    static std::string PickNumeric(const Names &active, const Names &bodyNames) {
        static const char *letters[] = {"i", "j", "k", "l", "m", "n"};
        for (const char *l : letters)
            if (!Taken(l, active, bodyNames))
                return l;
        for (int n = 2; n < 1000; ++n)
            for (const char *l : letters)
                if (const std::string c = std::string(l) + std::to_string(n); !Taken(c, active, bodyNames))
                    return c;
        return "";
    }

    // Convention name for generic-for variable `idx` of `numVars`; bumped (v -> v2 ...) until free.
    static std::string PickGeneric(
        size_t idx, size_t numVars, bool ipairsIter, const std::string &element, const Names &active, const Names &bodyNames, const std::vector<std::string> &picked
    ) {
        std::string base;
        if (idx == 1 && !element.empty() && !Taken(element, active, bodyNames, picked))
            return element;
        if (numVars == 1)
            base = "v";
        else if (idx == 0)
            base = ipairsIter ? "i" : "k";
        else if (idx == 1)
            base = "v";
        else
            base = "v" + std::to_string(idx);
        if (!Taken(base, active, bodyNames, picked))
            return base;
        for (int n = 2; n < 1000; ++n)
            if (const std::string c = base + std::to_string(n); !Taken(c, active, bodyNames, picked))
                return c;
        return "";
    }

    static bool IsCallTo(const std::shared_ptr<Expression> &expr, const char *name) {
        if (!expr || expr->nodeKind != ASTNodeKind::CallExpression)
            return false;
        const auto call = std::static_pointer_cast<CallExpressionNode>(expr);
        if (!call->callee || call->callee->nodeKind != ASTNodeKind::IdentifierExpression)
            return false;
        const auto id = std::static_pointer_cast<IdentifierExpressionNode>(call->callee);
        return id && id->identifier && id->identifier->name == name;
    }

    // a generic for's value over a plural-named collection takes the singular
    static std::string ElementOf(const std::shared_ptr<Expression> &generator) {
        std::shared_ptr<Expression> collection = generator;
        if (const auto fallback = NodeCast<BinaryExpressionNode>(collection); fallback && fallback->op == "or")
            collection = fallback->left;
        if (IsCallTo(collection, "pairs") || IsCallTo(collection, "ipairs")) {
            const auto call = std::static_pointer_cast<CallExpressionNode>(collection);
            collection = call->arguments.size() == 1 ? call->arguments[0] : nullptr;
            if (const auto fallback = NodeCast<BinaryExpressionNode>(collection); fallback && fallback->op == "or")
                collection = fallback->left;
        }
        std::string name;
        // `x:GetItems()` and `getItems()` return items
        const auto getter = [](const std::string &callee) {
            return callee.size() > 3 && (callee.starts_with("Get") || callee.starts_with("get")) && std::isupper(static_cast<unsigned char>(callee[3]))
                       ? callee.substr(3)
                       : std::string{};
        };
        if (const auto method = NodeCast<NameCallExpressionNode>(collection)) {
            if (const auto callee = NodeCast<IdentifierExpressionNode>(method->callWhat); callee && callee->identifier)
                name = getter(callee->identifier->name);
        } else if (const auto call = NodeCast<CallExpressionNode>(collection)) {
            if (const auto member = NodeCast<MemberExpressionNode>(call->callee))
                if (const auto key = AsLiteral<StringLiteralNode>(member->key))
                    name = getter(key->value);
            if (const auto callee = NodeCast<IdentifierExpressionNode>(call->callee); callee && callee->identifier)
                name = getter(callee->identifier->name);
        } else if (const auto member = NodeCast<MemberExpressionNode>(collection)) {
            if (const auto key = AsLiteral<StringLiteralNode>(member->key))
                name = key->value;
        } else if (const auto id = NodeCast<IdentifierExpressionNode>(collection); id && id->identifier && !IsLoopAutoName(id->identifier->name) &&
                                                                                    !ScopeAwareRenamer::IsCapturedPlaceholder(id->identifier->name))
            name = id->identifier->name;
        if (const std::string constant = ScopeAwareRenamer::CamelFromConstant(name); !constant.empty())
            name = constant;
        return name.empty() ? "" : ScopeAwareRenamer::Singular(name);
    }

    static std::string AutoName(const std::shared_ptr<Expression> &var) {
        if (var && var->nodeKind == ASTNodeKind::IdentifierExpression)
            if (const auto id = std::static_pointer_cast<IdentifierExpressionNode>(var); id->identifier && IsLoopAutoName(id->identifier->name))
                return id->identifier->name;
        return "";
    }

    void WalkBlock(std::vector<std::shared_ptr<Statement>> &stmts, Names &active) {
        std::vector<std::string> added;
        for (auto &s : stmts) {
            Fission::CheckDecompileDeadline();
            WalkStmt(s, active);
            AddBindings(s, active, added);
        }
        Undo(active, added);
    }

    static void AddBinding(const std::shared_ptr<Expression> &expr, Names &active, std::vector<std::string> *added = nullptr) {
        if (expr && expr->nodeKind == ASTNodeKind::IdentifierExpression)
            if (const auto id = std::static_pointer_cast<IdentifierExpressionNode>(expr); id->identifier)
                if (auto [it, inserted] = active.insert(id->identifier->name); inserted && added)
                    added->push_back(*it);
    }

    static void AddBindings(const std::shared_ptr<Statement> &stmt, Names &active, std::vector<std::string> &added) {
        if (!stmt)
            return;
        if (stmt->nodeKind == ASTNodeKind::VariableDeclaration) {
            const auto decl = std::static_pointer_cast<VariableDeclarationNode>(stmt);
            AddBinding(decl->identifier, active, &added);
        } else if (stmt->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(stmt);
            if (fn->bIsLocalDeclaration && ScopeAwareRenamer::IsBareIdentifier(fn->functionName))
                if (auto [it, inserted] = active.insert(fn->functionName); inserted)
                    added.push_back(*it);
        } else if (stmt->nodeKind == ASTNodeKind::ExpressionStatement) {
            const auto expression = std::static_pointer_cast<ExpressionStatementNode>(stmt);
            if (!expression->expression)
                return;
            if (expression->expression->nodeKind == ASTNodeKind::CallExpression) {
                const auto call = std::static_pointer_cast<CallExpressionNode>(expression->expression);
                if (call->bIsLocalDeclaration)
                    for (const auto &ret : call->rets)
                        AddBinding(ret, active, &added);
            } else if (expression->expression->nodeKind == ASTNodeKind::MethodCallExpression) {
                const auto call = std::static_pointer_cast<NameCallExpressionNode>(expression->expression);
                if (call->bIsLocalDeclaration)
                    for (const auto &ret : call->rets)
                        AddBinding(ret, active, &added);
            }
        }
    }

    void WalkStmt(const std::shared_ptr<Statement> &stmt, Names &active) {
        if (!stmt)
            return;

        switch (stmt->nodeKind) {
        case ASTNodeKind::ForNumeric: {
            const auto fn = std::static_pointer_cast<ForNumericNode>(stmt);
            std::string picked;
            if (const std::string from = AutoName(fn->loopVariable); !from.empty() && fn->lpLoopBody) {
                Names bodyNames;
                PickShaped shaped{bodyNames};
                ScopeAwareRenamer::CollectIdentifierNames(fn->lpLoopBody, shaped);
                if (const std::string to = PickNumeric(active, bodyNames); !to.empty()) {
                    ScopeAwareRenamer::RenameInStatement(fn->loopVariable, from, to);
                    ScopeAwareRenamer::RenameInStatement(fn->lpLoopBody, from, to);
                    picked = to;
                }
            }
            // bounds may hold closures; the body carries the loop nesting.
            WalkExpr(fn->startVariable, active);
            WalkExpr(fn->maxIncreased, active);
            WalkExpr(fn->increaseBy, active);
            if (fn->lpLoopBody) {
                std::vector<std::string> added;
                if (!picked.empty() && active.insert(picked).second)
                    added.push_back(picked);
                WalkBlock(fn->lpLoopBody->body, active);
                Undo(active, added);
            }
            return;
        }

        case ASTNodeKind::ForGeneral: {
            const auto fg = std::static_pointer_cast<ForGeneralNode>(stmt);
            std::vector<std::string> picked;
            Names bodyNames;
            const size_t n = fg->loopVariables.size();
            const std::string key = n > 1 ? AutoName(fg->loopVariables[0]) : "";
            if (fg->body) {
                PickShaped shaped{bodyNames, key};
                ScopeAwareRenamer::CollectIdentifierNames(fg->body, shaped);
            }
            const bool ipairsIter = IsCallTo(fg->generator, "ipairs");
            const std::string element = ElementOf(fg->generator);
            for (size_t idx = 0; idx < n; ++idx) {
                const std::string from = AutoName(fg->loopVariables[idx]);
                if (from.empty())
                    continue;
                // a key the body never reads
                const bool unread = idx == 0 && !key.empty() && !bodyNames.contains(key) && !bodyNames.contains("_");
                if (const std::string to = unread ? "_" : PickGeneric(idx, n, ipairsIter, element, active, bodyNames, picked); !to.empty()) {
                    ScopeAwareRenamer::RenameInStatement(fg->loopVariables[idx], from, to);
                    ScopeAwareRenamer::RenameInStatement(fg->body, from, to);
                    picked.push_back(to);
                }
            }
            WalkExpr(fg->generator, active);
            WalkExpr(fg->state, active);
            WalkExpr(fg->index, active);
            if (fg->body) {
                std::vector<std::string> added;
                for (const auto &name : picked)
                    if (active.insert(name).second)
                        added.push_back(name);
                WalkBlock(fg->body->body, active);
                Undo(active, added);
            }
            return;
        }

        case ASTNodeKind::WhileStatement: {
            const auto w = std::static_pointer_cast<WhileStatementNode>(stmt);
            WalkExpr(w->condition, active);
            WalkStmt(w->body, active);
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            const auto r = std::static_pointer_cast<RepeatStatementNode>(stmt);
            WalkExpr(r->condition, active);
            WalkStmt(r->body, active);
            return;
        }
        case ASTNodeKind::IfStatement: {
            // An `elseif` chain is a right-nested else -> if chain; walking it as a recursion costs one
            // frame per arm, and combined with the arm bodies' nesting it overflows the stack on
            // branch-heavy programs. Walk the chain as a loop instead.
            std::shared_ptr<Statement> current = stmt;
            while (current && current->nodeKind == ASTNodeKind::IfStatement) {
                const auto ifs = std::static_pointer_cast<IfStatementNode>(current);
                WalkExpr(ifs->condition, active);
                WalkStmt(ifs->thenBranch, active);
                current = ifs->elseBranch;
            }
            if (current)
                WalkStmt(current, active);
            return;
        }
        case ASTNodeKind::BlockStatement: {
            const auto b = std::static_pointer_cast<BlockStatementNode>(stmt);
            WalkBlock(b->body, active);
            return;
        }
        case ASTNodeKind::VariableDeclaration: {
            const auto vd = std::static_pointer_cast<VariableDeclarationNode>(stmt);
            WalkExpr(vd->value, active);
            return;
        }
        case ASTNodeKind::AssignmentStatement: {
            const auto asn = std::static_pointer_cast<AssignmentStatementNode>(stmt);
            WalkExpr(asn->right, active);
            return;
        }
        case ASTNodeKind::ExpressionStatement: {
            const auto es = std::static_pointer_cast<ExpressionStatementNode>(stmt);
            WalkExpr(es->expression, active);
            return;
        }
        case ASTNodeKind::ReturnExpression: {
            const auto ret = std::static_pointer_cast<ReturnStatementNode>(stmt);
            for (auto &v : ret->returnValues)
                WalkExpr(v, active);
            return;
        }
        default:
            break;
        }
        // a `local function`/expression-function statement: recurse into its body as a fresh scope.
        if (auto e = NodeCast<Expression>(stmt)) {
            WalkExpr(e, active);
            return;
        }
    }

    // Hunt for closures inside an expression. Register namespace is fresh, but lexical parent names remain occupied.
    // Iterative: literals like a 300-term `and` chain nest one binary per term, and recursing per
    // node overflows the stack on branch-heavy code.
    void WalkExpr(const std::shared_ptr<Expression> &root, Names &active) {
        if (!root)
            return;
        std::vector<std::shared_ptr<Expression>> pending{root};
        while (!pending.empty()) {
            Fission::CheckDecompileDeadline();
            const std::shared_ptr<Expression> expr = std::move(pending.back());
            pending.pop_back();
            if (!expr)
                continue;
            switch (expr->nodeKind) {
            case ASTNodeKind::FunctionDeclarationNode: {
                const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(expr);
                if (fn->lpFunctionBody) {
                    std::vector<std::string> added;
                    for (const auto &[_, arg] : fn->argumentsNames)
                        if (arg)
                            AddBinding(arg->argumentName, active, &added);
                    WalkBlock(fn->lpFunctionBody->body, active);
                    Undo(active, added);
                }
                break;
            }
            case ASTNodeKind::CallExpression: {
                const auto call = std::static_pointer_cast<CallExpressionNode>(expr);
                pending.push_back(call->callee);
                for (const auto &argument : call->arguments)
                    pending.push_back(argument);
                break;
            }
            case ASTNodeKind::MethodCallExpression: {
                const auto nc = std::static_pointer_cast<NameCallExpressionNode>(expr);
                pending.push_back(nc->calledOn);
                for (const auto &argument : nc->arguments)
                    pending.push_back(argument);
                break;
            }
            case ASTNodeKind::MemberExpression: {
                const auto mem = std::static_pointer_cast<MemberExpressionNode>(expr);
                pending.push_back(mem->table);
                pending.push_back(mem->key);
                break;
            }
            case ASTNodeKind::IndexExpression: {
                const auto idx = std::static_pointer_cast<IndexExpressionNode>(expr);
                pending.push_back(idx->left);
                pending.push_back(idx->right);
                break;
            }
            case ASTNodeKind::BinaryExpression:
            case ASTNodeKind::TableBinaryExpression: {
                const auto bin = std::static_pointer_cast<BinaryExpressionNode>(expr);
                pending.push_back(bin->left);
                pending.push_back(bin->right);
                break;
            }
            case ASTNodeKind::CompoundAssignment: {
                const auto cmp = std::static_pointer_cast<CompoundBinaryExpressionNode>(expr);
                pending.push_back(cmp->left);
                pending.push_back(cmp->right);
                break;
            }
            case ASTNodeKind::UnaryExpression: {
                const auto un = std::static_pointer_cast<UnaryExpressionNode>(expr);
                pending.push_back(un->operand);
                break;
            }
            case ASTNodeKind::LiteralValue:
                if (const auto tbl = AsLiteral<TableLiteralNode>(expr))
                    for (const auto &element : tbl->expressions)
                        pending.push_back(element);
                break;
            default:
                break;
            }
        }
    }
};
