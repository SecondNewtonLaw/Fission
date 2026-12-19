//
// Created by Dottik on 8/6/2026.
//

// Removes unread local declarations only when their initializer cannot raise or have effects. In note mode it removes
// nothing and marks each unread local kept only because its initializer may invoke a metamethod.

#pragma once
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <format>
#include <memory>
#include <string>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <vector>

class DeadLocalEliminator : public ASTRewriter {
  public:
    explicit DeadLocalEliminator(bool noteKept = false) : m_noteKept(noteKept) {}

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_collected.clear();
        m_firstStores.clear();
        m_nameIds.clear();
        ASTRewriter::Run(statements);
    }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &stmts) override {
        // Walking backwards, `later` holds what the nearest later statement does with each name: reads it, or redeclares it
        // (reading it only in the new initializer counts as a read). Removing a local can make an earlier declaration dead.
        boost::unordered_flat_map<uint32_t, bool> later;
        NameIds tail;
        std::vector<bool> keep(stmts.size(), true);
        std::vector<std::string> notes(m_noteKept ? stmts.size() : 0);
        // names a later statement stores on every path before anything reads them
        NameIds overwritten;
        // a repeat's until-cond is in body scope; a read there is a real use
        if (m_tailScopeExpr)
            CollectExpression(m_tailScopeExpr, tail);
        // `overwritten` only answers for a valued declaration ahead of the statement that stores
        size_t firstValued = stmts.size();
        for (size_t i = 0; i < stmts.size() && firstValued == stmts.size(); ++i)
            if (const auto *declaration = NodeAs<VariableDeclarationNode>(stmts[i]); declaration && declaration->value)
                firstValued = i;
        for (size_t i = stmts.size(); i-- > 0;) {
            auto decl =
                stmts[i] && stmts[i]->nodeKind == ASTNodeKind::VariableDeclaration ? std::static_pointer_cast<VariableDeclarationNode>(stmts[i]) : nullptr;
            std::string name;
            const bool namedLocal = decl && SimpleLocalName(decl, name);
            const uint32_t nameId = namedLocal ? Intern(name) : 0;
            if (namedLocal && !m_noteKept && decl->value && overwritten.contains(nameId) && !tail.contains(nameId) && IsPure(decl->value)) {
                decl->value = nullptr;
                decl->bDroppedStore = true;
            } else if (namedLocal && (m_noteKept || (!decl->bRetain && IsPure(decl->value)))) {
                const auto next = later.find(nameId);
                if (next == later.end() ? !tail.contains(nameId) : !next->second) {
                    if (!m_noteKept) {
                        keep[i] = false;
                        continue;
                    }
                    if (const auto op = MetamethodOperator(decl->value); !op.empty())
                        notes[i] = std::format("Fission: INFO: '{}' is never read, but its '{}' may invoke a metamethod, so it is not optimized away", name, op);
                }
            }
            const auto &references = CollectStatementReferences(stmts[i]);
            for (const auto &mentioned : references.names) {
                later[mentioned] = true;
                overwritten.erase(mentioned);
            }
            if (namedLocal)
                later[nameId] = references.initializerReadsName;
            else if (auto es = NodeCast<ExpressionStatementNode>(stmts[i])) {
                RecordCallShadows(NodeCast<CallExpressionNode>(es->expression), later);
                RecordCallShadows(NodeCast<NameCallExpressionNode>(es->expression), later);
            } else if (i > firstValued)
                for (const auto stored : FirstStores(stmts[i]))
                    overwritten.insert(stored);
        }
        if (m_noteKept) {
            for (size_t i = 0; i < stmts.size(); ++i)
                if (const auto decl = NodeCast<VariableDeclarationNode>(stmts[i]); decl && decl->bDroppedStore && notes[i].empty())
                    notes[i] = "Fission: INFO: the local below was first given a value that is overwritten before any read, so that store is optimized away";
            if (std::ranges::all_of(notes, [](const std::string &note) { return note.empty(); }))
                return;
            std::vector<std::shared_ptr<Statement>> noted;
            noted.reserve(stmts.size() + notes.size());
            for (size_t i = 0; i < stmts.size(); ++i) {
                if (!notes[i].empty())
                    noted.push_back(Fission::MakeShared<CommentNode>(notes[i], true, true));
                noted.push_back(std::move(stmts[i]));
            }
            stmts = std::move(noted);
            return;
        }
        size_t write = 0;
        for (size_t read = 0; read < stmts.size(); ++read)
            if (keep[read])
                stmts[write++] = std::move(stmts[read]);
        stmts.resize(write);
    }

  private:
    bool m_noteKept = false;
    // names are interned per run; sets hold the ids
    using NameIds = boost::unordered_flat_set<uint32_t>;
    boost::unordered_flat_map<std::string, uint32_t> m_nameIds;
    uint32_t Intern(const std::string &name) { return m_nameIds.try_emplace(name, static_cast<uint32_t>(m_nameIds.size())).first->second; }

    struct References {
        NameIds names;
        bool initializerReadsName = false;
    };
    boost::unordered_node_map<const Statement *, References> m_collected;
    boost::unordered_node_map<const Statement *, NameIds> m_firstStores;
    // `local a, b = f(...)` redeclares its results; each stays read only if the call itself reads it
    template <typename Call> void RecordCallShadows(const std::shared_ptr<Call> &call, boost::unordered_flat_map<uint32_t, bool> &later) {
        if (!call || call->inlineCall || !call->bIsLocalDeclaration || call->rets.empty())
            return;
        auto initializer = Fission::MakeShared<Call>(*call);
        initializer->rets.clear();
        NameIds initializerNames;
        bool collected = false;
        for (const auto &result : call->rets) {
            NameIds declared;
            CollectExpression(result, declared);
            for (const auto &name : declared) {
                if (!collected) {
                    CollectExpression(initializer, initializerNames);
                    collected = true;
                }
                later[name] = initializerNames.contains(name);
            }
        }
    }

    static bool SimpleLocalName(const std::shared_ptr<VariableDeclarationNode> &decl, std::string &out) {
        if (auto id = decl->identifier && decl->identifier->nodeKind == ASTNodeKind::IdentifierExpression
                          ? std::static_pointer_cast<IdentifierExpressionNode>(decl->identifier)
                          : nullptr;
            id && id->identifier) {
            out = id->identifier->name;
            return !out.empty();
        }
        return false;
    }

    // static type of an expression, where knowable; drives the can-this-raise decision below.
    // Integer is distinct from Number: this Luau's experimental `Ni` integers raise on unm and most
    // arithmetic (e.g. `- -184i` errors), so they are never throw-free operands.
    enum class Ty { Number, Integer, String, Bool, Nil, Table, Function, Vector, Unknown };

    static Ty TypeOf(const std::shared_ptr<Expression> &e) {
        if (AsLiteral<IntegerLiteralNode>(e))
            return Ty::Integer;
        if (AsLiteral<NumberLiteralNode>(e))
            return Ty::Number;
        if (AsLiteral<StringLiteralNode>(e))
            return Ty::String;
        if (AsLiteral<BooleanLiteralNode>(e))
            return Ty::Bool;
        if (AsLiteral<NilLiteralNode>(e))
            return Ty::Nil;
        if (AsLiteral<TableLiteralNode>(e))
            return Ty::Table;
        if (AsLiteral<VectorNode>(e))
            return Ty::Vector;
        if (NodeCast<FunctionDeclarationNode>(e))
            return Ty::Function;
        if (auto un = NodeCast<UnaryExpressionNode>(e); un && un->op == "not ") // emitters use the trailing-space form
            return Ty::Bool;
        if (auto bin = NodeCast<BinaryExpressionNode>(e); bin && (bin->op == ".." || IsArithmetic(bin->op))) {
            // each operand typed once: retyping the left side per level is exponential in a long chain
            const Ty lt = TypeOf(bin->left);
            if (OpIsThrowFree(bin->op, lt, TypeOf(bin->right)))
                return bin->op == ".." ? Ty::String : lt;
        }
        return Ty::Unknown;
    }

    // "Pure" here means evaluation can never raise OR have effects. Reading locals and
    // creating closures/tables is effect-free, but arithmetic, comparison, concat, and length all
    // raise on wrong runtime types (or run metamethods), so they only pass with operand types that
    // are statically known safe. When in doubt, keep the statement.
    static bool IsPure(const std::shared_ptr<Expression> &e) {
        if (!e) // bare `local X`
            return true;
        if (AsLiteral<NilLiteralNode>(e) || AsLiteral<BooleanLiteralNode>(e) || AsLiteral<NumberLiteralNode>(e) || AsLiteral<IntegerLiteralNode>(e) ||
            AsLiteral<StringLiteralNode>(e) || AsLiteral<VectorNode>(e))
            return true;
        if (auto id = NodeCast<IdentifierExpressionNode>(e))
            return id->identifier && !id->identifier->bIsGlobal;
        if (auto id = NodeCast<Identifier>(e))
            return !id->bIsGlobal;
        if (auto un = NodeCast<UnaryExpressionNode>(e)) {
            if (!IsPure(un->operand))
                return false;
            const Ty t = TypeOf(un->operand);
            if (un->op == "not ") // emitters use the trailing-space form
                return true;
            if (un->op == "-")
                return t == Ty::Number || t == Ty::Vector;
            if (un->op == "#")
                return t == Ty::String || t == Ty::Table;
            return false;
        }
        // table constructor key=value entry: the store into a fresh table cannot run metamethods,
        // but a nil (or unknown-and-possibly-nil) key raises "table index is nil".
        if (auto tentry = NodeCast<TableBinaryExpressionNode>(e)) {
            if (auto key = AsLiteral<NumberLiteralNode>(tentry->left);
                key && (std::bit_cast<uint64_t>(key->value) & 0x7fffffffffffffffULL) > 0x7ff0000000000000ULL)
                return false;
            const Ty kt = TypeOf(tentry->left);
            return (kt == Ty::Number || kt == Ty::String || kt == Ty::Bool) && IsPure(tentry->left) && IsPure(tentry->right);
        }
        if (auto bin = NodeCast<BinaryExpressionNode>(e))
            return IsPure(bin->left) && IsPure(bin->right) && OpIsThrowFree(bin->op, bin->left, bin->right);
        if (auto cbin = NodeCast<CompoundBinaryExpressionNode>(e))
            return IsPure(cbin->left) && IsPure(cbin->right) && OpIsThrowFree(cbin->op, cbin->left, cbin->right);
        if (auto tbl = AsLiteral<TableLiteralNode>(e)) {
            for (const auto &entry : tbl->expressions)
                if (!IsPure(entry))
                    return false;
            return true;
        }
        if (NodeCast<FunctionDeclarationNode>(e))
            return true; // closure creation
        return false;
    }

    // the first operator in `e` whose operand types leave a metamethod possible, or empty
    static std::string MetamethodOperator(const std::shared_ptr<Expression> &e) {
        if (auto un = NodeCast<UnaryExpressionNode>(e)) {
            if (auto inner = MetamethodOperator(un->operand); !inner.empty())
                return inner;
            const Ty t = TypeOf(un->operand);
            if ((un->op == "-" && t != Ty::Number && t != Ty::Vector) || (un->op == "#" && t != Ty::String && t != Ty::Table))
                return un->op;
            return {};
        }
        const auto binary = [](const std::string &op, const std::shared_ptr<Expression> &l, const std::shared_ptr<Expression> &r) -> std::string {
            if (auto inner = MetamethodOperator(l); !inner.empty())
                return inner;
            if (auto inner = MetamethodOperator(r); !inner.empty())
                return inner;
            return op != "and" && op != "or" && !OpIsThrowFree(op, l, r) ? op : std::string{};
        };
        if (auto bin = NodeCast<BinaryExpressionNode>(e))
            return binary(bin->op, bin->left, bin->right);
        if (auto cbin = NodeCast<CompoundBinaryExpressionNode>(e))
            return binary(cbin->op, cbin->left, cbin->right);
        return {};
    }

    static bool IsArithmetic(const std::string &op) {
        return op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^";
    }

    static bool OpIsThrowFree(const std::string &op, const std::shared_ptr<Expression> &l, const std::shared_ptr<Expression> &r) {
        if (op == "and" || op == "or")
            return true;
        return OpIsThrowFree(op, TypeOf(l), TypeOf(r));
    }

    static bool OpIsThrowFree(const std::string &op, const Ty lt, const Ty rt) {
        if (op == "and" || op == "or")
            return true;
        if (op == "==" || op == "~=") {
            // __eq only fires (and can only raise) when both operands are tables/userdata; a fresh
            // table literal has no metatable, so any known-type side makes the comparison safe.
            return lt != Ty::Unknown || rt != Ty::Unknown;
        }
        if (op == "<" || op == "<=" || op == ">" || op == ">=")
            return (lt == Ty::Number && rt == Ty::Number) || (lt == Ty::String && rt == Ty::String);
        if (op == "..")
            return (lt == Ty::Number || lt == Ty::String) && (rt == Ty::Number || rt == Ty::String);
        if (IsArithmetic(op))
            return (lt == Ty::Number && rt == Ty::Number) || (lt == Ty::Vector && rt == Ty::Vector && op != "%" && op != "^");
        return false;
    }

    void CollectBlock(const std::shared_ptr<BlockStatementNode> &block, NameIds &out) {
        if (block)
            for (const auto &s : block->body)
                CollectStatement(s, out);
    }

    void CollectExpression(const std::shared_ptr<Expression> &e, NameIds &out) {
        if (auto id = e && e->nodeKind == ASTNodeKind::IdentifierExpression ? std::static_pointer_cast<IdentifierExpressionNode>(e) : nullptr) {
            if (id->identifier)
                out.insert(Intern(id->identifier->name));
        } else if (auto identifier = NodeCast<Identifier>(e)) {
            out.insert(Intern(identifier->name));
        } else if (auto fn = e && e->nodeKind == ASTNodeKind::FunctionDeclarationNode ? std::static_pointer_cast<FunctionDeclarationNode>(e) : nullptr) {
            CollectBlock(fn->lpFunctionBody, out);
        } else {
            ForEachSubExpression(e, [&](const std::shared_ptr<Expression> &child) { CollectExpression(child, out); });
        }
    }

    const References &CollectStatementReferences(const std::shared_ptr<Statement> &s) {
        static const References kEmpty;
        if (!s)
            return kEmpty;
        if (const auto it = m_collected.find(s.get()); it != m_collected.end())
            return it->second;
        References references;
        std::string name;
        if (auto declaration = s->nodeKind == ASTNodeKind::VariableDeclaration ? std::static_pointer_cast<VariableDeclarationNode>(s) : nullptr;
            declaration && SimpleLocalName(declaration, name)) {
            CollectExpression(declaration->value, references.names);
            references.initializerReadsName = references.names.contains(Intern(name));
            CollectExpression(declaration->identifier, references.names);
            if (declaration->type)
                CollectExpression(*declaration->type, references.names);
        } else {
            CollectStatementUncached(s, references.names);
        }
        return m_collected.emplace(s.get(), std::move(references)).first->second;
    }

    const NameIds &CollectStatement(const std::shared_ptr<Statement> &s) { return CollectStatementReferences(s).names; }

    void CollectStatement(const std::shared_ptr<Statement> &s, NameIds &out) {
        const auto &names = CollectStatement(s);
        out.insert(names.begin(), names.end());
    }

    void CollectStatementUncached(const std::shared_ptr<Statement> &s, NameIds &out) {
        if (!s)
            return;
        if (auto fd = NodeCast<FunctionDeclarationNode>(s)) {
            if (const size_t receiverEnd = fd->functionName.find_first_of(".:"); receiverEnd != std::string::npos)
                out.insert(Intern(fd->functionName.substr(0, receiverEnd)));
            CollectBlock(fd->lpFunctionBody, out);
            return;
        }
        if (auto cls = NodeCast<ClassDeclarationNode>(s)) {
            CollectExpression(cls->superclass, out);
            for (const auto &method : cls->methods)
                CollectExpression(method, out);
            return;
        }
        const auto collect = [&](const std::shared_ptr<Expression> &e) { CollectExpression(e, out); };
        ForEachStatementExpression(s, collect);
        if (auto decl = NodeCast<VariableDeclarationNode>(s); decl && decl->type)
            collect(*decl->type);
        else if (auto fn = NodeCast<ForNumericNode>(s))
            collect(fn->loopVariable);
        else if (auto fg = NodeCast<ForGeneralNode>(s))
            std::ranges::for_each(fg->loopVariables, collect);
        else if (auto e = NodeCast<Expression>(s))
            collect(e);
        ForEachChildBlock(s, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &child : body)
                CollectStatement(child, out);
        });
    }

    // the locals `statement` stores into on every path through it before it reads them
    const NameIds &FirstStores(const std::shared_ptr<Statement> &statement) {
        static const NameIds kNone;
        if (!statement)
            return kNone;
        if (const auto known = m_firstStores.find(statement.get()); known != m_firstStores.end())
            return known->second;
        const auto remember = [&](NameIds stored) -> const NameIds & { return m_firstStores.emplace(statement.get(), std::move(stored)).first->second; };
        NameIds stored;
        if (const auto store = NodeCast<AssignmentStatementNode>(statement); store && store->nodeKind == ASTNodeKind::AssignmentStatement && store->extraLeft.empty()) {
            const auto id = NodeCast<IdentifierExpressionNode>(store->left);
            if (!id || !id->identifier || id->identifier->bIsGlobal)
                return remember(std::move(stored));
            NameIds read;
            CollectExpression(store->right, read);
            if (const auto name = Intern(id->identifier->name); !read.contains(name))
                stored.insert(name);
            return remember(std::move(stored));
        }
        const auto branch = NodeCast<IfStatementNode>(statement);
        if (!branch || !branch->thenBranch || !branch->elseBranch)
            return remember(std::move(stored));
        NameIds tested;
        CollectExpression(branch->condition, tested);
        const auto first = FirstStoresOfBody(branch->thenBranch->body), second = FirstStoresOfBody(branch->elseBranch->body);
        for (const auto name : first)
            if (second.contains(name) && !tested.contains(name))
                stored.insert(name);
        return remember(std::move(stored));
    }

    NameIds FirstStoresOfBody(const std::vector<std::shared_ptr<Statement>> &body) {
        NameIds stored, seen;
        for (const auto &statement : body) {
            if (!statement || statement->nodeKind == ASTNodeKind::Comment)
                continue;
            if (statement->nodeKind == ASTNodeKind::ReturnExpression || statement->nodeKind == ASTNodeKind::BreakStatement ||
                statement->nodeKind == ASTNodeKind::ContinueStatement)
                break;
            for (const auto name : FirstStores(statement))
                if (!seen.contains(name))
                    stored.insert(name);
            const auto &mentioned = CollectStatement(statement);
            seen.insert(mentioned.begin(), mentioned.end());
        }
        return stored;
    }
};
