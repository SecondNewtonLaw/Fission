//
// Created by Dottik on 2/10/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <memory>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

// Emits `const` for initialized locals no statement writes again.
class ConstLocalMarker {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        PushScope();
        WalkBlock(statements);
        PopScope();
        for (const auto &[flag, written] : m_candidates)
            *flag = !written;
    }

    // the `bConst` flags of the initialized locals no statement writes again, left unmarked
    std::vector<bool *> UnwrittenFlags(std::vector<std::shared_ptr<Statement>> &statements) {
        PushScope();
        WalkBlock(statements);
        PopScope();
        std::vector<bool *> unwritten;
        for (const auto &[flag, written] : m_candidates)
            if (!written)
                unwritten.push_back(flag);
        return unwritten;
    }

    // after UnwrittenFlags: the `bConst` flags of the initialized locals every write of which yields a number
    std::vector<bool *> NumericFlags() const {
        boost::unordered_flat_set<bool *> numeric;
        for (const auto &[flag, _] : m_numericDeps)
            if (!m_notNumeric.contains(flag))
                numeric.insert(flag);
        for (bool changed = true; changed;) {
            changed = false;
            for (const auto &[flag, deps] : m_numericDeps)
                if (numeric.contains(flag) && std::ranges::any_of(deps, [&](bool *dep) { return !numeric.contains(dep); })) {
                    numeric.erase(flag);
                    changed = true;
                }
        }
        return {numeric.begin(), numeric.end()};
    }

    // after UnwrittenFlags: the `bConst` flags of the locals a nested function reads or writes
    const boost::unordered_flat_set<bool *> &CapturedFlags() const { return m_captured; }

    bool HasClassDeclaration() const { return m_sawClass; }

    // after UnwrittenFlags: the `bConst` flags of locals holding a constructor nothing but field reads ever touch
    std::vector<bool *> SealedFlags() const {
        std::vector<bool *> sealed;
        for (bool *flag : m_tables)
            if (const auto written = m_candidates.find(flag); written != m_candidates.end() && !written->second && !m_escaped.contains(flag))
                sealed.push_back(flag);
        return sealed;
    }

  private:
    // a name's binding: the `bConst` flag of the declaration that may become const, or null for parameters, loop variables and the like
    // per name its bindings, innermost last, with the scope depth each was made at; per scope the names it bound
    boost::unordered_flat_map<std::string, std::vector<std::pair<size_t, bool *>>> m_bindings;
    std::vector<std::vector<std::string>> m_scopeNames;

    void PushScope() { m_scopeNames.emplace_back(); }

    void PopScope() {
        for (const auto &name : m_scopeNames.back())
            if (const auto bindings = m_bindings.find(name); bindings != m_bindings.end())
                bindings->second.pop_back();
        m_scopeNames.pop_back();
    }

    void BindName(const std::string &name, bool *flag) {
        auto &bindings = m_bindings[name];
        if (!bindings.empty() && bindings.back().first == m_scopeNames.size()) {
            bindings.back().second = flag;
            return;
        }
        bindings.emplace_back(m_scopeNames.size(), flag);
        m_scopeNames.back().push_back(name);
    }

    const std::pair<size_t, bool *> *Binding(const std::string &name) const {
        const auto bindings = m_bindings.find(name);
        return bindings == m_bindings.end() || bindings->second.empty() ? nullptr : &bindings->second.back();
    }
    std::unordered_map<bool *, bool> m_candidates;
    // per candidate, the locals its written values are numbers given; a write that is no such expression rules it out
    boost::unordered_flat_map<bool *, std::vector<bool *>> m_numericDeps;
    boost::unordered_flat_set<bool *> m_notNumeric;
    const std::shared_ptr<Expression> *m_source = nullptr;
    // the function nesting each declaration sits at, and the ones a deeper function mentions
    boost::unordered_flat_map<bool *, size_t> m_level;
    boost::unordered_flat_set<bool *> m_captured;
    size_t m_function = 0;
    // locals initialized with a constructor, and those mentioned other than as the table of a field read
    boost::unordered_flat_set<bool *> m_tables;
    boost::unordered_flat_set<bool *> m_escaped;
    // inside a statement whose field accesses may be stores
    bool m_anyStore = false;
    bool m_sawClass = false;

    void Escape(const std::shared_ptr<Expression> &expression) {
        if (const auto *name = NameOf(expression))
            if (bool *flag = Lookup(*name))
                m_escaped.insert(flag);
    }

    // the table `t.k` and `t[k]` read from
    static std::shared_ptr<Expression> AccessBase(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return nullptr;
        if (expression->nodeKind == ASTNodeKind::IndexExpression)
            return static_cast<IndexExpressionNode *>(expression.get())->left;
        if (expression->nodeKind == ASTNodeKind::MemberExpression)
            return static_cast<MemberExpressionNode *>(expression.get())->table;
        return nullptr;
    }

    // `t.k = v` and `t.k += v` change the table behind `t`
    void EscapeStoreTarget(const std::shared_ptr<Expression> &target) {
        if (const auto base = AccessBase(target))
            Escape(base);
    }

    void Touch(const std::string &name) {
        if (bool *flag = Lookup(name))
            if (const auto level = m_level.find(flag); level != m_level.end() && level->second < m_function)
                m_captured.insert(flag);
    }

    bool *Lookup(const std::string &name) const {
        const auto *binding = Binding(name);
        return binding ? binding->second : nullptr;
    }

    // arithmetic on numbers and `#` of a fresh table or string run no metamethod and give a number
    bool Numeric(const std::shared_ptr<Expression> &expression, std::vector<bool *> &deps) const {
        if (!expression)
            return false;
        if (AsLiteral<NumberLiteralNode>(expression))
            return true;
        if (const auto *name = NameOf(expression)) {
            bool *flag = Lookup(*name);
            if (flag)
                deps.push_back(flag);
            return flag != nullptr;
        }
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression)) {
            if (unary->op == "#")
                return AsLiteral<TableLiteralNode>(unary->operand) || AsLiteral<StringLiteralNode>(unary->operand);
            return unary->op == "-" && Numeric(unary->operand, deps);
        }
        if (const auto choice = NodeCast<IfExpressionNode>(expression))
            return Numeric(choice->thenExpr, deps) && Numeric(choice->elseExpr, deps);
        const auto arithmetic = [](const std::string &op) { return op == "+" || op == "-" || op == "*" || op == "/" || op == "//" || op == "%" || op == "^"; };
        if (expression->nodeKind == ASTNodeKind::CompoundAssignment) {
            auto *const compound = static_cast<CompoundBinaryExpressionNode *>(expression.get());
            return arithmetic(compound->op) && Numeric(compound->left, deps) && Numeric(compound->right, deps);
        }
        auto *const binary = expression->nodeKind == ASTNodeKind::BinaryExpression ? static_cast<BinaryExpressionNode *>(expression.get()) : nullptr;
        return binary && arithmetic(binary->op) && Numeric(binary->left, deps) && Numeric(binary->right, deps);
    }

    void Record(bool *flag, const std::shared_ptr<Expression> *source) {
        if (m_notNumeric.contains(flag))
            return;
        std::vector<bool *> deps;
        if (!source || !Numeric(*source, deps)) {
            m_notNumeric.insert(flag);
            return;
        }
        auto &known = m_numericDeps[flag];
        known.insert(known.end(), deps.begin(), deps.end());
    }

    static const std::string *NameOf(const std::shared_ptr<Expression> &expression) {
        auto *const id =
            expression && expression->nodeKind == ASTNodeKind::IdentifierExpression ? static_cast<IdentifierExpressionNode *>(expression.get()) : nullptr;
        return id && id->identifier && !id->identifier->bIsGlobal ? &id->identifier->name : nullptr;
    }

    void Bind(const std::shared_ptr<Expression> &expression, bool *flag = nullptr) {
        if (const auto *name = NameOf(expression))
            BindName(*name, flag);
        else if (flag)
            m_candidates[flag] = true;
    }

    // every name a declaration binds shares its one keyword
    void Declare(const std::vector<std::shared_ptr<Expression>> &names, bool *flag) {
        m_candidates.emplace(flag, false);
        m_level[flag] = m_function;
        for (const auto &name : names)
            Bind(name, flag);
    }

    void Write(const std::string &name) {
        Touch(name);
        if (const auto *binding = Binding(name); binding && binding->second) {
            m_candidates[binding->second] = true;
            Record(binding->second, m_source);
        }
    }

    void WriteTargets(const std::shared_ptr<Expression> &target) {
        if (!target || target->nodeKind == ASTNodeKind::MemberExpression || target->nodeKind == ASTNodeKind::IndexExpression)
            return;
        if (const auto *name = NameOf(target)) {
            Write(*name);
            return;
        }
        ForEachSubExpression(target, [&](const std::shared_ptr<Expression> &child) { WriteTargets(child); });
    }

    void WalkFunction(FunctionDeclarationNode &function) {
        ++m_function;
        PushScope();
        for (const auto &[_, argument] : function.argumentsNames)
            if (argument)
                Bind(argument->argumentName);
        if (function.lpFunctionBody)
            WalkBlock(function.lpFunctionBody->body);
        PopScope();
        --m_function;
    }

    void WalkExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        if (const auto *name = NameOf(expression)) {
            if (bool *flag = Lookup(*name)) {
                if (const auto level = m_level.find(flag); level != m_level.end() && level->second < m_function)
                    m_captured.insert(flag);
                m_escaped.insert(flag);
            }
            return;
        }
        // the length of a table nothing else touches reads it like a field does
        if (const auto unary = NodeCast<UnaryExpressionNode>(expression); unary && unary->op == "#" && NameOf(unary->operand)) {
            Touch(*NameOf(unary->operand));
            return;
        }
        if (const auto base = AccessBase(expression); base && NameOf(base)) {
            Touch(*NameOf(base));
            if (m_anyStore)
                Escape(base);
            ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) {
                if (child != base)
                    WalkExpression(child);
            });
            return;
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            auto *const function = static_cast<FunctionDeclarationNode *>(expression.get());
            WalkFunction(*function);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }

    static bool BindsInBlock(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return false;
        if (const auto wrapped = NodeCast<ExpressionStatementNode>(statement))
            return wrapped->expression && wrapped->expression != statement && BindsInBlock(wrapped->expression);
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            return NameOf(declaration->identifier) != nullptr;
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration;
        if (const auto call = NodeCast<CallExpressionNode>(statement))
            return call->bIsLocalDeclaration && !call->rets.empty();
        if (const auto method = NodeCast<NameCallExpressionNode>(statement))
            return method->bIsLocalDeclaration && !method->rets.empty();
        return false;
    }

    void WalkScopedBlock(const std::shared_ptr<BlockStatementNode> &block, const std::vector<std::shared_ptr<Expression>> &bindings = {}) {
        if (!block)
            return;
        if (bindings.empty() && std::ranges::none_of(block->body, [](const std::shared_ptr<Statement> &statement) { return BindsInBlock(statement); })) {
            WalkBlock(block->body);
            return;
        }
        PushScope();
        for (const auto &binding : bindings)
            Bind(binding);
        WalkBlock(block->body);
        PopScope();
    }

    void WalkBlock(const std::vector<std::shared_ptr<Statement>> &statements) {
        for (const auto &statement : statements) {
            Fission::CheckDecompileDeadline();
            WalkStatement(statement);
        }
    }

    template <typename Call> void WalkCallStatement(Call &call) {
        for (const auto &argument : call.arguments)
            WalkExpression(argument);
        if constexpr (std::is_same_v<Call, CallExpressionNode>)
            WalkExpression(call.callee);
        else
            WalkExpression(call.calledOn);
        if (call.rets.empty())
            return;
        if (call.bIsLocalDeclaration) {
            Declare(call.rets, &call.bConst);
            m_notNumeric.insert(&call.bConst);
        } else {
            for (const auto &ret : call.rets) {
                WalkExpression(ret);
                EscapeStoreTarget(ret);
                WriteTargets(ret);
            }
        }
    }

    void WalkStatement(const std::shared_ptr<Statement> &statement) {
        if (!statement)
            return;
        if (auto *const wrapped =
                statement->nodeKind == ASTNodeKind::ExpressionStatement ? static_cast<ExpressionStatementNode *>(statement.get()) : nullptr) {
            WalkStatement(wrapped->expression);
        } else if (
            auto *const declaration =
                statement->nodeKind == ASTNodeKind::VariableDeclaration ? static_cast<VariableDeclarationNode *>(statement.get()) : nullptr
        ) {
            WalkExpression(declaration->value);
            if (AsLiteral<TableLiteralNode>(declaration->value))
                m_tables.insert(&declaration->bConst);
            if (declaration->value && !declaration->bExported) {
                // before the name binds: `local x = x + 1` reads the outer x
                Record(&declaration->bConst, NameOf(declaration->identifier) ? &declaration->value : nullptr);
                Declare({declaration->identifier}, &declaration->bConst);
            } else if (NameOf(declaration->identifier)) {
                // never const, but a value later writes give it can still be tracked while nothing captures it
                Declare({declaration->identifier}, &declaration->bConst);
                m_candidates[&declaration->bConst] = true;
                m_notNumeric.insert(&declaration->bConst);
            } else {
                WriteTargets(declaration->identifier);
            }
        } else if (
            auto *const assignment =
                statement->nodeKind == ASTNodeKind::AssignmentStatement ? static_cast<AssignmentStatementNode *>(statement.get()) : nullptr
        ) {
            WalkExpression(assignment->right);
            WalkExpression(assignment->left);
            EscapeStoreTarget(assignment->left);
            if (NameOf(assignment->left))
                m_source = &assignment->right;
            WriteTargets(assignment->left);
            m_source = nullptr;
        } else if (
            const auto compound =
                statement->nodeKind == ASTNodeKind::CompoundAssignment ? std::static_pointer_cast<CompoundBinaryExpressionNode>(statement) : nullptr
        ) {
            WalkExpression(compound->right);
            WalkExpression(compound->left);
            EscapeStoreTarget(compound->left);
            const std::shared_ptr<Expression> whole = compound;
            m_source = &whole;
            WriteTargets(compound->left);
            m_source = nullptr;
        } else if (
            auto *const function =
                statement->nodeKind == ASTNodeKind::FunctionDeclarationNode ? static_cast<FunctionDeclarationNode *>(statement.get()) : nullptr
        ) {
            // `local function f` sees itself; `function f` assigns an existing binding
            if (function->bIsLocalDeclaration)
                BindName(function->functionName, nullptr);
            else if (!function->bAnonymousInline) {
                Write(function->functionName);
                // `function t.f()` stores into `t`
                if (const auto dot = function->functionName.find_first_of(".:"); dot != std::string::npos)
                    if (bool *flag = Lookup(function->functionName.substr(0, dot)))
                        m_escaped.insert(flag);
            }
            WalkFunction(*function);
        } else if (auto *const call = statement->nodeKind == ASTNodeKind::CallExpression ? static_cast<CallExpressionNode *>(statement.get()) : nullptr) {
            WalkCallStatement(*call);
        } else if (
            auto *const nameCall =
                statement->nodeKind == ASTNodeKind::MethodCallExpression ? static_cast<NameCallExpressionNode *>(statement.get()) : nullptr
        ) {
            WalkCallStatement(*nameCall);
        } else if (
            auto *const repeat = statement->nodeKind == ASTNodeKind::RepeatStatement ? static_cast<RepeatStatementNode *>(statement.get()) : nullptr
        ) {
            // the condition sees the body's locals
            PushScope();
            if (repeat->body)
                WalkBlock(repeat->body->body);
            WalkExpression(repeat->condition);
            PopScope();
        } else if (auto *const numeric = statement->nodeKind == ASTNodeKind::ForNumeric ? static_cast<ForNumericNode *>(statement.get()) : nullptr) {
            WalkExpression(numeric->startVariable);
            WalkExpression(numeric->maxIncreased);
            WalkExpression(numeric->increaseBy);
            WalkScopedBlock(numeric->lpLoopBody, {numeric->loopVariable});
        } else if (auto *const generic = statement->nodeKind == ASTNodeKind::ForGeneral ? static_cast<ForGeneralNode *>(statement.get()) : nullptr) {
            WalkExpression(generic->generator);
            WalkExpression(generic->state);
            WalkExpression(generic->index);
            WalkScopedBlock(generic->body, generic->loopVariables);
        } else if (auto *const branch = statement->nodeKind == ASTNodeKind::IfStatement ? static_cast<IfStatementNode *>(statement.get()) : nullptr) {
            WalkExpression(branch->condition);
            WalkScopedBlock(branch->thenBranch);
            WalkScopedBlock(branch->elseBranch);
        } else if (auto *const loop = statement->nodeKind == ASTNodeKind::WhileStatement ? static_cast<WhileStatementNode *>(statement.get()) : nullptr) {
            WalkExpression(loop->condition);
            WalkScopedBlock(loop->body);
        } else if (const auto block = statement->nodeKind == ASTNodeKind::BlockStatement ? std::static_pointer_cast<BlockStatementNode>(statement) : nullptr) {
            WalkScopedBlock(block);
        } else if (
            auto *const classDeclaration =
                statement->nodeKind == ASTNodeKind::ClassDeclaration ? static_cast<ClassDeclarationNode *>(statement.get()) : nullptr
        ) {
            m_sawClass = true;
            WalkExpression(classDeclaration->superclass);
            for (const auto &method : classDeclaration->methods)
                if (method)
                    WalkFunction(*method);
        } else {
            const bool outer = std::exchange(m_anyStore, true);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkExpression(expression); });
            if (const auto expression = AsExpression(statement))
                WalkExpression(expression);
            m_anyStore = outer;
        }
    }
};
