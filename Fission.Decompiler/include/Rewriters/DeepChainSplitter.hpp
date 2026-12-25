// Splits an expression whose evaluation-first spine needs more registers than Luau has left below it
// into a local updated chunk by chunk; the spine runs bottom-up, so evaluation order is unchanged.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/ASTRewriter.hpp"
#include "Rewriters/ScopedRewriter.hpp"

#include <algorithm>
#include <memory>
#include <span>
#include <string>
#include <unordered_set>
#include <vector>

class DeepChainSplitter : public ASTRewriter {
  public:
    static constexpr size_t kChunk = 100;
    // Luau's kMaxRegisterCount: a chain one register per level deep plus the locals below it must fit
    static constexpr size_t kRegisters = 255;
    // what the operands of one level may hold beside it when they are more than a name or a literal
    static constexpr size_t kSpare = 4;

    void Run(std::vector<std::shared_ptr<Statement>> &statements) { Walk(statements, 0); }

  protected:
    void RewriteStatements(std::vector<std::shared_ptr<Statement>> &) override {}

  private:
    void Walk(std::vector<std::shared_ptr<Statement>> &stmts, size_t visible, std::span<const std::shared_ptr<Expression>> tail = {}) {
        for (size_t i = 0; i < stmts.size(); ++i) {
            while (const size_t inserted = Split(stmts, i, visible, tail)) {
                ++visible;
                i += inserted;
            }
            const auto statement = stmts[i];
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { WalkClosures(expression); });
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement); function && function->lpFunctionBody)
                Walk(function->lpFunctionBody->body, static_cast<size_t>(function->argumentCount));
            size_t loopRegisters = 0;
            if (statement && statement->nodeKind == ASTNodeKind::ForNumeric)
                loopRegisters = 3;
            else if (const auto generic = NodeCast<ForGeneralNode>(statement))
                loopRegisters = 3 + generic->loopVariables.size();
            const auto repeat = NodeCast<RepeatStatementNode>(statement);
            const std::vector<std::shared_ptr<Expression>> until = repeat ? std::vector<std::shared_ptr<Expression>>{repeat->condition} : std::vector<std::shared_ptr<Expression>>{};
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { Walk(body, visible + loopRegisters, until); });
            visible += DeclaredCount(statement);
        }
    }

    void WalkClosures(const std::shared_ptr<Expression> &expression) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(expression)) {
            if (function->lpFunctionBody)
                Walk(function->lpFunctionBody->body, static_cast<size_t>(function->argumentCount));
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkClosures(child); });
    }

    static size_t DeclaredCount(const std::shared_ptr<Statement> &statement) {
        size_t count = 0;
        Fission::ForEachDeclaredName(statement, [&](const std::string &) { ++count; });
        return count;
    }

    // hoists the spine of statement `i` when it cannot compile in the registers left; returns the statements inserted
    static size_t Split(std::vector<std::shared_ptr<Statement>> &stmts, size_t i, size_t visible, std::span<const std::shared_ptr<Expression>> tail) {
        std::shared_ptr<Expression> *slot = FirstDeep(stmts[i], visible);
        if (!slot)
            return 0;
        std::vector<std::shared_ptr<Expression> *> spine{slot};
        while (auto *child = SpineChild(*spine.back()))
            spine.push_back(child);
        const size_t chunk = std::clamp<size_t>(kRegisters - (std::min)(kRegisters, visible + kSpare), 8, kChunk);

        // the local lives to the end of the block, so no name read from here on may be captured by it
        std::unordered_set<std::string> names;
        CollectNames(std::span(stmts).subspan(i), tail, names);
        std::string name = "chain";
        for (int suffix = 1; names.contains(name); ++suffix)
            name = "chain" + std::to_string(suffix);
        const auto identifier = Fission::MakeShared<Identifier>(name);

        std::vector<std::shared_ptr<Statement>> prefix;
        for (size_t cut = spine.size() - 1 - chunk; cut > 0 && cut<spine.size(); cut = cut> chunk ? cut - chunk : 0) {
            auto &part = *spine[cut];
            if (prefix.empty())
                prefix.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<IdentifierExpressionNode>(identifier), part));
            else
                prefix.push_back(Fission::MakeShared<AssignmentStatementNode>(Fission::MakeShared<IdentifierExpressionNode>(identifier), part));
            part = Fission::MakeShared<IdentifierExpressionNode>(identifier);
        }
        stmts.insert(stmts.begin() + static_cast<std::ptrdiff_t>(i), prefix.begin(), prefix.end());
        return prefix.size();
    }

    // the first spine too deep for the registers left that the statement computes once, before it runs any other call
    static std::shared_ptr<Expression> *FirstDeep(const std::shared_ptr<Statement> &statement, const size_t visible) {
        if (!statement || statement->nodeKind == ASTNodeKind::WhileStatement || statement->nodeKind == ASTNodeKind::RepeatStatement ||
            statement->nodeKind == ASTNodeKind::FunctionDeclarationNode)
            return nullptr;
        std::shared_ptr<Expression> *found = nullptr;
        bool stopped = false;
        size_t taken = visible;
        const auto look = [&](std::shared_ptr<Expression> &slot) {
            if (!found && !stopped)
                stopped = !Look(slot, taken++, 0, true, found);
        };
        ForEachStatementExpression(statement, look);
        if (auto expression = AsExpression(statement);
            expression && (statement->nodeKind == ASTNodeKind::CallExpression || statement->nodeKind == ASTNodeKind::MethodCallExpression))
            look(expression);
        return found;
    }

    // whether what stands after `slot` still runs with nothing but reads and arithmetic ahead of it
    static bool Look(std::shared_ptr<Expression> &slot, const size_t taken, const int depth, const bool heads, std::shared_ptr<Expression> *&found) {
        if (!slot)
            return true;
        if (depth > 250)
            return false;
        if (heads) {
            size_t length = 1, spare = 0;
            for (auto *at = &slot, *child = SpineChild(slot); child; at = child, child = SpineChild(*child)) {
                ++length;
                spare = HoldsNothing(*at) ? spare : kSpare;
            }
            if (length > 8 && length + taken + spare > kRegisters) {
                found = &slot;
                return false;
            }
        }
        const auto next = [&](std::shared_ptr<Expression> &child, const size_t above, const bool head = true) {
            return Look(child, taken + above, depth + 1, head, found);
        };
        switch (slot->nodeKind) {
        case ASTNodeKind::CallExpression: {
            auto *call = static_cast<CallExpressionNode *>(slot.get());
            bool open = next(call->callee, 0);
            for (size_t at = 0; open && at < call->arguments.size(); ++at)
                open = next(call->arguments[at], at + 1);
            return false;
        }
        case ASTNodeKind::MethodCallExpression: {
            auto *call = static_cast<NameCallExpressionNode *>(slot.get());
            bool open = next(call->calledOn, 0);
            for (size_t at = 0; open && at < call->arguments.size(); ++at)
                open = next(call->arguments[at], at + 2);
            return false;
        }
        case ASTNodeKind::BinaryExpression:
        case ASTNodeKind::TableBinaryExpression: {
            auto *binary = static_cast<BinaryExpressionNode *>(slot.get());
            const bool spine = SpineChild(slot) != nullptr;
            return next(binary->left, 0, !spine) && binary->op != "and" && binary->op != "or" && next(binary->right, 1);
        }
        case ASTNodeKind::UnaryExpression:
            return next(static_cast<UnaryExpressionNode *>(slot.get())->operand, 0, false);
        case ASTNodeKind::MemberExpression: {
            auto *member = static_cast<MemberExpressionNode *>(slot.get());
            return next(member->table, 0, false) && next(member->key, 1);
        }
        case ASTNodeKind::IndexExpression: {
            auto *index = static_cast<IndexExpressionNode *>(slot.get());
            return next(index->left, 0, false) && next(index->right, 1);
        }
        case ASTNodeKind::IfExpression:
            next(static_cast<IfExpressionNode *>(slot.get())->condition, 0);
            return false;
        case ASTNodeKind::LiteralValue: {
            const auto table = AsLiteral<TableLiteralNode>(slot);
            for (size_t at = 0; table && at < table->expressions.size(); ++at)
                if (!next(table->expressions[at], 2))
                    return false;
            return true;
        }
        default:
            return true;
        }
    }

    // whether what a level of a spine adds to the one below takes no register
    static bool HoldsNothing(const std::shared_ptr<Expression> &level) {
        const auto *binary = NodeAs<BinaryExpressionNode>(level);
        const auto *member = NodeAs<MemberExpressionNode>(level);
        const auto *index = NodeAs<IndexExpressionNode>(level);
        const Expression *added = binary ? binary->right.get() : member ? member->key.get() : index ? index->right.get() : nullptr;
        return !added || added->nodeKind == ASTNodeKind::IdentifierExpression || added->nodeKind == ASTNodeKind::LiteralValue;
    }

    // the operand a node evaluates first (left-associative operators, prefix operators, indexed tables)
    static std::shared_ptr<Expression> *SpineChild(std::shared_ptr<Expression> &expression) {
        if (!expression)
            return nullptr;
        if (expression->nodeKind == ASTNodeKind::BinaryExpression) {
            auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            return binary->op == ".." || binary->op == "^" ? nullptr : &binary->left;
        }
        if (expression->nodeKind == ASTNodeKind::UnaryExpression)
            return &static_cast<UnaryExpressionNode *>(expression.get())->operand;
        if (expression->nodeKind == ASTNodeKind::MemberExpression) {
            auto *member = static_cast<MemberExpressionNode *>(expression.get());
            return member->table ? &member->table : nullptr;
        }
        if (expression->nodeKind == ASTNodeKind::IndexExpression)
            return &static_cast<IndexExpressionNode *>(expression.get())->left;
        return nullptr;
    }

    // iterative: the chains this pass exists for are deeper than the native stack allows recursing
    static void CollectNames(std::span<const std::shared_ptr<Statement>> statements, std::span<const std::shared_ptr<Expression>> tail, std::unordered_set<std::string> &names) {
        std::vector<std::shared_ptr<Statement>> statementsLeft(statements.begin(), statements.end());
        std::vector<std::shared_ptr<Expression>> expressionsLeft(tail.begin(), tail.end());
        const auto pushBody = [&](const std::shared_ptr<FunctionDeclarationNode> &function) {
            if (function->lpFunctionBody)
                statementsLeft.insert(statementsLeft.end(), function->lpFunctionBody->body.begin(), function->lpFunctionBody->body.end());
            if (!function->bIsLocalDeclaration || function->functionName.find_first_of(".:") != std::string::npos)
                names.insert(function->functionName.substr(0, function->functionName.find_first_of(".:")));
        };
        while (!statementsLeft.empty() || !expressionsLeft.empty()) {
            if (!expressionsLeft.empty()) {
                const auto expression = std::move(expressionsLeft.back());
                expressionsLeft.pop_back();
                if (!expression)
                    continue;
                if (const auto identifier = NodeCast<IdentifierExpressionNode>(expression); identifier && identifier->identifier)
                    names.insert(identifier->identifier->name);
                else if (const auto function = NodeCast<FunctionDeclarationNode>(expression))
                    pushBody(function);
                ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { expressionsLeft.push_back(child); });
                continue;
            }
            const auto statement = std::move(statementsLeft.back());
            statementsLeft.pop_back();
            if (!statement)
                continue;
            if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
                pushBody(function);
            ForEachStatementExpression(statement, [&](const std::shared_ptr<Expression> &expression) { expressionsLeft.push_back(expression); });
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { statementsLeft.insert(statementsLeft.end(), body.begin(), body.end()); });
        }
    }
};
