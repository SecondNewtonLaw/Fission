// Removes `do ... end` lifetime blocks whose declared names stay confined to the block.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Effects.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/DeclarationHoister.hpp"

#include <boost/unordered/unordered_flat_map.hpp>

#include <algorithm>
#include <limits>
#include <functional>
#include <optional>
#include <unordered_set>
#include <memory>
#include <string>
#include <vector>

class ScopeBlockFlattener {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements, bool preserveInlinedRegions = true) {
        m_preserveInlinedRegions = preserveInlinedRegions;
        Process(statements, nullptr);
    }

  private:
    // Luau gives every local of a scope its own register and stops at 200; nesting and temporaries need the rest
    static constexpr size_t kMaxFlatLocals = 150;
    bool m_preserveInlinedRegions = true;
    // what each statement mentions (nullopt: any name); flattening only moves statements, so entries stay true
    DeclarationHoister::MentionCache m_mentions;
    static std::string DeclaredName(const std::shared_ptr<Statement> &statement) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier); identifier && identifier->identifier)
                return identifier->identifier->name;
        }
        if (const auto declaration = NodeCast<ClassDeclarationNode>(statement); declaration && declaration->bLocal)
            return declaration->className;
        return {};
    }

    static void CollectCallDeclarations(const std::shared_ptr<Statement> &statement, std::vector<std::string> &names) {
        const auto expression = NodeCast<ExpressionStatementNode>(statement);
        if (!expression)
            return;
        const auto collect = [&](const std::vector<std::shared_ptr<Expression>> &rets) {
            for (const auto &ret : rets)
                if (const auto identifier = NodeCast<IdentifierExpressionNode>(ret); identifier && identifier->identifier)
                    names.push_back(identifier->identifier->name);
        };
        if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
            collect(call->rets);
        else if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
            collect(call->rets);
    }

    static size_t LocalsOpened(const std::shared_ptr<Statement> &statement) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration ? 1 : 0;
        if (!DeclaredName(statement).empty())
            return 1;
        std::vector<std::string> calls;
        CollectCallDeclarations(statement, calls);
        return calls.size();
    }

    // the name `local x = f()` opens
    static std::string SingleResultName(const std::shared_ptr<Statement> &statement) {
        std::vector<std::string> results;
        CollectCallDeclarations(statement, results);
        return results.size() == 1 ? results.front() : std::string{};
    }

    static bool OpensSingleLocal(const std::shared_ptr<Statement> &statement) {
        if (NodeCast<VariableDeclarationNode>(statement) || !SingleResultName(statement).empty())
            return true;
        const auto function = NodeCast<FunctionDeclarationNode>(statement);
        return function && function->bIsLocalDeclaration;
    }

    static bool OpensNoLocal(const std::shared_ptr<Statement> &statement) {
        if (!statement || OpensSingleLocal(statement) || NodeCast<BlockStatementNode>(statement) ||
            NodeCast<ForNumericNode>(statement) || NodeCast<ForGeneralNode>(statement) ||
            NodeCast<WhileStatementNode>(statement) || NodeCast<RepeatStatementNode>(statement))
            return false;
        std::vector<std::string> calls;
        CollectCallDeclarations(statement, calls);
        bool none = calls.empty();
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) {
            none = none && std::ranges::all_of(body, [](const std::shared_ptr<Statement> &inner) { return OpensNoLocal(inner) || NodeCast<ReturnStatementNode>(inner); });
        });
        return none;
    }

    // `local name = value` whose value does not read the old binding
    static bool Redeclares(const std::shared_ptr<Statement> &statement, const std::string &name) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(statement))
            return function->bIsLocalDeclaration && function->functionName == name;
        if (const auto expression = NodeCast<ExpressionStatementNode>(statement); expression && SingleResultName(statement) == name)
            return !DeclarationHoister::ExpressionMentions(Fission::WithoutResults(expression->expression), name);
        const auto declaration = NodeCast<VariableDeclarationNode>(statement);
        return declaration && DeclaredName(statement) == name && !(declaration->value && DeclarationHoister::ExpressionMentions(declaration->value, name));
    }

    // one pass's scans, answered from what earlier scans of the pass already read: a statement's mentions are read in the
    // same order a plain scan reads them, since a block that is read only after it is flattened reads as empty
    struct PassIndex {
        using Names = DeclarationHoister::MentionCache::Names;
        explicit PassIndex(const size_t size) : read(size, nullptr) {}
        // statements still ahead are untouched, so the moved-out ones before do not matter
        const boost::unordered_flat_map<std::string, std::vector<size_t>> &Redeclared(const std::vector<std::shared_ptr<Statement>> &statements) {
            if (!redeclaredBuilt)
                for (size_t at = 0; at < statements.size(); ++at)
                    if (const auto &statement = statements[at]) {
                        const auto function = NodeCast<FunctionDeclarationNode>(statement);
                        std::string name = function ? function->functionName : DeclaredName(statement);
                        if (name.empty())
                            name = SingleResultName(statement);
                        if (!name.empty() && Redeclares(statement, name))
                            redeclaredAt[name].push_back(at);
                    }
            redeclaredBuilt = true;
            return redeclaredAt;
        }
        boost::unordered_flat_map<std::string, std::vector<size_t>> redeclaredAt;
        // keyed by the mention cache's name ids
        boost::unordered_flat_map<uint32_t, std::vector<size_t>> mentionsAt;
        bool redeclaredBuilt = false;
        std::vector<size_t> unknownAt;
        std::vector<const Names *> read;
        // statements past the block being checked are read up to here
        size_t frontier = 0;
        // flattened blocks, which stay in the list as husks: the first one mentioning each name, and those not read yet
        boost::unordered_flat_map<uint32_t, size_t> huskFirst;
        size_t huskUnknown = std::numeric_limits<size_t>::max();
        std::vector<size_t> unreadHusks;
        size_t unreadFront = 0;

        void AddHusk(const size_t at, const Names &names) {
            if (!names) {
                huskUnknown = std::min(huskUnknown, at);
                return;
            }
            for (const auto id : *names)
                if (const auto [it, inserted] = huskFirst.try_emplace(id, at); !inserted)
                    it->second = std::min(it->second, at);
        }
        void Flattened(const size_t at) {
            if (read[at])
                AddHusk(at, *read[at]);
            else
                unreadHusks.push_back(at);
        }
    };

    bool CanFlatten(
        const std::shared_ptr<BlockStatementNode> &block, const std::vector<std::shared_ptr<Statement>> &parent, size_t index,
        const std::shared_ptr<Expression> &tailExpr, PassIndex &pass
    ) {
        if (!block || !block->bEmitAsDoBlock)
            return false;
        for (const auto &statement : block->body) {
            const auto comment = NodeCast<CommentNode>(statement);
            if (m_preserveInlinedRegions && comment && comment->comment.find("inlined call") != std::string::npos)
                return false;
        }
        std::vector<std::string> declared;
        for (const auto &statement : block->body) {
            if (statement && statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->bIsLocalDeclaration && !function->functionName.empty())
                    declared.push_back(function->functionName);
                continue;
            }
            const std::string name = DeclaredName(statement);
            if (!name.empty())
                declared.push_back(name);
            CollectCallDeclarations(statement, declared);
        }
        if (declared.empty())
            return true;
        // O1+ hands a dead local's register to the next single `local`, which the block would push a register up; flattened,
        // the block's names only need to stay unread until a redeclaration rebinds them. Several dead locals hand theirs out
        // highest first, so only a lone one keeps its order.
        // statements that open no local of their own leave the freed register for the next one
        size_t next = index + 1;
        while (next < parent.size() && OpensNoLocal(parent[next]))
            ++next;
        const bool reusedNext = declared.size() == 1 && next < parent.size() && OpensSingleLocal(parent[next]);
        std::vector<size_t> rebound(declared.size(), parent.size());
        if (reusedNext) {
            const auto &redeclared = pass.Redeclared(parent);
            for (size_t k = 0; k < declared.size(); ++k)
                if (const auto found = redeclared.find(declared[k]); found != redeclared.end())
                    if (const auto it = std::ranges::upper_bound(found->second, index); it != found->second.end())
                        rebound[k] = *it;
        }
        const size_t reach = std::ranges::max(rebound);
        const auto hits = [&](const size_t at, const PassIndex::Names &mentioned) {
            for (size_t k = 0; k < declared.size(); ++k)
                if (at < rebound[k] && m_mentions.Holds(mentioned, declared[k]))
                    return true;
            return false;
        };
        constexpr size_t none = std::numeric_limits<size_t>::max();
        // before the block only flattened husks are left; nothing bounds a name there
        if (!reusedNext) {
            size_t first = pass.huskUnknown;
            for (const auto &name : declared)
                if (const auto id = m_mentions.Find(name))
                    if (const auto found = pass.huskFirst.find(*id); found != pass.huskFirst.end())
                        first = std::min(first, found->second);
            while (pass.unreadFront < pass.unreadHusks.size() && pass.unreadHusks[pass.unreadFront] < first) {
                const size_t at = pass.unreadHusks[pass.unreadFront++];
                const auto &mentioned = m_mentions.Of(parent[at]);
                pass.AddHusk(at, mentioned);
                if (hits(at, mentioned)) {
                    first = at;
                    break;
                }
            }
            if (first != none)
                return false;
        }
        for (size_t k = 0; k < declared.size(); ++k)
            if (const auto id = m_mentions.Find(declared[k]))
                if (const auto found = pass.mentionsAt.find(*id); found != pass.mentionsAt.end())
                    if (const auto it = std::ranges::upper_bound(found->second, index); it != found->second.end() && *it < rebound[k])
                        return false;
        if (const auto it = std::ranges::upper_bound(pass.unknownAt, index); it != pass.unknownAt.end() && *it < reach)
            return false;
        for (size_t other = std::max(pass.frontier, index + 1); other < parent.size(); ++other) {
            pass.frontier = other + 1;
            if (!parent[other])
                continue;
            const auto &mentioned = m_mentions.Of(parent[other]);
            pass.read[other] = &mentioned;
            if (!mentioned)
                pass.unknownAt.push_back(other);
            else
                for (const auto id : *mentioned)
                    pass.mentionsAt[id].push_back(other);
            if (hits(other, mentioned))
                return false;
        }
        if (tailExpr)
            for (const std::string &name : declared)
                if (DeclarationHoister::ExpressionMentions(tailExpr, name))
                    return false;
        return true;
    }

    void Process(std::vector<std::shared_ptr<Statement>> &statements, const std::shared_ptr<Expression> &tailExpr) {
        std::function<void(const std::shared_ptr<Expression> &)> processExpression;
        processExpression = [&](const std::shared_ptr<Expression> &expression) {
            if (!expression)
                return;
            if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(expression);
                if (function->lpFunctionBody)
                    Process(function->lpFunctionBody->body, nullptr);
                return;
            }
            ForEachSubExpression(expression, processExpression);
        };

        for (const auto &statement : statements) {
            if (!statement)
                continue;
            if (statement->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
                const auto function = std::static_pointer_cast<FunctionDeclarationNode>(statement);
                if (function->lpFunctionBody)
                    Process(function->lpFunctionBody->body, nullptr);
                continue;
            }
            if (statement->nodeKind == ASTNodeKind::RepeatStatement) {
                // The until condition shares the body scope and is not part of this list.
                if (const auto repeat = std::static_pointer_cast<RepeatStatementNode>(statement); repeat->body)
                    Process(repeat->body->body, repeat->condition);
                continue;
            }
            ForEachStatementExpression(statement, processExpression);
            ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { Process(body, nullptr); });
        }

        // flattening a block can expose the `local` that lets the block before it flatten
        // ponytail: bounded passes, a reverse in-place splice if long block chains ever matter
        bool changed = true;
        for (int pass = 0; changed && pass < 8; ++pass) {
            changed = false;
            std::vector<std::shared_ptr<Statement>> flattened;
            flattened.reserve(statements.size());
            PassIndex scans(statements.size());
            size_t locals = 0;
            for (const auto &statement : statements)
                if (!NodeCast<BlockStatementNode>(statement))
                    locals += LocalsOpened(statement);
            for (size_t index = 0; index < statements.size(); ++index) {
                const auto block = NodeCast<BlockStatementNode>(statements[index]);
                if (block && CanFlatten(block, statements, index, tailExpr, scans)) {
                    size_t opened = 0;
                    for (const auto &child : block->body)
                        opened += LocalsOpened(child);
                    if (locals + opened <= kMaxFlatLocals) {
                        locals += opened;
                        for (auto &child : block->body)
                            flattened.push_back(std::move(child));
                        scans.Flattened(index);
                        changed = true;
                        continue;
                    }
                }
                flattened.push_back(std::move(statements[index]));
            }
            statements = std::move(flattened);
        }
    }
};
