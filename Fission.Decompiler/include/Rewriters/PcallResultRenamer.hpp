// Names pcall and xpcall results `ok` and `result`, numbered past the names each function already spells.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

class PcallResultRenamer {
  public:
    // Runs once locals are declared: a register holds one after another.
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        Fission::ScopeMap map{statements};
        for (uint32_t id = 0; id < map.Functions().size(); ++id) {
            Fission::CheckDecompileDeadline();
            const auto &function = map.Functions()[id];
            if (function.node && !function.node->lpFunctionBody)
                continue;
            Results results;
            for (const auto &statement : function.node ? function.node->lpFunctionBody->body : statements)
                CollectResults(statement, results);
            for (const auto &[target, base, declares] : results) {
                const uint32_t binding = map.Of(target);
                if (binding == Fission::ScopeMap::kNone || !ScopeAwareRenamer::IsAutoName(map.Bindings()[binding].name))
                    continue;
                if (!declares && map.Bindings()[binding].writes != 1)
                    continue;
                if (const std::string to = Pick(map, {function.begin, function.end}, base); !to.empty())
                    map.Rename(binding, to);
            }
        }
    }

  private:
    struct Result {
        std::shared_ptr<Expression> target;
        const char *base;
        bool declares;
    };
    using Results = std::vector<Result>;

    static bool IsProtectedCall(const std::shared_ptr<Expression> &callee) {
        auto id = NodeCast<IdentifierExpressionNode>(callee);
        if (!id || !id->identifier)
            return false;
        const std::string &n = id->identifier->name;
        return n == "pcall" || n == "xpcall" || n == "ypcall";
    }

    static std::string Pick(const Fission::ScopeMap &map, const Fission::ScopeMap::Span &function, const std::string &base) {
        for (int number = 1; number < 1000; ++number)
            if (std::string name = number == 1 ? base : base + std::to_string(number); !map.Spells(name, function))
                return name;
        return "";
    }

    // the calls in this function's own blocks
    static void CollectResults(const std::shared_ptr<Statement> &statement, Results &out) {
        if (const auto *held = NodeAs<ExpressionStatementNode>(statement)) {
            if (const auto *call = NodeAs<CallExpressionNode>(held->expression); call && IsProtectedCall(call->callee)) {
                static constexpr const char *kBases[] = {"ok", "result"};
                for (size_t index = 0; index < std::min<size_t>(call->rets.size(), 2); ++index)
                    out.push_back({call->rets[index], kBases[index], call->bIsLocalDeclaration});
            }
            return;
        }
        if (const auto *declaration = NodeAs<VariableDeclarationNode>(statement)) {
            if (const auto *call = NodeAs<CallExpressionNode>(declaration->value); call && IsProtectedCall(call->callee))
                out.push_back({declaration->identifier, "ok", true});
            return;
        }
        if (const auto *assignment = NodeAs<AssignmentStatementNode>(statement)) {
            if (const auto *call = NodeAs<CallExpressionNode>(assignment->right); call && assignment->extraLeft.empty() && IsProtectedCall(call->callee))
                out.push_back({assignment->left, "ok", false});
            return;
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &inner : body)
                CollectResults(inner, out);
        });
    }
};
