// Names locals from their sole property-read value source.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

class PropertyRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        // Count every value source per name within this scope (descending
        // blocks/loops/ifs but not nested functions), remembering the leaf
        // when the source is a property read.
        std::unordered_map<std::string, int> srcCount;
        std::unordered_map<std::string, std::pair<bool, std::string>> srcInfo; // name -> (isPropertyRead, leaf)
        for (const auto &s : scope)
            ScanSources(s, srcCount, srcInfo);

        std::vector<std::pair<std::string, std::string>> candidates;
        for (const auto &[name, count] : srcCount) {
            if (count != 1)
                continue; // reassigned / re-bound -> name would mislead
            auto it = srcInfo.find(name);
            if (it == srcInfo.end() || !it->second.first || it->second.second.empty())
                continue;
            candidates.emplace_back(name, it->second.second);
        }
        return candidates;
    }

  private:
    static std::string Decapitalize(const std::string &s) {
        if (s.empty())
            return s;
        std::string r = s;
        r[0] = static_cast<char>(std::tolower(static_cast<unsigned char>(r[0])));
        return r;
    }

    // (isPropertyRead, decapitalized leaf) for a value expression.
    static std::pair<bool, std::string> PropLeaf(const std::shared_ptr<Expression> &value) {
        const auto leaf = [](const std::string &key) {
            const std::string constant = ScopeAwareRenamer::CamelFromConstant(key);
            return constant.empty() ? Decapitalize(key) : constant;
        };
        if (auto mem = NodeCast<MemberExpressionNode>(value)) {
            if (auto key = AsLiteral<StringLiteralNode>(mem->key))
                return {true, leaf(key->value)};
        }
        if (auto idx = NodeCast<IndexExpressionNode>(value)) {
            if (auto key = AsLiteral<StringLiteralNode>(idx->right))
                return {true, leaf(key->value)};
        }
        return {false, ""};
    }

    static void Bump(
        const std::string &name, const std::pair<bool, std::string> &info, std::unordered_map<std::string, int> &srcCount,
        std::unordered_map<std::string, std::pair<bool, std::string>> &srcInfo
    ) {
        srcCount[name]++;
        srcInfo[name] = info;
    }

    static void ScanSources(
        const std::shared_ptr<Statement> &stmt, std::unordered_map<std::string, int> &srcCount,
        std::unordered_map<std::string, std::pair<bool, std::string>> &srcInfo
    ) {
        if (!stmt)
            return;
        if (auto es = NodeCast<ExpressionStatementNode>(stmt)) {
            // call-result locals are value sources too (never property reads).
            if (auto call = NodeCast<CallExpressionNode>(es->expression); call && call->bIsLocalDeclaration) {
                for (const auto &r : call->rets)
                    if (auto id = NodeCast<IdentifierExpressionNode>(r); id && id->identifier)
                        Bump(id->identifier->name, {false, ""}, srcCount, srcInfo);
            } else if (auto nc = NodeCast<NameCallExpressionNode>(es->expression); nc && nc->bIsLocalDeclaration) {
                for (const auto &r : nc->rets)
                    if (auto id = NodeCast<IdentifierExpressionNode>(r); id && id->identifier)
                        Bump(id->identifier->name, {false, ""}, srcCount, srcInfo);
            }
            return;
        }
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            if (decl->value)
                if (auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier)
                    Bump(id->identifier->name, PropLeaf(decl->value), srcCount, srcInfo);
            return;
        }
        if (auto asn = NodeCast<AssignmentStatementNode>(stmt)) {
            if (auto id = NodeCast<IdentifierExpressionNode>(asn->left); id && id->identifier)
                Bump(id->identifier->name, PropLeaf(asn->right), srcCount, srcInfo);
            return;
        }
        // a FunctionDeclaration is a new scope, handled by the engine's recursion
        ForEachChildBlock(stmt, [&](const std::vector<std::shared_ptr<Statement>> &body) {
            for (const auto &s : body)
                ScanSources(s, srcCount, srcInfo);
        });
    }
};
