// Names what a call gives back after the noun its verb takes (`GetItem`, `createItem`).

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

class GetterRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) {
        return ScopeAwareRenamer::FromValues(scope, [](const std::shared_ptr<Expression> &value) { return Noun(Called(value)); });
    }

  private:
    // `GetItem`, `find_item`, `CreateItemAsync` -> `item`; "" when the name is not a verb and what it gives back.
    static std::string Noun(std::string name) {
        static constexpr std::string_view kVerbs[] = {
            "get",  "find",   "fetch",  "load",  "create", "build", "compute", "calculate", "resolve",
            "pick", "choose", "select", "parse", "make",   "new",   "decode",  "extract",   "ensure",
        };
        static const std::unordered_map<std::string_view, std::string_view> kEngineResults = {
            {"LoadAnimation", "animationTrack"}, {"Raycast", "raycastResult"},   {"Blockcast", "raycastResult"},
            {"Spherecast", "raycastResult"},     {"Shapecast", "raycastResult"},
        };
        if (const auto known = kEngineResults.find(name); known != kEngineResults.end())
            return std::string{known->second};
        if (name.ends_with("Async"))
            name.resize(name.size() - 5);
        for (const std::string_view verb : kVerbs)
            if (const size_t noun = verb.size() + (name.size() > verb.size() && name[verb.size()] == '_' ? 1 : 0);
                name.size() > noun && (noun > verb.size() || std::isupper(static_cast<unsigned char>(name[noun]))) &&
                std::tolower(static_cast<unsigned char>(name[0])) == verb[0] && std::string_view{name}.substr(1, verb.size() - 1) == verb.substr(1))
                return name.starts_with("FindFirst") ? "" : ScopeAwareRenamer::LowerFirst(name.substr(noun));
        return "";
    }

    // the name of the function or method a call calls
    static std::string Called(const std::shared_ptr<Expression> &value) {
        std::shared_ptr<Expression> callee;
        if (const auto method = NodeCast<NameCallExpressionNode>(value))
            callee = method->callWhat;
        else if (const auto call = NodeCast<CallExpressionNode>(value))
            callee = call->callee;
        if (const auto member = NodeCast<MemberExpressionNode>(callee))
            if (const auto key = AsLiteral<StringLiteralNode>(member->key))
                return key->value;
        const auto id = NodeCast<IdentifierExpressionNode>(callee);
        return id && id->identifier ? id->identifier->name : "";
    }
};
