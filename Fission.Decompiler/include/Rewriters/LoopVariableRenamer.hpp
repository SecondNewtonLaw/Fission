// Names loop variables by convention, each clear of every name that is visible at the loop or spelled inside it.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

class LoopVariableRenamer {
  public:
    using SplitNames = std::unordered_map<std::string, std::string>;

    // `splitNames` maps names split off a register name to the name they take back later
    explicit LoopVariableRenamer(const SplitNames *splitNames = nullptr) {
        if (splitNames)
            for (const auto &[fresh, original] : *splitNames)
                m_splitFrom[original].push_back(fresh);
    }

    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        auto map = ScopeAwareRenamer::Resolve(statements);
        // an outer loop comes before the loops in it, so it picks first
        for (const auto &loop : map.Loops()) {
            Fission::CheckDecompileDeadline();
            if (loop.node->nodeKind == ASTNodeKind::ForNumeric)
                NameNumeric(map, static_cast<const ForNumericNode &>(*loop.node), {loop.begin, loop.end});
            else if (loop.node->nodeKind == ASTNodeKind::ForGeneral)
                NameGeneric(map, static_cast<const ForGeneralNode &>(*loop.node), {loop.begin, loop.end});
        }
    }

  private:
    // by register name, the names split off it
    std::unordered_map<std::string, std::vector<std::string>> m_splitFrom;

    // The lifter's loop-var auto-names: `i_<digits>` (numeric) and `v<digits>[_<digits>]` (generic).
    static bool IsLoopAutoName(const std::string &s) {
        if (s.size() >= 3 && s.starts_with("i_"))
            return std::ranges::all_of(s.begin() + 2, s.end(), [](char c) { return std::isdigit(static_cast<unsigned char>(c)) != 0; });
        return !ScopeAwareRenamer::IsCapturedPlaceholder(s) && ScopeAwareRenamer::IsAutoName(s);
    }

    static bool IsAutoNamed(const Fission::ScopeMap &map, uint32_t variable) {
        if (variable == Fission::ScopeMap::kNone || map.Bindings()[variable].uncertain)
            return false;
        const auto &name = map.Bindings()[variable].name;
        return IsLoopAutoName(name) || ScopeAwareRenamer::IsCapturedPlaceholder(name);
    }

    [[nodiscard]] bool Free(const Fission::ScopeMap &map, const std::string &name, const Fission::ScopeMap::Span &loop) const {
        if (map.ResolveAt(name, loop.begin) != Fission::ScopeMap::kNone || map.Spells(name, loop))
            return false;
        const auto split = m_splitFrom.find(name);
        return split == m_splitFrom.end() || std::ranges::none_of(split->second, [&](const std::string &fresh) { return map.Spells(fresh, loop); });
    }

    void NameNumeric(Fission::ScopeMap &map, const ForNumericNode &node, const Fission::ScopeMap::Span &loop) const {
        const uint32_t variable = map.Of(node.loopVariable);
        if (!IsAutoNamed(map, variable))
            return;
        // i through n, then with a number
        for (int number = 1; number < 1000; ++number)
            for (const char letter : {'i', 'j', 'k', 'l', 'm', 'n'})
                if (const std::string name = number == 1 ? std::string{letter} : letter + std::to_string(number);
                    Free(map, name, loop) && map.Rename(variable, name))
                    return;
    }

    void NameGeneric(Fission::ScopeMap &map, const ForGeneralNode &node, const Fission::ScopeMap::Span &loop) const {
        const size_t count = node.loopVariables.size();
        const bool overArray = IsCallTo(node.generator, "ipairs");
        const std::string element = ElementOf(node.generator);
        for (size_t index = 0; index < count; ++index) {
            const uint32_t variable = map.Of(node.loopVariables[index]);
            if (!IsAutoNamed(map, variable))
                continue;
            // a key the body never reads
            if (index == 0 && count > 1 && map.Bindings()[variable].occurrences.size() == 1 && !map.Spells("_", loop) && map.Rename(variable, "_"))
                continue;
            if (index == 1 && !element.empty() && !ScopeAwareRenamer::IsBuiltinGlobal(element) && Free(map, element, loop) && map.Rename(variable, element))
                continue;
            std::string base = "v";
            if (index == 0 && count > 1)
                base = overArray ? "i" : "k";
            else if (index > 1)
                base += std::to_string(index);
            for (int number = 1; number < 1000; ++number)
                if (const std::string name = number == 1 ? base : base + std::to_string(number); Free(map, name, loop) && map.Rename(variable, name))
                    break;
        }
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
};
