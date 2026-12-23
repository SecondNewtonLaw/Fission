// Names constructor results from the constructed type or Instance class string.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Rewriters/ChildLookupRenamer.hpp"
#include "Rewriters/RequireRenamer.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <cctype>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

class ConstructorResultRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) { ScopeAwareRenamer::Run(statements, Detect); }

    static std::vector<std::pair<std::string, std::string>> Detect(const std::vector<std::shared_ptr<Statement>> &scope) { return Named(scope, false); }

    // A plain value's type says less than the field it goes to, so those are named after everything else.
    static std::vector<std::pair<std::string, std::string>> DetectPlainValues(const std::vector<std::shared_ptr<Statement>> &scope) {
        return Named(scope, true);
    }

  private:
    static std::vector<std::pair<std::string, std::string>> Named(const std::vector<std::shared_ptr<Statement>> &scope, bool plain) {
        static const std::unordered_set<std::string_view> kPlainValues = {
            "CFrame", "Color3", "Vector2", "Vector3", "UDim", "UDim2", "NumberRange", "NumberSequence", "ColorSequence", "BrickColor",
        };
        return ScopeAwareRenamer::FromValues(scope, [&](const std::shared_ptr<Expression> &value) -> std::string {
            const std::string type = Constructed(value);
            if (type.empty() || kPlainValues.contains(type) != plain)
                return "";
            // `random` is a global
            return type == "Random" ? "rng" : ScopeAwareRenamer::LowerFirst(type);
        });
    }

    // `new`, or a `from<Upper>...` factory (`fromRGB`, `fromMatrix`, ...).
    static bool IsConstructorMethod(const std::string &m) {
        if (m == "new")
            return true;
        return m.size() > 4 && m.compare(0, 4, "from") == 0 && std::isupper(static_cast<unsigned char>(m[4]));
    }

    // The type `Type.new(...)`, `Type.from*(...)`, `Instance.new("Type")` or `require(path.Type).new(...)` makes one of.
    static std::string Constructed(const std::shared_ptr<Expression> &value) {
        const auto call = NodeCast<CallExpressionNode>(value);
        const auto member = call ? NodeCast<MemberExpressionNode>(call->callee) : nullptr;
        const auto key = member ? AsLiteral<StringLiteralNode>(member->key) : nullptr;
        if (!key || !IsConstructorMethod(key->value))
            return "";
        const auto base = NodeCast<IdentifierExpressionNode>(member->table);
        if (!base) {
            const std::string child = ChildLookupRenamer::ModuleName(member->table);
            return child.empty() ? RequireRenamer::ModuleName(member->table) : child;
        }
        if (!base->identifier || base->identifier->name.empty() || !std::isupper(static_cast<unsigned char>(base->identifier->name[0])))
            return "";
        if (base->identifier->name == "Instance" && key->value == "new" && !call->arguments.empty())
            if (const auto type = AsLiteral<StringLiteralNode>(call->arguments[0]); type && ScopeAwareRenamer::IsBareIdentifier(type->value))
                return type->value;
        return base->identifier->name;
    }
};
