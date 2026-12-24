// Numbers each binding that would hide a visible one of the same name (`x` -> `x_2`), or a global read where the binding is in scope.
#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "Rewriters/ScopeAwareRenamer.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

class ShadowRenamer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &root) {
        auto map = ScopeAwareRenamer::Resolve(root);
        m_last.clear();
        for (uint32_t binding = 0; binding < map.Bindings().size(); ++binding)
            if (IsNumbered(map, binding) && HidesOther(map, binding))
                Number(map, binding);
        for (const uint32_t index : map.HiddenGlobals()) {
            const auto &global = map.Occurrences()[index];
            for (uint32_t hiding = map.ResolveAt(map.NameOf(global), global.at); hiding != Fission::ScopeMap::kNone;
                 hiding = map.ResolveAt(map.NameOf(global), global.at))
                if (!IsNumbered(map, hiding) || IsGlobalItself(map, hiding) || !Number(map, hiding))
                    break;
        }
    }

  private:
    // per name, the binding numbered last and its number: every lower number is taken wherever that binding is visible
    boost::unordered_flat_map<std::string, std::pair<uint32_t, int>> m_last;

    static bool IsNumbered(const Fission::ScopeMap &map, uint32_t binding) {
        using Kind = Fission::ScopeMap::BindingKind;
        const auto &variable = map.Bindings()[binding];
        // `_` is the discard: nested loops each declare their own
        return variable.kind != Kind::Self && variable.kind != Kind::Class && variable.name != "_";
    }

    static std::string Printed(const std::string &name) { return name.starts_with(kReservedNamePrefix) ? name.substr(kReservedNamePrefix.size()) : name; }

    static bool Visible(const Fission::ScopeMap &map, const std::string &name, uint32_t point) {
        for (uint32_t at = map.ResolveAt(name, point); at != Fission::ScopeMap::kNone; at = map.Bindings()[at].outer)
            if (map.Bindings()[at].kind != Fission::ScopeMap::BindingKind::Self)
                return true;
        return false;
    }

    static bool HidesOther(const Fission::ScopeMap &map, uint32_t binding) {
        const auto &variable = map.Bindings()[binding];
        const std::string printed = Printed(variable.name);
        if (Visible(map, printed, variable.begin) || Visible(map, std::string{kReservedNamePrefix} + printed, variable.begin))
            return true;
        // a name nothing declares, under the reserved form of which this one hides
        return printed != variable.name && map.AnyNamed(printed, {variable.begin, variable.end}, [](const Fission::ScopeMap::Occurrence &occurrence) {
            return occurrence.binding == Fission::ScopeMap::kNone;
        });
    }

    // a declaration sharing the identifier of the global it was made from: its reads carry the mark too
    static bool IsGlobalItself(const Fission::ScopeMap &map, uint32_t binding) {
        const auto *node = map.Occurrences()[map.Bindings()[binding].occurrences.front()].node;
        return node && node->nodeKind == ASTNodeKind::IdentifierExpression && static_cast<const IdentifierExpressionNode *>(node)->identifier->bIsGlobal;
    }

    bool Number(Fission::ScopeMap &map, uint32_t binding) {
        const auto &variable = map.Bindings()[binding];
        if (variable.uncertain || variable.exported)
            return false;
        const std::string name = variable.name;
        const auto statement = variable.declaration ? map.SpanOf(variable.declaration) : std::nullopt;
        // what the declaration itself reads counts as well: `local x_2 = x_2` is no better
        const Fission::ScopeMap::Span region{statement ? std::min(statement->begin, variable.begin) : variable.begin, variable.end};
        const auto free = [&](const std::string &candidate) { return !Visible(map, candidate, variable.begin) && !map.Spells(candidate, region); };
        const auto last = m_last.find(name);
        const bool within = last != m_last.end() && map.Bindings()[last->second.first].begin < variable.begin &&
                            variable.begin < map.Bindings()[last->second.first].end;
        int number = within ? last->second.second + 1 : 2;
        const auto candidate = [&] { return name + "_" + std::to_string(number); };
        while (!free(Printed(candidate())) || !free(std::string{kReservedNamePrefix} + Printed(candidate())))
            ++number;
        m_last.insert_or_assign(name, std::pair{binding, number});
        return map.Rename(binding, candidate());
    }
};

// Gives a numbered name (`save_2`) back the spelling the debug info records (`save`) where nothing it would hide is read.
class RecordedNameRestorer {
  public:
    explicit RecordedNameRestorer(boost::unordered_flat_set<std::string_view> recorded) : m_recorded(std::move(recorded)) {}

    // the debug info records `name`, numbered or not
    bool Spells(std::string_view name) const { return name.starts_with(kReservedNamePrefix) || m_recorded.contains(name) || !RecordedFor(name).empty(); }

    void Run(std::vector<std::shared_ptr<Statement>> &root) const {
        if (m_recorded.empty())
            return;
        Fission::ScopeMap map{root};
        for (uint32_t binding = 0; binding < map.Bindings().size(); ++binding) {
            const auto &variable = map.Bindings()[binding];
            if (m_recorded.contains(variable.name))
                continue;
            // the author hid the outer variable of that name too
            if (const auto name = RecordedFor(variable.name); !name.empty())
                map.Rename(binding, name, true);
        }
    }

  private:
    boost::unordered_flat_set<std::string_view> m_recorded;

    std::string RecordedFor(std::string_view name) const {
        while (true) {
            const auto digits = name.find_last_not_of("0123456789");
            if (digits == std::string_view::npos || digits == 0 || digits + 1 == name.size() || name[digits] != '_')
                return {};
            name = name.substr(0, digits);
            if (m_recorded.contains(name))
                return std::string{name};
        }
    }
};
