// Applies detector-proposed names to variables, each checked against every place that would take it for another variable's.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Scopes.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "LuauIdentifiers.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cctype>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ScopeAwareRenamer {
  public:
    using Statements = std::vector<std::shared_ptr<Statement>>;
    using Candidates = std::vector<std::pair<std::string, std::string>>;

    // Returns (current name, new name) candidates for variables declared in `scope`, a function's body.
    using Detector = std::function<Candidates(const Statements &)>;

    struct Pass {
        Detector detect;
        // a parameter may take a proposed name as well; off for passes naming a local after where it is stored
        bool includeParams = false;
    };

    // a variable of such a name keeps it
    using Keep = std::function<bool(std::string_view)>;

    // The map tells names apart by node, so each place gets a node of its own first.
    static Fission::ScopeMap Resolve(Statements &root) {
        Unshare(root, NextVisitStamp());
        return Fission::ScopeMap{root};
    }

    static void Run(Statements &root, const Detector &detect, bool includeParams = false) {
        const Pass pass{detect, includeParams};
        Run(root, std::span{&pass, 1});
    }

    static void Run(Statements &root, std::span<const Pass> passes, const Keep &keep = {}) {
        auto map = Resolve(root);
        Run(root, map, passes, keep);
    }

    // Applies each pass in order to a function before the functions nested in it, so one walk serves them all.
    static void Run(const Statements &root, Fission::ScopeMap &map, std::span<const Pass> passes, const Keep &keep = {}) {
        std::optional<NameIndex> index; // built only if some function has candidates
        for (uint32_t function = 0; function < map.Functions().size(); ++function) {
            Fission::CheckDecompileDeadline();
            const auto &scope = map.Functions()[function];
            if (scope.node && !scope.node->lpFunctionBody)
                continue;
            const Statements &body = scope.node ? scope.node->lpFunctionBody->body : root;
            for (const auto &pass : passes) {
                const Candidates candidates = pass.detect(body);
                if (candidates.empty())
                    continue;
                if (!index)
                    index.emplace(map);
                Name(
                    map, function, {scope.begin, scope.end}, candidates, pass.includeParams,
                    [&](const std::string &name, uint32_t binding) { return index->Taken(map, name, binding); },
                    [&](const std::string &name) { index->Claim(name, function); }, keep
                );
            }
        }
    }

    // Gives the variables `function` declares between two points the names proposed for them. A current name that means more than one
    // variable there says nothing about any of them. `taken(name, binding)` tells a name not to give, `claim(name)` hears of each given.
    template <class Taken, class Claim>
    static void Name(
        Fission::ScopeMap &map, uint32_t function, const Fission::ScopeMap::Span &span, const Candidates &candidates, bool includeParams, const Taken &taken,
        const Claim &claim, const Keep &keep = {}
    ) {
        using Kind = Fission::ScopeMap::BindingKind;
        std::vector<std::pair<uint32_t, const std::string *>> proposed;
        for (const auto &[current, leaf] : candidates) {
            if (!Fission::IsValidLuauIdentifier(leaf) || IsBuiltinGlobal(leaf) || (keep && keep(current)))
                continue;
            const uint32_t binding = SoleMeaning(map, current, function, span);
            if (binding == Fission::ScopeMap::kNone)
                continue;
            const Kind kind = map.Bindings()[binding].kind;
            if (kind != Kind::Self && kind != Kind::Class && (kind != Kind::Parameter || includeParams))
                proposed.emplace_back(binding, &leaf);
        }
        // variables after one name are numbered in declaration order
        std::ranges::stable_sort(proposed, {}, [](const auto &proposal) { return proposal.first; });
        boost::unordered_flat_set<uint32_t> named;
        for (const auto &[binding, leaf] : proposed) {
            if (named.contains(binding))
                continue;
            if (map.Bindings()[binding].name == *leaf) {
                named.insert(binding);
                continue;
            }
            std::string name = *leaf;
            // a numbered `v` spells a register's name
            for (int number = 2; *leaf != "v" && number <= kNumberedNames && taken(name, binding); ++number)
                name = *leaf + (std::isdigit(static_cast<unsigned char>(leaf->back())) ? "_" : "") + std::to_string(number);
            if (taken(name, binding) || !map.Rename(binding, name))
                continue;
            named.insert(binding);
            claim(name);
        }
    }

    // Calls `visit(name, value, declares)` for each generated name a body gives one value, its nested blocks included.
    template <typename Visit> static void ForEachValue(const Statements &scope, Visit &&visit) {
        const auto give = [&](const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &value, bool declares) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(target); id && id->identifier && value && IsGeneratedName(id->identifier->name))
                visit(id->identifier->name, value, declares);
        };
        for (const auto &statement : scope) {
            if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                give(declaration->identifier, declaration->value, true);
            } else if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
                if (assignment->extraLeft.empty())
                    give(assignment->left, assignment->right, false);
            } else if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
                if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->rets.size() == 1)
                    give(call->rets[0], call, call->bIsLocalDeclaration);
                else if (const auto method = NodeCast<NameCallExpressionNode>(expression->expression); method && method->rets.size() == 1)
                    give(method->rets[0], method, method->bIsLocalDeclaration);
            } else if (statement) {
                ForEachChildBlock(statement, [&](const Statements &body) { ForEachValue(body, visit); });
            }
        }
    }

    // what a statement sets to one value
    static std::shared_ptr<Expression> Target(const std::shared_ptr<Statement> &statement) {
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement))
            return assignment->left;
        const auto held = NodeCast<ExpressionStatementNode>(statement);
        const auto call = held ? NodeCast<CallExpressionNode>(held->expression) : nullptr;
        const auto method = held ? NodeCast<NameCallExpressionNode>(held->expression) : nullptr;
        return call && call->rets.size() == 1 ? call->rets[0] : method && method->rets.size() == 1 ? method->rets[0] : nullptr;
    }

    // Collects each name a block tests by itself and then sets, as `x = a and b` spelled out does: `x = a; if x then x = b end`.
    static void CollectChained(const Statements &scope, std::unordered_set<std::string> &names) {
        for (const auto &statement : scope) {
            if (const auto branch = NodeCast<IfStatementNode>(statement); branch && branch->thenBranch) {
                const auto tested = NodeCast<IdentifierExpressionNode>(branch->condition);
                if (tested && tested->identifier)
                    for (const auto &inner : branch->thenBranch->body)
                        if (const auto set = NodeCast<IdentifierExpressionNode>(Target(inner));
                            set && set->identifier && set->identifier->name == tested->identifier->name)
                            names.insert(set->identifier->name);
            }
            if (statement)
                ForEachChildBlock(statement, [&](const Statements &body) { CollectChained(body, names); });
        }
    }

    // what a test asks about: `x`, `x ~= nil`, `type(x) == "table"`
    static std::shared_ptr<Expression> TestedIn(const std::shared_ptr<Expression> &test) {
        const auto comparison = NodeCast<BinaryExpressionNode>(test);
        const auto asked = comparison ? comparison->left : test;
        const auto call = comparison ? NodeCast<CallExpressionNode>(asked) : nullptr;
        const std::string function = call && call->arguments.size() == 1 ? PathOf(call->callee) : std::string{};
        return function == "type" || function == "typeof" ? call->arguments.front() : asked;
    }

    // What a variable given `value` holds unless that is missing: `value or fallback`, `owner and owner.field`.
    static std::shared_ptr<Expression> Held(std::shared_ptr<Expression> value) {
        while (const auto binary = NodeCast<BinaryExpressionNode>(value)) {
            if (binary->op == "or") {
                // of two fields neither is the other's fallback
                const std::string one = PathOf(binary->left), other = PathOf(binary->right);
                if (!one.empty() && other.find('.') != std::string::npos && one.substr(one.rfind('.') + 1) != other.substr(other.rfind('.') + 1))
                    break;
                value = binary->left;
                continue;
            }
            if (binary->op != "and")
                break;
            bool guards = NodeCast<CallExpressionNode>(binary->right) || NodeCast<NameCallExpressionNode>(binary->right);
            const std::string held = guards ? std::string{} : PathOf(Held(binary->right));
            // any test ahead of it may be the one for its owner: `owner and owner:IsA(kind) and owner.field`
            for (auto tested = binary->left; tested && !guards && !held.empty();) {
                const auto both = NodeCast<BinaryExpressionNode>(tested);
                const bool chained = both && both->op == "and";
                const std::string owner = PathOf(TestedIn(chained ? both->right : tested));
                guards = !owner.empty() && held.starts_with(owner + ".");
                tested = chained ? both->left : nullptr;
            }
            if (!guards)
                break;
            value = binary->right;
        }
        return value;
    }

    // Names each local after its value as `nameOf(value)` has it, "" being no name. A declaration's own value decides unless it is a
    // literal without a name, otherwise those with a name must agree; with `sole` a value without a name, unless nil, rules the local out.
    template <typename NameOf> static Candidates FromValues(const Statements &scope, NameOf &&nameOf, bool sole = false) {
        struct Named {
            std::string leaf;
            bool declared = false;
        };
        std::unordered_map<std::string, Named> byName;
        std::vector<std::string> order;
        std::unordered_set<std::string> chained;
        if (sole)
            CollectChained(scope, chained);
        ForEachValue(scope, [&](const std::string &name, const std::shared_ptr<Expression> &value, bool declares) {
            // a bound yet to be narrowed says as little as nil
            const auto negated = NodeCast<UnaryExpressionNode>(value);
            if (AsLiteral<NilLiteralNode>(value) || PathOf(negated ? negated->operand : value) == "math.huge")
                return;
            std::string leaf = nameOf(Held(value));
            if (leaf.empty() && !sole && (!declares || value->nodeKind == ASTNodeKind::LiteralValue))
                return;
            const auto [entry, fresh] = byName.try_emplace(name, Named{leaf, declares && (!sole || (!leaf.empty() && !chained.contains(name)))});
            if (fresh)
                order.push_back(name);
            else if (!entry->second.declared && entry->second.leaf != leaf)
                entry->second.leaf.clear();
        });
        Candidates candidates;
        for (const auto &name : order)
            if (const std::string &leaf = byName.at(name).leaf; !leaf.empty())
                candidates.emplace_back(name, leaf);
        return candidates;
    }

    static void PruneStaleRenameComments(Statements &root) {
        const Fission::ScopeMap map{root};
        std::vector<boost::unordered_flat_set<std::string>> declared(map.Functions().size());
        for (const auto &binding : map.Bindings())
            if (binding.kind != Fission::ScopeMap::BindingKind::Self)
                declared[binding.function].insert(binding.name);
        static constexpr std::string_view prefix = "Fission: INFO: binding '";
        for (uint32_t function = 0; function < map.Functions().size(); ++function) {
            const auto *node = map.Functions()[function].node;
            if (node && !node->lpFunctionBody)
                continue;
            std::erase_if(node ? node->lpFunctionBody->body : root, [&](const std::shared_ptr<Statement> &statement) {
                const auto comment = NodeCast<CommentNode>(statement);
                if (!comment || !comment->bIsInformational || !comment->comment.starts_with(prefix))
                    return false;
                const auto end = comment->comment.find('\'', prefix.size());
                return end != std::string::npos && !declared[function].contains(comment->comment.substr(prefix.size(), end - prefix.size()));
            });
        }
    }

    // `v<reg>` names a register, so the locals one register holds share it; each variable after a function's first of such a
    // name takes a fresh one, so a detector reading by name sees one variable per name. Returns each fresh name's original.
    static std::unordered_map<std::string, std::string> SplitRedeclaredRegisterNames(Statements &root) {
        using Kind = Fission::ScopeMap::BindingKind;
        auto map = Resolve(root);
        const Fission::ScopeMap::Span whole{map.Functions().front().begin, map.Functions().front().end};
        std::unordered_map<std::string, std::string> originals;
        std::vector<boost::unordered_flat_set<std::string>> seen(map.Functions().size());
        // the fresh names start above any register or suffix a pass in between could pick
        size_t next = 1'000'000;
        const auto fresh = [&] {
            std::string name;
            do
                name = "v" + std::to_string(next++);
            while (map.Spells(name, whole) || map.Spells(std::string{kReservedNamePrefix} + name, whole));
            return name;
        };
        for (uint32_t binding = 0; binding < map.Bindings().size(); ++binding) {
            const auto &variable = map.Bindings()[binding];
            if (variable.kind != Kind::Local && variable.kind != Kind::LoopVariable && variable.kind != Kind::Parameter)
                continue;
            const std::string original = variable.name;
            if (!IsRegisterName(original) || seen[variable.function].insert(original).second || variable.kind == Kind::Parameter)
                continue;
            if (const std::string name = fresh(); map.Rename(binding, name))
                originals.emplace(name, original);
        }
        return originals;
    }

    // a split variable no pass named takes its register name back: later passes read a register's phases from repeated names
    static void RestoreSplitNames(Statements &root, const std::unordered_map<std::string, std::string> &originals) {
        if (originals.empty())
            return;
        auto map = Resolve(root);
        for (uint32_t binding = 0; binding < map.Bindings().size(); ++binding) {
            const auto original = originals.find(map.Bindings()[binding].name);
            if (original == originals.end())
                continue;
            std::string name = original->second;
            for (int number = 2; !map.Rename(binding, name, /*mayHide=*/true) && number <= kNumberedNames; ++number)
                name = original->second + "_" + std::to_string(number);
        }
    }

    // the lifter's name for a captured local with no debug name (`captured1_3_17`)
    static bool IsCapturedPlaceholder(const std::string &s) {
        return s.size() > 8 && s.starts_with("captured") && std::isdigit(static_cast<unsigned char>(s[8]));
    }

    // Unnamed parameters that took a suffix to stay apart from those of the functions around go on counting past them.
    template <typename Recorded> static void NumberParameters(Fission::ScopeMap &map, const Recorded &recorded) {
        using Kind = Fission::ScopeMap::BindingKind;
        struct Parameters {
            size_t count = 0;
            // with their places
            std::vector<std::pair<uint32_t, size_t>> unnamed;
        };
        std::map<uint32_t, Parameters> functions;
        for (uint32_t binding = 0; binding < map.Bindings().size(); ++binding) {
            const auto &variable = map.Bindings()[binding];
            if (variable.kind != Kind::Parameter && variable.kind != Kind::Self)
                continue;
            auto &own = functions[variable.function];
            if (!variable.uncertain && IsGeneratedArgument(variable.name) && !recorded(variable.name))
                own.unnamed.emplace_back(binding, own.count);
            ++own.count;
        }
        for (const auto &[function, own] : functions) {
            if (std::ranges::none_of(own.unnamed, [&](const auto &parameter) { return map.Bindings()[parameter.first].name.contains('_'); }))
                continue;
            for (size_t past = 0; past <= map.Bindings().size(); ++past) {
                for (const auto &[binding, place] : own.unnamed)
                    map.Rename(binding, "fission_parameter_" + std::to_string(binding));
                if (std::ranges::all_of(own.unnamed, [&](const auto &parameter) {
                        return map.Rename(parameter.first, "arg" + std::to_string(past + parameter.second));
                    }))
                    break;
            }
        }
    }

    // The locals no pass named are numbered in the order they are declared, past those in view; a result nothing reads is `_`.
    // `recorded(name)`: the debug info has it
    template <typename Recorded> static void NumberLocals(Fission::ScopeMap &map, const Recorded &recorded) {
        const auto generated = [&](const Fission::ScopeMap::Binding &variable) {
            return (variable.kind == Fission::ScopeMap::BindingKind::Local || variable.kind == Fission::ScopeMap::BindingKind::LoopVariable) &&
                   !variable.uncertain && !variable.exported && IsGeneratedName(variable.name) && !recorded(variable.name);
        };
        std::vector<uint32_t> locals;
        for (uint32_t binding = 0; binding < map.Bindings().size(); ++binding)
            if (generated(map.Bindings()[binding]))
                locals.push_back(binding);
        // out of the way of the names to come
        std::erase_if(locals, [&](uint32_t binding) { return !map.Rename(binding, "fission_local_" + std::to_string(binding)); });
        const auto isResult = [](const Statement *statement) {
            if (const auto *held =
                    statement && statement->nodeKind == ASTNodeKind::ExpressionStatement ? static_cast<const ExpressionStatementNode *>(statement) : nullptr)
                statement = held->expression.get();
            return statement && (statement->nodeKind == ASTNodeKind::CallExpression || statement->nodeKind == ASTNodeKind::MethodCallExpression);
        };
        // the numbers in view and where they go out of it
        std::vector<std::pair<uint32_t, uint32_t>> inView;
        for (const uint32_t binding : locals) {
            const auto &variable = map.Bindings()[binding];
            while (!inView.empty() && inView.back().first < variable.begin)
                inView.pop_back();
            if (variable.reads == 0 && variable.writes == 0 && isResult(variable.declaration) && map.Rename(binding, "_", /*mayHide=*/true))
                continue;
            const uint32_t end = variable.end;
            uint32_t number = inView.empty() ? 1 : inView.back().second + 1;
            while (!map.Rename(binding, "v" + std::to_string(number)))
                ++number;
            inView.emplace_back(end, number);
        }
    }

    // a name spelled from registers alone (`v12`, `v7_2`, `v7_2_1`)
    static bool IsRegisterName(const std::string &name) {
        if (name.size() < 2 || name[0] != 'v' || !std::isdigit(static_cast<unsigned char>(name[1])))
            return false;
        return std::ranges::all_of(name.begin() + 1, name.end(), [](char c) { return c == '_' || std::isdigit(static_cast<unsigned char>(c)); });
    }

    // the lifter's name for a parameter: `arg1`, `arg1_3`
    static bool IsGeneratedArgument(const std::string &name) {
        return name.size() > 3 && name.starts_with("arg") && std::isdigit(static_cast<unsigned char>(name[3])) &&
               std::all_of(name.begin() + 4, name.end(), [](char c) { return c == '_' || std::isdigit(static_cast<unsigned char>(c)); });
    }

    // any name made of registers, a split or unread variable's included
    static bool IsGeneratedName(const std::string &name) {
        constexpr std::string_view kUnread = "unused";
        return IsCapturedPlaceholder(name) || IsRegisterName(name) ||
               (name.starts_with(kUnread) && name.size() > kUnread.size() && std::isdigit(static_cast<unsigned char>(name[kUnread.size()])));
    }

    // the lifter's automatic names: `v12`, `v7_2`, a captured placeholder
    static bool IsAutoName(const std::string &name) {
        if (IsCapturedPlaceholder(name))
            return true;
        const size_t separator = name.find('_');
        return IsRegisterName(name) && (separator == std::string::npos || (separator + 1 < name.size() && name.find('_', separator + 1) == std::string::npos));
    }

    // a constant-case name in camel case; "" unless `s` is one
    static std::string CamelFromConstant(const std::string &s) {
        if (s.empty() || !std::isupper(static_cast<unsigned char>(s[0])))
            return "";
        for (const char c : s)
            if (!std::isupper(static_cast<unsigned char>(c)) && !std::isdigit(static_cast<unsigned char>(c)) && c != '_')
                return "";
        std::string out;
        bool upper = false;
        for (const char c : s) {
            if (c == '_') {
                upper = !out.empty();
                continue;
            }
            out += upper ? c : static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
            upper = false;
        }
        return Fission::IsValidLuauIdentifier(out) ? out : "";
    }

    // the singular of a plural name, lower-first; "" when `s` does not read as a plural
    static std::string Singular(const std::string &s) {
        std::string out;
        const auto ends = [&](std::initializer_list<std::string_view> tails) {
            return std::ranges::any_of(tails, [&](const std::string_view tail) { return s.size() > tail.size() && s.ends_with(tail); });
        };
        if (s == "children" || s == "Children")
            out = "child";
        else if (s.ends_with("series") || s.ends_with("Series"))
            return "";
        else if (ends({"ovies", "ookies", "ombies", "alories"}))
            out = s.substr(0, s.size() - 1);
        else if (s.size() > 3 && s.ends_with("ies"))
            out = s.substr(0, s.size() - 3) + "y";
        else if (ends({"xes", "shes", "sses", "tches", "nches", "rches", "uches"}) && !ends({"axes", "Axes"}))
            out = s.substr(0, s.size() - 2);
        else if (s.size() > 2 && s.ends_with('s') && !s.ends_with("ss") && !s.ends_with("us") && !s.ends_with("is"))
            out = s.substr(0, s.size() - 1);
        out = LowerFirst(out);
        return Fission::IsValidLuauIdentifier(out) ? out : "";
    }

    static bool IsBareIdentifier(const std::string &s) {
        if (s.empty())
            return false;
        if (!(std::isalpha(static_cast<unsigned char>(s[0])) || s[0] == '_'))
            return false;
        for (char c : s)
            if (!(std::isalnum(static_cast<unsigned char>(c)) || c == '_'))
                return false;
        return true;
    }

    // Lower-case the first letter of a back-propagated name (`BlahBlah` -> `blahBlah`). A local named
    // after a source (a field, a global) must not match that source's casing: an upper-cased source
    // (`Health`, `BlahBlah`) becomes a distinct local, so it can never shadow the field/global it was
    // named from. A name that is already lower-first is returned unchanged.
    static std::string LowerFirst(const std::string &s) {
        if (s.empty())
            return s;
        if (std::string constant = CamelFromConstant(s); !constant.empty())
            return constant;
        std::string out = s;
        size_t upper = 0;
        while (upper < out.size() && std::isupper(static_cast<unsigned char>(out[upper])))
            ++upper;
        // a leading acronym lowers whole (`UI`, `HRP2`), except the capital that heads the next word (`HUDFrame`)
        const size_t lowered = upper > 1 && upper < out.size() && std::islower(static_cast<unsigned char>(out[upper])) ? upper - 1 : std::max<size_t>(upper, 1);
        for (size_t i = 0; i < lowered; ++i)
            out[i] = static_cast<char>(std::tolower(static_cast<unsigned char>(out[i])));
        return out;
    }

    // English word for a single decimal digit, so a name that folds to a leading digit (illegal as an
    // identifier start) can be salvaged: `3DOffset` -> `threeDOffset`. nullptr for a non-digit.
    static const char *DigitWord(char c) {
        switch (c) {
        case '0':
            return "zero";
        case '1':
            return "one";
        case '2':
            return "two";
        case '3':
            return "three";
        case '4':
            return "four";
        case '5':
            return "five";
        case '6':
            return "six";
        case '7':
            return "seven";
        case '8':
            return "eight";
        case '9':
            return "nine";
        default:
            return nullptr;
        }
    }

    // Fold a possibly-multi-word name into a camelCase identifier. Words are whitespace
    // separated: the first keeps its internal casing but is lower-first-cased (`AccuracyDeviation` ->
    // `accuracyDeviation`); each later word becomes Upper-first + lower-rest so acronyms read as words
    // (`Max HP` -> `maxHp`, `Super Long Name` -> `superLongName`). A single word is lower-first. A
    // leading digit is spelled out so the result is a legal identifier start (`3D Offset` -> `threeDOffset`).
    static std::string CamelCase(const std::string &s) {
        std::vector<std::string> words;
        std::string cur;
        for (char c : s) {
            if (std::isspace(static_cast<unsigned char>(c))) {
                if (!cur.empty()) {
                    words.push_back(cur);
                    cur.clear();
                }
            } else
                cur.push_back(c);
        }
        if (!cur.empty())
            words.push_back(cur);
        if (words.empty())
            return "";

        std::string out = LowerFirst(words[0]);
        for (size_t i = 1; i < words.size(); ++i) {
            std::string w = words[i];
            for (char &c : w)
                c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
            w[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(w[0])));
            out += w;
        }
        // Spell out a leading digit (an identifier cannot start with one); interior digits are legal and
        // left as-is. The following character keeps its case, so `3DOffset` -> `threeDOffset` still reads
        // at the D word boundary.
        if (!out.empty())
            if (const char *word = DigitWord(out[0]))
                out = std::string(word) + out.substr(1);
        return out;
    }

    // Collect every name a statement subtree spells for a variable, what its function statements name included.
    template <class Set> static void CollectIdentifierNames(const std::shared_ptr<Statement> &stmt, Set &out) {
        ForEachName(stmt, [&](const std::string &name, bool) { out.insert(name); });
    }

    static void CollectGlobalNames(const std::shared_ptr<Statement> &stmt, std::unordered_set<std::string> &out) {
        ForEachName(stmt, [&](const std::string &name, bool global) {
            if (global)
                out.insert(name);
        });
    }

    template <typename Visit> static void ForEachLoopBinding(const std::shared_ptr<Statement> &stmt, Visit &&visit) {
        if (stmt->nodeKind == ASTNodeKind::ForNumeric)
            visit(static_cast<ForNumericNode *>(stmt.get())->loopVariable);
        else if (stmt->nodeKind == ASTNodeKind::ForGeneral)
            for (const auto &lv : static_cast<ForGeneralNode *>(stmt.get())->loopVariables)
                visit(lv);
    }

    // Visits every expression `stmt` owns, loop bindings included, then each statement nested in its blocks.
    template <class OnStatement, class OnExpression>
    static void ForEachPart(const std::shared_ptr<Statement> &stmt, OnStatement &&onStatement, OnExpression &&onExpression) {
        if (!stmt)
            return;
        if (stmt->nodeKind == ASTNodeKind::ExpressionStatement) {
            auto *const es = static_cast<ExpressionStatementNode *>(stmt.get());
            onExpression(es->expression);
            return;
        }
        if (auto e = AsExpression(stmt)) {
            onExpression(e);
            return;
        }
        if (stmt->nodeKind == ASTNodeKind::FunctionArgument) {
            auto *const fa = static_cast<FunctionArgumentExpression *>(stmt.get());
            onExpression(fa->argumentName);
            return;
        }
        ForEachLoopBinding(stmt, onExpression);
        ForEachStatementExpression(stmt, onExpression);
        ForEachChildBlock(stmt, [&](const Statements &body) {
            for (const auto &s : body)
                onStatement(s);
        });
    }

    // A local named after one of these would hide a built-in, even where nothing reads it yet.
    static bool IsBuiltinGlobal(const std::string &s) {
        static const std::unordered_set<std::string> globals = {
            // Luau base library
            "_G", "_VERSION", "assert", "collectgarbage", "error", "gcinfo", "getfenv", "getmetatable", "ipairs", "loadstring", "newproxy", "next", "pairs",
            "pcall", "print", "rawequal", "rawget", "rawlen", "rawset", "require", "select", "setfenv", "setmetatable", "tonumber", "tostring", "type",
            "typeof", "unpack", "xpcall",
            // Luau standard library tables
            "bit32", "buffer", "coroutine", "debug", "math", "os", "string", "table", "task", "utf8", "vector",
            // Roblox runtime globals (incl. deprecated/function globals)
            "game", "workspace", "script", "shared", "plugin", "Enum", "delay", "spawn", "tick", "time", "wait", "warn", "settings", "stats", "version",
            "elapsedTime", "UserSettings", "PluginManager", "DebuggerManager", "random", "ypcall", "printidentity",
            // Roblox datatype constructors
            "Instance", "Vector3", "Vector3int16", "Vector2", "Vector2int16", "CFrame", "Color3", "ColorSequence", "ColorSequenceKeypoint", "BrickColor",
            "UDim", "UDim2", "Ray", "Rect", "Region3", "Region3int16", "TweenInfo", "NumberRange", "NumberSequence", "NumberSequenceKeypoint",
            "PhysicalProperties", "Faces", "Axes", "DateTime", "Random", "Font", "OverlapParams", "RaycastParams", "PathWaypoint", "Content"
        };
        return globals.contains(s);
    }

  private:
    static constexpr int kNumberedNames = 64;

    // `a.b.c` for a read of fields off a name; "" for anything else
    static std::string PathOf(const std::shared_ptr<Expression> &value) {
        if (const auto id = NodeCast<IdentifierExpressionNode>(value))
            return id->identifier ? id->identifier->name : "";
        std::shared_ptr<Expression> owner, key;
        if (const auto member = NodeCast<MemberExpressionNode>(value))
            owner = member->table, key = member->key;
        else if (const auto index = NodeCast<IndexExpressionNode>(value))
            owner = index->left, key = index->right;
        const auto literal = AsLiteral<StringLiteralNode>(key);
        const std::string path = literal ? PathOf(owner) : "";
        return path.empty() ? "" : path + "." + literal->value;
    }

    // The functions mentioning each name. A name is free for a variable unless its function, one around that, or a closure that
    // could see the variable mentions it.
    class NameIndex {
      public:
        explicit NameIndex(const Fission::ScopeMap &map) {
            for (const auto &occurrence : map.Occurrences())
                m_mentions[map.NameOf(occurrence)].push_back(occurrence.function);
            for (uint32_t function = 1; function < map.Functions().size(); ++function) {
                const std::string &label = map.Functions()[function].node->functionName;
                m_mentions[label.substr(0, label.find_first_of(".:"))].push_back(map.Functions()[function].parent);
            }
            for (auto &mention : m_mentions) {
                auto &at = mention.second;
                std::ranges::sort(at);
                at.erase(std::unique(at.begin(), at.end()), at.end());
            }
        }

        [[nodiscard]] bool Taken(const Fission::ScopeMap &map, const std::string &name, uint32_t binding) const {
            const auto found = m_mentions.find(name);
            if (found == m_mentions.end())
                return false;
            const auto &at = found->second;
            const auto &variable = map.Bindings()[binding];
            for (uint32_t function = variable.function; function != Fission::ScopeMap::kNone; function = map.Functions()[function].parent)
                if (std::ranges::binary_search(at, function))
                    return true;
            const auto declared = variable.declaration ? map.SpanOf(variable.declaration) : std::nullopt;
            const auto beginOf = [&](uint32_t function) { return map.Functions()[function].begin; };
            const auto nested = std::ranges::lower_bound(at, declared ? declared->begin : variable.begin, {}, beginOf);
            return nested != at.end() && beginOf(*nested) < variable.end;
        }

        void Claim(const std::string &name, uint32_t function) {
            auto &at = m_mentions[name];
            if (const auto where = std::ranges::lower_bound(at, function); where == at.end() || *where != function)
                at.insert(where, function);
        }

      private:
        // sorted ids, which order functions by where they begin
        boost::unordered_flat_map<std::string, std::vector<uint32_t>> m_mentions;
    };

    // The variable `function` declares between two points that every place there spelling `name` means; the closures' own aside.
    static uint32_t SoleMeaning(const Fission::ScopeMap &map, const std::string &name, uint32_t function, const Fission::ScopeMap::Span &span) {
        uint32_t sole = Fission::ScopeMap::kNone;
        const bool mixed = map.AnyNamed(name, span, [&](const Fission::ScopeMap::Occurrence &occurrence) {
            if (occurrence.binding == Fission::ScopeMap::kNone)
                return true;
            const uint32_t owner = map.Bindings()[occurrence.binding].function;
            if (owner != function && map.WithinFunction(owner, function))
                return false;
            if (sole == Fission::ScopeMap::kNone)
                sole = occurrence.binding;
            return sole != occurrence.binding;
        });
        if (mixed || sole == Fission::ScopeMap::kNone || map.Bindings()[sole].function != function || !span.Holds(map.Bindings()[sole].begin))
            return Fission::ScopeMap::kNone;
        return sole;
    }

    static void Unshare(Statements &body, uint32_t stamp) {
        for (auto &statement : body) {
            if (!statement)
                continue;
            if (!MarkVisited(statement.get(), stamp)) {
                statement = CloneStatement(statement);
                continue;
            }
            if (const auto expression = AsExpression(statement)) {
                UnshareOperands(expression, stamp);
                continue;
            }
            const auto expression = [&](const std::shared_ptr<Expression> &slot) { UnshareExpression(const_cast<std::shared_ptr<Expression> &>(slot), stamp); };
            ForEachLoopBinding(statement, expression);
            ForEachStatementExpression(statement, expression);
            switch (statement->nodeKind) {
            case ASTNodeKind::IfStatement:
                UnshareBlock(static_cast<IfStatementNode *>(statement.get())->thenBranch, stamp);
                UnshareBlock(static_cast<IfStatementNode *>(statement.get())->elseBranch, stamp);
                break;
            case ASTNodeKind::WhileStatement:
                UnshareBlock(static_cast<WhileStatementNode *>(statement.get())->body, stamp);
                break;
            case ASTNodeKind::RepeatStatement:
                UnshareBlock(static_cast<RepeatStatementNode *>(statement.get())->body, stamp);
                break;
            case ASTNodeKind::ForNumeric:
                UnshareBlock(static_cast<ForNumericNode *>(statement.get())->lpLoopBody, stamp);
                break;
            case ASTNodeKind::ForGeneral:
                UnshareBlock(static_cast<ForGeneralNode *>(statement.get())->body, stamp);
                break;
            case ASTNodeKind::BlockStatement:
                Unshare(static_cast<BlockStatementNode *>(statement.get())->body, stamp);
                break;
            default:
                break;
            }
        }
    }

    static void UnshareBlock(std::shared_ptr<BlockStatementNode> &block, uint32_t stamp) {
        if (!block)
            return;
        if (MarkVisited(block.get(), stamp))
            Unshare(block->body, stamp);
        else
            block = std::static_pointer_cast<BlockStatementNode>(CloneStatement(block));
    }

    static void UnshareExpression(std::shared_ptr<Expression> &slot, uint32_t stamp) {
        if (!slot)
            return;
        if (MarkVisited(slot.get(), stamp))
            UnshareOperands(slot, stamp);
        else
            slot = CloneExpression(slot);
    }

    static void UnshareOperands(const std::shared_ptr<Expression> &expression, uint32_t stamp) {
        if (auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            for (auto &entry : function->argumentsNames) {
                auto &argument = entry.second;
                if (!argument)
                    continue;
                if (!MarkVisited(argument.get(), stamp))
                    argument = Fission::MakeShared<FunctionArgumentExpression>(*argument);
                UnshareExpression(argument->argumentName, stamp);
            }
            UnshareBlock(function->lpFunctionBody, stamp);
            return;
        }
        ForEachSubExpression(expression, [&](std::shared_ptr<Expression> &child) { UnshareExpression(child, stamp); });
    }

    template <class Visit> static void ForEachName(const std::shared_ptr<Statement> &statement, const Visit &visit) {
        if (const auto *function = NodeAs<FunctionDeclarationNode>(statement)) {
            if (!function->bAnonymousInline && !function->functionName.empty())
                visit(function->functionName.substr(0, function->functionName.find_first_of(".:")), false);
        } else if (const auto *declaration = NodeAs<ClassDeclarationNode>(statement)) {
            visit(declaration->className, false);
        }
        ForEachPart(
            statement, [&](const std::shared_ptr<Statement> &inner) { ForEachName(inner, visit); },
            [&](const std::shared_ptr<Expression> &expression) { ForEachNameIn(expression, visit); }
        );
    }

    template <class Visit> static void ForEachNameIn(const std::shared_ptr<Expression> &expression, const Visit &visit) {
        if (!expression)
            return;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            if (const auto &identifier = static_cast<IdentifierExpressionNode *>(expression.get())->identifier)
                visit(identifier->name, identifier->bIsGlobal);
            return;
        }
        if (const auto *function = NodeAs<FunctionDeclarationNode>(expression)) {
            for (const auto &entry : function->argumentsNames)
                if (entry.second)
                    ForEachNameIn(entry.second->argumentName, visit);
            ForEachName(function->lpFunctionBody, visit);
            return;
        }
        // a constructor's `name = value` names a field
        if (const auto *entry = NodeAs<BinaryExpressionNode>(expression); entry && entry->op == "=" && entry->nodeKind == ASTNodeKind::BinaryExpression) {
            ForEachNameIn(entry->right, visit);
            return;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { ForEachNameIn(child, visit); });
    }
};
