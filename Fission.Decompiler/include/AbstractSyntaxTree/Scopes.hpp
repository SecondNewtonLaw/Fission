//
// Created by Dottik on 22/12/2026.
//

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "LuauIdentifiers.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <iterator>
#include <memory>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>

namespace Fission {

// Which declaration each name of a program means, resolved as the printed source resolves it. A snapshot: any change to the tree
// but Rename() makes it stale.
class ScopeMap {
  public:
    static constexpr uint32_t kNone = UINT32_MAX;

    enum class BindingKind : uint8_t { Local, Function, Class, Parameter, LoopVariable, Self };
    enum class Access : uint8_t { Declare, Read, Write, ReadWrite };
    // what a read takes from the variable: its value, or only a field or the length of the table in it
    enum class Use : uint8_t { Value, FieldRead, FieldWrite, Length };

    // Points order every place in the program as the source spells it, but a value comes before what it is stored in.
    struct Binding {
        std::string name;
        BindingKind kind = BindingKind::Local;
        // the statement making it; null for a parameter
        const Statement *declaration = nullptr;
        // the expression its declaration stores in it alone, if any
        std::shared_ptr<Expression> value;
        uint32_t function = 0;
        // the loop of that function each pass of which makes it anew
        uint32_t loop = kNone;
        // it can be named strictly between these points
        uint32_t begin = 0, end = 0;
        // the binding of the same name it hides
        uint32_t outer = kNone;
        uint32_t reads = 0;
        // but for the declaration's own
        uint32_t writes = 0;
        bool initialized = false;
        // a function nested in its own names it
        bool captured = false;
        // where the first such function does
        uint32_t capturedAt = kNone;
        bool writtenInClosure = false;
        // its value is read whole somewhere, but for a loop that only goes over the table in it
        bool escapes = false;
        // a name nothing declares, or a node shared between two places, may mean it too
        bool uncertain = false;
        // its name is a key of the module
        bool exported = false;
        // indices of its occurrences, by point; the declaration's comes first
        std::span<const uint32_t> occurrences;
    };

    struct Occurrence {
        // the identifier expression, or the function or class whose name string spells it; null for an implicit `self`
        ASTNode *node = nullptr;
        // the innermost statement around it in its function
        const Statement *statement = nullptr;
        uint32_t name = 0;
        // kNone for a global, and for a local nothing declares
        uint32_t binding = kNone;
        uint32_t function = 0;
        uint32_t loop = kNone;
        uint32_t at = 0;
        Access access = Access::Read;
        Use use = Use::Value;
        bool global = false;
    };

    // function 0 is the chunk; the functions nested in f are (f, last]
    struct Function {
        FunctionDeclarationNode *node = nullptr;
        uint32_t parent = kNone, last = 0;
        // the loop of the parent it is made in
        uint32_t loop = kNone;
        uint32_t begin = 0, end = 0;
    };

    // what runs on each pass lies between the points: a `for`'s header does not, a `while` or `until` test does
    struct Loop {
        const Statement *node = nullptr;
        uint32_t parent = kNone;
        uint32_t begin = 0, end = 0;
    };

    struct Span {
        uint32_t begin = 0, end = 0;
        [[nodiscard]] bool Holds(uint32_t point) const { return begin < point && point < end; }
    };

    ScopeMap(ScopeMap &&) = default;
    ScopeMap &operator=(ScopeMap &&) = default;

    explicit ScopeMap(const std::vector<std::shared_ptr<Statement>> &root) {
        // one pass after another maps much the same program
        static thread_local size_t t_occurrences = 0, t_statements = 0, t_bindings = 0;
        m_occurrences.reserve(t_occurrences);
        m_byNode.reserve(t_occurrences);
        m_spans.reserve(t_statements);
        m_bindings.reserve(t_bindings);
        m_functions.emplace_back();
        m_functions.front().begin = m_now++;
        OpenScope();
        WalkBody(root);
        CloseScope();
        m_functions.front().end = m_now++;
        m_functions.front().last = static_cast<uint32_t>(m_functions.size() - 1);
        t_occurrences = m_occurrences.size();
        t_statements = m_spans.size();
        t_bindings = m_bindings.size();
        ListPlaces();
        MarkUndeclared();
        for (const auto &[binding, iterator] : m_iterated) {
            const auto *named = Find(iterator);
            m_bindings[binding].escapes |= !named || !named->global || !GlobalIsFixed(NameOf(*named));
        }
    }

    [[nodiscard]] const std::vector<Binding> &Bindings() const { return m_bindings; }
    [[nodiscard]] const std::vector<Occurrence> &Occurrences() const { return m_occurrences; }
    [[nodiscard]] const std::vector<Function> &Functions() const { return m_functions; }
    [[nodiscard]] const std::vector<Loop> &Loops() const { return m_loops; }
    [[nodiscard]] const std::string &NameOf(const Occurrence &occurrence) const { return m_names[occurrence.name]; }

    // Null when `node` names nothing, or was not in the tree.
    [[nodiscard]] const Occurrence *Find(const ASTNode *node) const {
        const auto found = m_byNode.find(node);
        return found == m_byNode.end() ? nullptr : &m_occurrences[found->second];
    }

    // The binding a bare name means; kNone for anything else.
    [[nodiscard]] uint32_t Of(const ASTNode *node) const {
        const auto *occurrence = Find(node);
        return occurrence ? occurrence->binding : kNone;
    }
    [[nodiscard]] uint32_t Of(const std::shared_ptr<Expression> &expression) const {
        return expression && expression->nodeKind == ASTNodeKind::IdentifierExpression ? Of(static_cast<const ASTNode *>(expression.get())) : kNone;
    }

    // The function a node declares, as an index into Functions().
    [[nodiscard]] std::optional<uint32_t> FunctionOf(const FunctionDeclarationNode *node) const {
        const auto found = m_functionOf.find(node);
        return found == m_functionOf.end() ? std::nullopt : std::optional{found->second};
    }

    // Where a statement lies: the points just before and just after it. Empty for one the tree holds twice.
    [[nodiscard]] std::optional<Span> SpanOf(const Statement *statement) const {
        const auto found = m_spans.find(statement);
        return found == m_spans.end() || found->second.end == 0 ? std::nullopt : std::optional{found->second};
    }

    [[nodiscard]] bool InLoop(uint32_t point, uint32_t loop) const { return m_loops[loop].begin < point && point < m_loops[loop].end; }

    [[nodiscard]] bool WithinFunction(uint32_t function, uint32_t outer) const { return outer <= function && function <= m_functions[outer].last; }

    // Calls `visit(occurrence)` for each occurrence of the binding between two points.
    template <typename Visit> void ForEachIn(uint32_t binding, const Span &span, Visit &&visit) const {
        const auto &all = m_bindings[binding].occurrences;
        for (auto at = std::ranges::lower_bound(all, span.begin, {}, [&](uint32_t index) { return m_occurrences[index].at; });
             at != all.end() && m_occurrences[*at].at < span.end; ++at)
            visit(m_occurrences[*at]);
    }

    [[nodiscard]] bool NamedIn(uint32_t binding, const Span &span) const {
        bool named = false;
        ForEachIn(binding, span, [&](const Occurrence &) { named = true; });
        return named;
    }

    [[nodiscard]] bool WrittenIn(uint32_t binding, const Span &span) const {
        bool written = false;
        ForEachIn(binding, span, [&](const Occurrence &occurrence) { written |= occurrence.access != Access::Read; });
        return written;
    }

    // Only the code of its own function names it, and all of that is known.
    [[nodiscard]] bool IsPrivate(uint32_t binding) const { return !m_bindings[binding].captured && !m_bindings[binding].uncertain; }

    // Whether code in `function` sees the binding hold something else after it runs code it does not know.
    [[nodiscard]] bool ChangedByCall(uint32_t binding, uint32_t function) const {
        const auto &variable = m_bindings[binding];
        if (variable.uncertain)
            return true;
        return variable.function == function ? variable.writtenInClosure : variable.writes > 0;
    }

    // Whether that code runs before any function that could change it is made.
    [[nodiscard]] bool ReadUnshared(const Occurrence &occurrence) const {
        const auto &variable = m_bindings[occurrence.binding];
        if (variable.uncertain || occurrence.function != variable.function || occurrence.at >= variable.capturedAt)
            return false;
        // a pass before may have made one
        for (uint32_t loop = occurrence.loop; loop != kNone && loop != variable.loop; loop = m_loops[loop].parent)
            if (InLoop(variable.capturedAt, loop))
                return false;
        return true;
    }

    // Whether it holds what its declaration gave it, wherever it is read.
    [[nodiscard]] bool IsConstant(uint32_t binding) const {
        const auto &variable = m_bindings[binding];
        return variable.writes == 0 && !variable.uncertain;
    }

    // What `name` would mean to code put at a point; kNone when no binding there has it.
    [[nodiscard]] uint32_t ResolveAt(const std::string &name, uint32_t point) const {
        const auto id = m_nameIds.find(name);
        if (id == m_nameIds.end())
            return kNone;
        const auto &declared = m_declared[id->second];
        const auto after = std::ranges::lower_bound(declared, point, {}, [&](uint32_t binding) { return m_bindings[binding].begin; });
        uint32_t binding = after == declared.begin() ? kNone : *std::prev(after);
        while (binding != kNone && m_bindings[binding].end < point)
            binding = m_bindings[binding].outer;
        return binding;
    }

    // Whether every name `expression` takes from around it would mean the same at another point.
    [[nodiscard]] bool MeansTheSameAt(const std::shared_ptr<Expression> &expression, uint32_t point) const {
        if (!expression)
            return true;
        if (expression->nodeKind == ASTNodeKind::IdentifierExpression) {
            const auto *occurrence = Find(expression.get());
            return occurrence && MeansTheSameAt(*occurrence, point);
        }
        if (expression->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto function = FunctionOf(static_cast<const FunctionDeclarationNode *>(expression.get()));
            return function && MeansTheSameAt(Span{m_functions[*function].begin, m_functions[*function].end}, point);
        }
        if (const auto *entry = NodeAs<BinaryExpressionNode>(expression); entry && entry->op == "=" && entry->nodeKind != ASTNodeKind::TableBinaryExpression)
            return MeansTheSameAt(entry->right, point);
        if (expression->literalKind == LiteralNodeKind::Vector)
            return std::ranges::all_of(kVectorNames, [&](const char *name) { return ResolveAt(name, point) == kNone; });
        bool same = true;
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { same = same && MeansTheSameAt(child, point); });
        return same;
    }

    [[nodiscard]] bool MeansTheSameAt(const Span &piece, uint32_t point) const {
        auto at = std::ranges::lower_bound(m_occurrences, piece.begin, {}, &Occurrence::at);
        for (; at != m_occurrences.end() && at->at < piece.end; ++at)
            if ((at->binding == kNone || !piece.Holds(m_bindings[at->binding].begin)) && !MeansTheSameAt(*at, point))
                return false;
        return true;
    }

    // Whether something may put another value in any global without naming it.
    [[nodiscard]] bool GlobalsExposed() const { return m_globalsExposed; }

    // Whether a standard global holds the same value wherever this chunk reads it.
    [[nodiscard]] bool GlobalIsFixed(const std::string &name) const {
        if (m_globalsExposed || !StandardGlobals().contains(name))
            return false;
        const auto id = m_nameIds.find(name);
        return id == m_nameIds.end() || !m_globalWrites.contains(id->second);
    }

    // As GlobalIsFixed, for a field of a standard library no one can have replaced.
    [[nodiscard]] bool LibraryIsFixed(const std::string &name) const {
        if (!GlobalIsFixed(name) || !StandardLibraries().contains(name))
            return false;
        const auto id = m_nameIds.find(name);
        return id == m_nameIds.end() || !m_globalEscapes.contains(id->second);
    }

    // Occurrences of globals the printed source would read a local for.
    [[nodiscard]] const std::vector<uint32_t> &HiddenGlobals() const { return m_hiddenGlobals; }

    // Whether `test(occurrence)` holds for a place between two points that spells `name`, whatever it means there.
    template <typename Test> [[nodiscard]] bool AnyNamed(const std::string &name, const Span &span, Test &&test) const {
        const auto id = m_nameIds.find(name);
        if (id == m_nameIds.end())
            return false;
        const auto holds = [&](uint32_t index) { return m_occurrences[index].name == id->second && test(m_occurrences[index]); };
        const auto first = SpelledAt(id->second);
        for (auto at = std::ranges::lower_bound(first, span.begin, {}, [&](uint32_t index) { return m_occurrences[index].at; });
             at != first.end() && m_occurrences[*at].at < span.end; ++at)
            if (holds(*at))
                return true;
        const auto moved = m_moved.find(id->second);
        if (moved == m_moved.end())
            return false;
        // occurrence indices and points run the same way
        const auto from = std::ranges::lower_bound(m_occurrences, span.begin, {}, &Occurrence::at);
        for (auto at = moved->second.lower_bound(static_cast<uint32_t>(from - m_occurrences.begin()));
             at != moved->second.end() && m_occurrences[*at].at < span.end; ++at)
            if (holds(*at))
                return true;
        return false;
    }

    [[nodiscard]] bool Spells(const std::string &name, const Span &span) const {
        return AnyNamed(name, span, [](const Occurrence &) { return true; });
    }

    // `mayHide`: a variable around the binding may have the name too, where every place goes on meaning what it meant.
    [[nodiscard]] bool CanRename(uint32_t binding, const std::string &name, bool mayHide = false) const {
        const auto &variable = m_bindings[binding];
        if (variable.name == name)
            return true;
        if (variable.uncertain || variable.exported || variable.kind == BindingKind::Self || !IsValidLuauIdentifier(name))
            return false;
        const Span region{variable.begin, variable.end};
        // both forms print alike
        if (Spells(std::string{kReservedNamePrefix} + name, region))
            return false;
        if (!mayHide)
            return !Spells(name, region);
        const auto around = [&](uint32_t other) { return other == kNone || m_bindings[other].begin < variable.begin; };
        return !AnyNamed(name, region, [&](const Occurrence &occurrence) { return around(occurrence.binding); }) &&
               std::ranges::all_of(variable.occurrences, [&](uint32_t index) { return around(ResolveAt(name, m_occurrences[index].at)); });
    }

    // Renames every occurrence and keeps the map true. False, with nothing changed, when another variable would answer to a name.
    bool Rename(uint32_t binding, const std::string &name, bool mayHide = false) {
        if (m_bindings[binding].name == name)
            return true;
        if (!CanRename(binding, name, mayHide))
            return false;
        auto &variable = m_bindings[binding];
        const std::string old = variable.name;
        const uint32_t from = Intern(old), to = Intern(name);
        MoveListed(variable, binding, from, to);
        variable.name = name;
        boost::unordered_flat_map<const Identifier *, std::shared_ptr<Identifier>> renamed;
        for (const uint32_t index : variable.occurrences) {
            m_occurrences[index].name = to;
            m_moved[to].insert(index);
            RespellAt(index, old, name, renamed);
        }
        const auto beginOf = [&](uint32_t id) { return m_bindings[id].begin; };
        // those of one name right inside the binding; what is inside of such a one has that one or another inside it around it
        const auto handOver = [&](const std::vector<uint32_t> &declared, auto at, uint32_t outer, uint32_t to) {
            while (at != declared.end() && beginOf(*at) < variable.end) {
                auto &inner = m_bindings[*at];
                if (inner.outer != outer) {
                    ++at;
                    continue;
                }
                inner.outer = to;
                at = std::ranges::lower_bound(std::next(at), declared.end(), inner.end, {}, beginOf);
            }
        };
        auto &before = m_declared[from];
        handOver(
            before, before.cbegin() + (before.erase(std::ranges::lower_bound(before, variable.begin, {}, beginOf)) - before.begin()), binding, variable.outer
        );
        variable.outer = ResolveAt(name, variable.begin);
        auto &after = m_declared[to];
        const auto placed = after.insert(std::ranges::lower_bound(after, variable.begin, {}, beginOf), binding) - after.begin();
        handOver(after, after.cbegin() + placed + 1, variable.outer, binding);
        return true;
    }

    // Before locals are declared a name is one variable to a whole function and to the closures that take it from there. Renames that
    // variable to a name the function does not spell; only Spells() stays true.
    void RenameRegister(uint32_t function, const std::string &name, const std::string &to) {
        const uint32_t from = Intern(name), target = Intern(to);
        const auto lists = [&](uint32_t at) { return m_functions[at].node && m_functions[at].node->capturedNames.contains(name); };
        std::vector<uint32_t> places;
        boost::unordered_flat_set<uint32_t> owners;
        for (const uint32_t index : SpelledAt(from)) {
            const auto &occurrence = m_occurrences[index];
            if (occurrence.name != from || occurrence.global || !WithinFunction(occurrence.function, function))
                continue;
            places.push_back(index);
            if (occurrence.access != Access::Read && !lists(occurrence.function))
                owners.insert(occurrence.function);
        }
        const auto isHere = [&](uint32_t at) {
            while (at != function && !owners.contains(at))
                at = m_functions[at].parent;
            return at == function;
        };
        for (uint32_t at = function + 1; at <= m_functions[function].last; ++at)
            if (lists(at) && isHere(at))
                m_functions[at].node->RenameCapture(name, to);
        boost::unordered_flat_map<const Identifier *, std::shared_ptr<Identifier>> renamed;
        for (const uint32_t index : places) {
            if (!isHere(m_occurrences[index].function))
                continue;
            m_occurrences[index].name = target;
            m_moved[target].insert(index);
            RespellAt(index, name, to, renamed);
        }
    }

    // Makes the code of `function` spell a variable around it `to`, which some other variable is to have. The map keeps the old meaning.
    void RespellIn(uint32_t function, uint32_t binding, const std::string &to) {
        const std::string name = m_bindings[binding].name;
        boost::unordered_flat_map<const Identifier *, std::shared_ptr<Identifier>> renamed;
        ForEachIn(binding, {m_functions[function].begin, m_functions[function].end}, [&](const Occurrence &occurrence) {
            RespellAt(static_cast<uint32_t>(&occurrence - m_occurrences.data()), name, to, renamed);
        });
        for (uint32_t at = function; at <= m_functions[function].last; ++at)
            if (m_functions[at].node->capturedNames.contains(name) && ResolveAt(name, m_functions[at].begin) == binding)
                m_functions[at].node->RenameCapture(name, to);
    }

  private:
    std::vector<Binding> m_bindings;
    std::vector<Occurrence> m_occurrences;
    std::vector<Function> m_functions;
    std::vector<Loop> m_loops;
    std::vector<uint32_t> m_hiddenGlobals;

    std::vector<std::string> m_names;
    boost::unordered_flat_map<std::string, uint32_t> m_nameIds;
    // per name: its live bindings during the walk, all of them by point, and the functions listing it among the names they capture
    std::vector<std::vector<uint32_t>> m_visible, m_declared, m_listed;
    // the occurrences of each binding, one binding after another, then those of each name as first spelled; where each name's begin
    std::vector<uint32_t> m_places, m_spelled;
    // per name, the occurrences renamed to it
    boost::unordered_flat_map<uint32_t, std::set<uint32_t>> m_moved;
    boost::unordered_flat_map<const ASTNode *, uint32_t> m_byNode;
    boost::unordered_flat_map<const FunctionDeclarationNode *, uint32_t> m_functionOf;
    boost::unordered_flat_map<const Statement *, Span> m_spans;
    // by the occurrence it is stored in, a function value of the same name, which prints as `function name()`
    boost::unordered_flat_map<uint32_t, FunctionDeclarationNode *> m_labels;

    boost::unordered_flat_set<uint32_t> m_globalWrites, m_globalEscapes;
    bool m_globalsExposed = false;
    // occurrences no declaration covers
    std::vector<uint32_t> m_undeclared;

    // bindings of the open scopes, and how many there were when each opened
    std::vector<uint32_t> m_open;
    std::vector<size_t> m_scopes;
    uint32_t m_now = 1;
    uint32_t m_function = 0;
    uint32_t m_loop = kNone;
    const Statement *m_statement = nullptr;
    // the argument of the `ipairs` or `pairs` a loop is being walked for, and such reads by binding
    const ASTNode *m_goneOver = nullptr, *m_iterator = nullptr;
    std::vector<std::pair<uint32_t, const ASTNode *>> m_iterated;

    // globals a vector constant may print
    static constexpr const char *kVectorNames[] = {"Vector3", "vector", "math"};

    static const std::unordered_set<std::string> &StandardLibraries() {
        static const std::unordered_set<std::string> kLibraries = {
            "bit32", "buffer", "coroutine", "debug", "math", "os", "string", "table", "task", "utf8", "vector",
        };
        return kLibraries;
    }

    static const std::unordered_set<std::string> &StandardGlobals() {
        static const std::unordered_set<std::string> kGlobals = [] {
            std::unordered_set<std::string> names = StandardLibraries();
            names.insert({
                "assert", "error",   "gcinfo", "getmetatable", "ipairs",       "newproxy", "next",     "pairs", "pcall",  "print",  "rawequal", "rawget",
                "rawlen", "rawset",  "require", "select",      "setmetatable", "tonumber", "tostring", "type",  "typeof", "unpack", "warn",     "xpcall",
            });
            return names;
        }();
        return kGlobals;
    }

    uint32_t Intern(const std::string &name) {
        const auto [found, fresh] = m_nameIds.try_emplace(name, static_cast<uint32_t>(m_names.size()));
        if (fresh) {
            m_names.push_back(name);
            m_visible.emplace_back();
            m_declared.emplace_back();
            m_listed.emplace_back();
        }
        return found->second;
    }

    void OpenScope() { m_scopes.push_back(m_open.size()); }

    void CloseScope() {
        const uint32_t end = m_now++;
        for (; m_open.size() > m_scopes.back(); m_open.pop_back()) {
            m_bindings[m_open.back()].end = end;
            m_visible[m_nameIds.find(m_bindings[m_open.back()].name)->second].pop_back();
        }
        m_scopes.pop_back();
    }

    uint32_t Note(ASTNode *node, uint32_t name, uint32_t binding, Access access, Use use, bool global) {
        const auto index = static_cast<uint32_t>(m_occurrences.size());
        auto &occurrence = m_occurrences.emplace_back();
        occurrence.node = node;
        occurrence.statement = m_statement;
        occurrence.name = name;
        occurrence.binding = binding;
        occurrence.function = m_function;
        occurrence.loop = m_loop;
        occurrence.at = m_now++;
        occurrence.access = access;
        occurrence.use = use;
        occurrence.global = global;
        if (node)
            if (const auto [known, fresh] = m_byNode.try_emplace(node, index); !fresh && m_occurrences[known->second].binding != binding)
                for (const uint32_t shared : {m_occurrences[known->second].binding, binding})
                    if (shared != kNone)
                        m_bindings[shared].uncertain = true;
        if (binding == kNone)
            return index;
        auto &variable = m_bindings[binding];
        const bool nested = variable.function != m_function;
        variable.captured |= nested;
        if (nested)
            variable.capturedAt = std::min(variable.capturedAt, occurrence.at);
        if (access == Access::Write || access == Access::ReadWrite) {
            ++variable.writes;
            variable.writtenInClosure |= nested;
        }
        if (access == Access::Read || access == Access::ReadWrite) {
            ++variable.reads;
            if (node && node == m_goneOver)
                m_iterated.emplace_back(binding, m_iterator);
            else
                variable.escapes |= access == Access::Read && use == Use::Value;
        }
        return index;
    }

    void Declare(ASTNode *node, const std::string &name, BindingKind kind, const std::shared_ptr<Expression> &value, bool initialized) {
        const uint32_t id = Intern(name);
        const auto binding = static_cast<uint32_t>(m_bindings.size());
        auto &variable = m_bindings.emplace_back();
        variable.name = name;
        variable.kind = kind;
        variable.declaration = m_statement;
        variable.value = value;
        variable.function = m_function;
        variable.loop = m_loop;
        variable.begin = m_now;
        variable.outer = m_visible[id].empty() ? kNone : m_visible[id].back();
        variable.initialized = initialized;
        m_visible[id].push_back(binding);
        m_declared[id].push_back(binding);
        m_open.push_back(binding);
        Note(node, id, binding, Access::Declare, Use::Value, false);
    }

    void DeclareName(const std::shared_ptr<Expression> &target, BindingKind kind, const std::shared_ptr<Expression> &value, bool initialized) {
        const auto *name = NodeAs<IdentifierExpressionNode>(target);
        if (name && name->identifier)
            Declare(target.get(), name->identifier->name, kind, value, initialized);
        else
            WalkTarget(target, Access::Write);
    }

    void Mention(ASTNode *node, const std::string &name, Access access, Use use, bool global) {
        const uint32_t id = Intern(name);
        const uint32_t visible = m_visible[id].empty() ? kNone : m_visible[id].back();
        const uint32_t binding = global ? kNone : visible;
        const uint32_t index = Note(node, id, binding, access, use, global);
        if (binding != kNone)
            return;
        if (global && visible != kNone)
            m_hiddenGlobals.push_back(index);
        if (!global)
            m_undeclared.push_back(index);
        if (access != Access::Read)
            m_globalWrites.insert(id);
        else if (use == Use::Value || use == Use::FieldWrite)
            m_globalEscapes.insert(id);
        m_globalsExposed = m_globalsExposed || name == "getfenv" || name == "setfenv" || name == "loadstring" || (name == "_G" && use != Use::Length);
    }

    void WalkName(const std::shared_ptr<Expression> &expression, Access access, Use use) {
        const auto *name = static_cast<IdentifierExpressionNode *>(expression.get());
        if (name->identifier)
            Mention(expression.get(), name->identifier->name, access, use, name->identifier->bIsGlobal);
    }

    // `t` of `t.k`, where only the field matters
    void WalkBase(const std::shared_ptr<Expression> &base, Use use) {
        if (base && base->nodeKind == ASTNodeKind::IdentifierExpression)
            WalkName(base, Access::Read, use);
        else
            WalkExpression(base);
    }

    // `_G.name` reaches one global by name
    bool WalkEnvironmentField(const MemberExpressionNode &member) {
        const auto *base = NodeAs<IdentifierExpressionNode>(member.table);
        const auto key = AsLiteral<StringLiteralNode>(member.key);
        if (!base || !base->identifier || !base->identifier->bIsGlobal || base->identifier->name != "_G" || !key)
            return false;
        m_globalWrites.insert(Intern(key->value));
        Note(member.table.get(), Intern(base->identifier->name), kNone, Access::Read, Use::FieldRead, true);
        return true;
    }

    void WalkField(const std::shared_ptr<Expression> &field, Use use) {
        if (field->nodeKind == ASTNodeKind::MemberExpression) {
            const auto *member = static_cast<MemberExpressionNode *>(field.get());
            if (WalkEnvironmentField(*member))
                return;
            WalkBase(member->table, use);
            WalkExpression(member->key);
            return;
        }
        const auto *index = static_cast<IndexExpressionNode *>(field.get());
        WalkBase(index->left, use);
        WalkExpression(index->right);
    }

    void WalkTarget(const std::shared_ptr<Expression> &target, Access access) {
        if (!target)
            return;
        if (target->nodeKind == ASTNodeKind::IdentifierExpression)
            WalkName(target, access, Use::Value);
        else if (target->nodeKind == ASTNodeKind::MemberExpression || target->nodeKind == ASTNodeKind::IndexExpression)
            WalkField(target, Use::FieldWrite);
        else
            WalkExpression(target);
    }

    void WalkResults(const std::vector<std::shared_ptr<Expression>> &results, bool declares) {
        for (const auto &result : results)
            if (declares)
                DeclareName(result, BindingKind::Local, nullptr, true);
            else
                WalkTarget(result, Access::Write);
    }

    void WalkExpression(const std::shared_ptr<Expression> &expression) {
        if (!expression)
            return;
        switch (expression->nodeKind) {
        case ASTNodeKind::IdentifierExpression:
            WalkName(expression, Access::Read, Use::Value);
            return;
        case ASTNodeKind::MemberExpression:
        case ASTNodeKind::IndexExpression:
            WalkField(expression, Use::FieldRead);
            return;
        case ASTNodeKind::UnaryExpression: {
            const auto *unary = static_cast<UnaryExpressionNode *>(expression.get());
            if (unary->op == "#")
                WalkBase(unary->operand, Use::Length);
            else
                WalkExpression(unary->operand);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode:
            WalkFunction(*static_cast<FunctionDeclarationNode *>(expression.get()), false);
            return;
        case ASTNodeKind::CallExpression: {
            const auto *call = static_cast<CallExpressionNode *>(expression.get());
            if (!call->bSpreadsVarArgs) {
                WalkExpression(call->callee);
                for (const auto &argument : call->arguments)
                    WalkExpression(argument);
            }
            WalkResults(call->rets, call->bIsLocalDeclaration);
            return;
        }
        case ASTNodeKind::MethodCallExpression: {
            const auto *call = static_cast<NameCallExpressionNode *>(expression.get());
            WalkExpression(call->calledOn);
            for (const auto &argument : call->arguments)
                WalkExpression(argument);
            WalkResults(call->rets, call->bIsLocalDeclaration);
            return;
        }
        case ASTNodeKind::BinaryExpression: {
            // a constructor's `name = value` names a field
            const auto *binary = static_cast<BinaryExpressionNode *>(expression.get());
            if (binary->op != "=")
                WalkExpression(binary->left);
            WalkExpression(binary->right);
            return;
        }
        case ASTNodeKind::CompoundAssignment:
            WalkCompound(*static_cast<CompoundBinaryExpressionNode *>(expression.get()));
            return;
        case ASTNodeKind::LiteralValue:
            if (expression->literalKind == LiteralNodeKind::Vector) {
                for (const char *library : kVectorNames)
                    Note(nullptr, Intern(library), kNone, Access::Read, Use::FieldRead, true);
                return;
            }
            break;
        default:
            break;
        }
        ForEachSubExpression(expression, [&](const std::shared_ptr<Expression> &child) { WalkExpression(child); });
    }

    void WalkCompound(const CompoundBinaryExpressionNode &compound) {
        WalkExpression(compound.right);
        WalkTarget(compound.left, Access::ReadWrite);
    }

    void WalkFunction(FunctionDeclarationNode &function, bool method) {
        const auto id = static_cast<uint32_t>(m_functions.size());
        auto &entered = m_functions.emplace_back();
        entered.node = &function;
        entered.parent = m_function;
        entered.loop = m_loop;
        entered.begin = m_now++;
        m_functionOf.try_emplace(&function, id);
        for (const auto &name : function.capturedNames)
            m_listed[Intern(name)].push_back(id);
        const uint32_t outerFunction = std::exchange(m_function, id);
        const uint32_t outerLoop = std::exchange(m_loop, kNone);
        const auto *outerStatement = std::exchange(m_statement, nullptr);
        OpenScope();
        if (method)
            Declare(nullptr, "self", BindingKind::Self, nullptr, true);
        for (int32_t index = 0; index < function.argumentCount; ++index)
            if (const auto argument = function.argumentsNames.find(index); argument != function.argumentsNames.end() && argument->second)
                DeclareName(argument->second->argumentName, BindingKind::Parameter, nullptr, true);
        if (function.lpFunctionBody)
            WalkBody(function.lpFunctionBody->body);
        CloseScope();
        m_function = outerFunction;
        m_loop = outerLoop;
        m_statement = outerStatement;
        m_functions[id].end = m_now++;
        m_functions[id].last = static_cast<uint32_t>(m_functions.size() - 1);
    }

    void WalkFunctionStatement(FunctionDeclarationNode &function) {
        const size_t separator = function.functionName.find_first_of(".:");
        if (function.bAnonymousInline || function.functionName.empty()) {
            WalkFunction(function, false);
        } else if (separator != std::string::npos) {
            WalkFunction(function, function.functionName.find(':') != std::string::npos);
            Mention(&function, function.functionName.substr(0, separator), Access::Read, Use::FieldWrite, false);
        } else if (function.bIsLocalDeclaration || function.bExported) {
            // `local f = function` binds after its value, `local function f` before
            const bool sees = !function.bAnonymousInSource || function.bExported || function.bCapturesSelf;
            if (!sees)
                WalkFunction(function, false);
            Declare(&function, function.functionName, BindingKind::Function, nullptr, true);
            m_bindings.back().exported = function.bExported;
            if (sees)
                WalkFunction(function, false);
        } else {
            WalkFunction(function, false);
            Mention(&function, function.functionName, Access::Write, Use::Value, false);
        }
    }

    // `f = function` prints as `function f()` while the value carries the same name
    void Label(const std::shared_ptr<Expression> &target, const std::shared_ptr<Expression> &value) {
        auto *function = NodeAs<FunctionDeclarationNode>(value);
        const auto stored = m_byNode.find(target.get());
        if (function && stored != m_byNode.end() && function->functionName == NameOf(m_occurrences[stored->second]))
            m_labels[stored->second] = function;
    }

    void WalkScoped(const std::shared_ptr<BlockStatementNode> &block) {
        OpenScope();
        if (block)
            WalkBody(block->body);
        CloseScope();
    }

    template <typename Body> void WalkLoop(const Statement *node, Body &&body) {
        const auto id = static_cast<uint32_t>(m_loops.size());
        auto &loop = m_loops.emplace_back();
        loop.node = node;
        loop.parent = m_loop;
        loop.begin = m_now++;
        const uint32_t outer = std::exchange(m_loop, id);
        OpenScope();
        body();
        CloseScope();
        m_loop = outer;
        m_loops[id].end = m_now++;
    }

    void WalkBody(const std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &statement : body) {
            CheckDecompileDeadline();
            if (!statement)
                continue;
            const auto *outer = std::exchange(m_statement, statement.get());
            const uint32_t begin = m_now++;
            WalkStatement(statement);
            const Span span{begin, m_now++};
            if (const auto [known, fresh] = m_spans.try_emplace(statement.get(), span); !fresh)
                known->second = Span{};
            m_statement = outer;
        }
    }

    static bool SpreadsResults(const std::shared_ptr<Expression> &value) {
        return value && (value->nodeKind == ASTNodeKind::CallExpression || value->nodeKind == ASTNodeKind::MethodCallExpression ||
                         value->nodeKind == ASTNodeKind::VarArgExpression);
    }

    void WalkDeclaration(const VariableDeclarationNode &declaration) {
        const size_t first = declaration.value ? 1 : 0, count = first + declaration.extraValues.size();
        const auto valueAt = [&](size_t index) -> const std::shared_ptr<Expression> & {
            return index < first ? declaration.value : declaration.extraValues[index - first];
        };
        for (size_t index = 0; index < count; ++index)
            WalkExpression(valueAt(index));
        const auto declare = [&](const std::shared_ptr<Expression> &name, size_t index) {
            const bool own = index < count;
            const bool spread = !own && count != 0 && SpreadsResults(valueAt(count - 1));
            static const std::shared_ptr<Expression> kNoValue{};
            DeclareName(name, BindingKind::Local, own ? valueAt(index) : kNoValue, own || spread);
            if (declaration.bExported)
                if (const uint32_t binding = Of(name); binding != kNone)
                    m_bindings[binding].exported = true;
            if (own && valueAt(index) && valueAt(index)->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                Label(name, valueAt(index));
        };
        declare(declaration.identifier, 0);
        for (size_t index = 0; index < declaration.extraIdentifiers.size(); ++index)
            declare(declaration.extraIdentifiers[index], index + 1);
    }

    void WalkClass(ClassDeclarationNode &declaration) {
        WalkExpression(declaration.superclass);
        const bool binds = declaration.bLocal || declaration.bExported;
        if (binds) {
            Declare(&declaration, declaration.className, BindingKind::Class, nullptr, true);
            m_bindings.back().exported = declaration.bExported;
        }
        for (const auto &method : declaration.methods)
            if (method)
                WalkFunction(*method, false);
        if (!binds)
            Mention(&declaration, declaration.className, Access::Write, Use::Value, false);
    }

    void WalkStatement(const std::shared_ptr<Statement> &statement) {
        switch (statement->nodeKind) {
        case ASTNodeKind::ExpressionStatement:
            if (const auto &inner = static_cast<ExpressionStatementNode *>(statement.get())->expression) {
                if (inner->nodeKind == ASTNodeKind::FunctionDeclarationNode)
                    WalkFunctionStatement(*static_cast<FunctionDeclarationNode *>(inner.get()));
                else
                    WalkExpression(inner);
            }
            return;
        case ASTNodeKind::VariableDeclaration:
            WalkDeclaration(*static_cast<VariableDeclarationNode *>(statement.get()));
            return;
        case ASTNodeKind::AssignmentStatement: {
            const auto *assignment = static_cast<AssignmentStatementNode *>(statement.get());
            WalkExpression(assignment->right);
            for (const auto &value : assignment->extraRight)
                WalkExpression(value);
            WalkTarget(assignment->left, Access::Write);
            for (const auto &target : assignment->extraLeft)
                WalkTarget(target, Access::Write);
            if (assignment->extraLeft.empty())
                Label(assignment->left, assignment->right);
            return;
        }
        case ASTNodeKind::FunctionDeclarationNode:
            WalkFunctionStatement(*static_cast<FunctionDeclarationNode *>(statement.get()));
            return;
        case ASTNodeKind::ClassDeclaration:
            WalkClass(*static_cast<ClassDeclarationNode *>(statement.get()));
            return;
        case ASTNodeKind::ReturnExpression:
            for (const auto &value : static_cast<ReturnStatementNode *>(statement.get())->returnValues)
                WalkExpression(value);
            return;
        case ASTNodeKind::IfStatement: {
            const auto *branch = static_cast<IfStatementNode *>(statement.get());
            WalkExpression(branch->condition);
            WalkScoped(branch->thenBranch);
            WalkScoped(branch->elseBranch);
            return;
        }
        case ASTNodeKind::WhileStatement: {
            const auto *loop = static_cast<WhileStatementNode *>(statement.get());
            WalkLoop(loop, [&] {
                WalkExpression(loop->condition);
                WalkScoped(loop->body);
            });
            return;
        }
        case ASTNodeKind::RepeatStatement: {
            // the test sees the body's locals
            const auto *loop = static_cast<RepeatStatementNode *>(statement.get());
            WalkLoop(loop, [&] {
                if (loop->body)
                    WalkBody(loop->body->body);
                WalkExpression(loop->condition);
            });
            return;
        }
        case ASTNodeKind::ForNumeric: {
            const auto *loop = static_cast<ForNumericNode *>(statement.get());
            WalkExpression(loop->startVariable);
            WalkExpression(loop->maxIncreased);
            WalkExpression(loop->increaseBy);
            WalkLoop(loop, [&] {
                DeclareName(loop->loopVariable, BindingKind::LoopVariable, nullptr, true);
                WalkScoped(loop->lpLoopBody);
            });
            return;
        }
        case ASTNodeKind::ForGeneral: {
            const auto *loop = static_cast<ForGeneralNode *>(statement.get());
            if (const auto *call = NodeAs<CallExpressionNode>(loop->generator); call && call->arguments.size() == 1)
                if (const auto *iterator = NodeAs<IdentifierExpressionNode>(call->callee);
                    iterator && (iterator->identifier->name == "ipairs" || iterator->identifier->name == "pairs")) {
                    m_iterator = iterator;
                    m_goneOver = call->arguments.front().get();
                }
            WalkExpression(loop->generator);
            m_goneOver = nullptr;
            WalkExpression(loop->state);
            WalkExpression(loop->index);
            WalkLoop(loop, [&] {
                for (const auto &variable : loop->loopVariables)
                    DeclareName(variable, BindingKind::LoopVariable, nullptr, true);
                WalkScoped(loop->body);
            });
            return;
        }
        case ASTNodeKind::BlockStatement: {
            // only a `do` block opens a scope; any other prints into the one around it
            const auto *block = static_cast<BlockStatementNode *>(statement.get());
            if (block->bEmitAsDoBlock)
                OpenScope();
            WalkBody(block->body);
            if (block->bEmitAsDoBlock)
                CloseScope();
            return;
        }
        default:
            WalkExpression(AsExpression(statement));
            return;
        }
    }

    // Fills m_places, in the order the walk came to them.
    void ListPlaces() {
        const auto count = static_cast<uint32_t>(m_occurrences.size());
        std::vector<uint32_t> held(m_bindings.size() + 1);
        m_spelled.assign(m_names.size() + 1, 0);
        for (const auto &occurrence : m_occurrences) {
            ++m_spelled[occurrence.name + 1];
            if (occurrence.binding != kNone)
                ++held[occurrence.binding + 1];
        }
        for (size_t id = 0; id < m_bindings.size(); ++id)
            held[id + 1] += held[id];
        const uint32_t named = held.back();
        for (size_t name = 0; name < m_names.size(); ++name)
            m_spelled[name + 1] += m_spelled[name];
        m_places.resize(static_cast<size_t>(named) + count);
        for (size_t id = 0; id < m_bindings.size(); ++id)
            m_bindings[id].occurrences = std::span{m_places}.subspan(held[id], held[id + 1] - held[id]);
        std::vector<uint32_t> spelled(m_spelled.begin(), m_spelled.end() - 1);
        for (uint32_t index = 0; index < count; ++index) {
            const auto &occurrence = m_occurrences[index];
            m_places[named + spelled[occurrence.name]++] = index;
            if (occurrence.binding != kNone)
                m_places[held[occurrence.binding]++] = index;
        }
        for (auto &at : m_spelled)
            at += named;
    }

    [[nodiscard]] std::span<const uint32_t> SpelledAt(uint32_t name) const {
        // a name a rename brought in is spelled nowhere at first
        return name + 1 < m_spelled.size() ? std::span{m_places}.subspan(m_spelled[name], m_spelled[name + 1] - m_spelled[name]) : std::span<const uint32_t>{};
    }

    // A name nothing declares yet may be declared later over any binding of that name around it.
    void MarkUndeclared() {
        boost::unordered_flat_map<uint32_t, std::vector<uint32_t>> functions;
        for (const uint32_t index : m_undeclared)
            functions[m_occurrences[index].name].push_back(m_occurrences[index].function);
        for (auto &[name, from] : functions) {
            std::ranges::sort(from);
            for (const uint32_t binding : m_declared[name]) {
                const auto &around = m_functions[m_bindings[binding].function];
                const auto first = std::ranges::lower_bound(from, m_bindings[binding].function);
                if (first != from.end() && *first <= around.last)
                    m_bindings[binding].uncertain = true;
            }
        }
    }

    [[nodiscard]] bool MeansTheSameAt(const Occurrence &occurrence, uint32_t point) const {
        const uint32_t there = ResolveAt(m_names[occurrence.name], point);
        return there == occurrence.binding && (occurrence.binding == kNone || !m_bindings[occurrence.binding].uncertain);
    }

    // The functions that capture the binding by name list it under `to` from now on.
    void MoveListed(const Binding &variable, uint32_t binding, uint32_t from, uint32_t to) {
        const auto beginOf = [&](uint32_t function) { return m_functions[function].begin; };
        std::vector<uint32_t> moved;
        auto &before = m_listed[from];
        const auto first = std::ranges::lower_bound(before, variable.begin, {}, beginOf);
        const auto last = std::ranges::lower_bound(before, variable.end, {}, beginOf);
        const auto kept = std::remove_if(first, last, [&](uint32_t function) {
            if (ResolveAt(m_names[from], beginOf(function)) != binding)
                return false;
            moved.push_back(function);
            return true;
        });
        before.erase(kept, last);
        for (const uint32_t function : moved) {
            if (m_functions[function].node->RenameCapture(m_names[from], m_names[to]))
                m_listed[to].insert(std::ranges::lower_bound(m_listed[to], function), function);
        }
    }

    void RespellAt(
        uint32_t index, const std::string &old, const std::string &name, boost::unordered_flat_map<const Identifier *, std::shared_ptr<Identifier>> &renamed
    ) {
        Respell(m_occurrences[index].node, old, name, renamed);
        if (const auto label = m_labels.find(index); label != m_labels.end())
            label->second->functionName = name;
    }

    // One Identifier can serve several bindings, so a renamed one is a copy.
    static void Respell(
        ASTNode *node, const std::string &old, const std::string &name, boost::unordered_flat_map<const Identifier *, std::shared_ptr<Identifier>> &renamed
    ) {
        if (!node)
            return;
        if (node->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            auto &spelled = static_cast<FunctionDeclarationNode *>(node)->functionName;
            if (spelled.starts_with(old) && (spelled.size() == old.size() || spelled[old.size()] == '.' || spelled[old.size()] == ':'))
                spelled.replace(0, old.size(), name);
            return;
        }
        if (node->nodeKind == ASTNodeKind::ClassDeclaration) {
            static_cast<ClassDeclarationNode *>(node)->className = name;
            return;
        }
        auto &identifier = static_cast<IdentifierExpressionNode *>(node)->identifier;
        if (identifier->name == name)
            return;
        auto &copy = renamed[identifier.get()];
        if (!copy) {
            copy = MakeShared<Identifier>(*identifier);
            copy->bSynthetic = copy->bSynthetic || (old.size() > 1 && old[0] == 'v' && std::isdigit(static_cast<unsigned char>(old[1])));
            copy->name = name;
        }
        identifier = copy;
    }
};

} // namespace Fission
