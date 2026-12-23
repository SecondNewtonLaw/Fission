// Scopes non-crossing register-reuse phases in `do ... end` blocks using a linear bottom-up walk.

#pragma once
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "FissionAllocator.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <boost/unordered/unordered_flat_map.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

class ScopeBlockIntroducer {
  public:
    void Run(std::vector<std::shared_ptr<Statement>> &statements) {
        m_nameIds.clear();
        m_listRefs.clear();
        ScopeDeclarations(statements);
        m_listRefs.clear();
        Names sink;
        ProcessList(statements, sink);
        UnwrapHoistedImpls(statements);
    }

    // Lifted closure implementations must stay visible for the whole chunk; a do-block introduced
    // around them (to scope registers) would hide them from later call sites.
    static void UnwrapHoistedImpls(std::vector<std::shared_ptr<Statement>> &body) {
        std::vector<std::shared_ptr<Statement>> rebuilt;
        for (auto &stmt : body) {
            bool flattened = false;
            if (auto block = NodeCast<BlockStatementNode>(stmt); block && block->bEmitAsDoBlock) {
                const bool hasImpl = std::any_of(block->body.begin(), block->body.end(), [](const std::shared_ptr<Statement> &child) {
                    const auto fn = NodeCast<FunctionDeclarationNode>(child);
                    return fn && fn->bIsHoistedImpl;
                });
                if (hasImpl) {
                    for (auto &child : block->body)
                        rebuilt.push_back(child);
                    flattened = true;
                }
            }
            if (!flattened)
                rebuilt.push_back(stmt);
        }
        body = std::move(rebuilt);
        for (auto &stmt : body)
            ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &child) { UnwrapHoistedImpls(child); });
    }

  private:
    // names are interned per run; sets hold the ids
    using Names = boost::unordered_flat_set<uint32_t>;
    boost::unordered_flat_map<std::string, uint32_t> m_nameIds;
    // refs of a list ScopeDeclarations finished: wrapping in blocks never changes what a list references
    boost::unordered_flat_map<const std::vector<std::shared_ptr<Statement>> *, Names> m_listRefs;

    uint32_t Intern(const std::string &name) { return m_nameIds.try_emplace(name, static_cast<uint32_t>(m_nameIds.size())).first->second; }

    template <class Captured> void InsertAll(const Captured &names, Names &out) {
        for (const auto &name : names)
            out.insert(Intern(name));
    }

    // Names a statement reads (or writes) at this lexical level. A nested function body is another
    // scope: only the names it captures from here count as uses here.
    void CollectExprRefs(const std::shared_ptr<Expression> &expr, Names &refs) {
        if (!expr)
            return;
        if (auto id = NodeCast<IdentifierExpressionNode>(expr); id && id->identifier) {
            refs.insert(Intern(id->identifier->name));
            return;
        }
        if (auto fn = NodeCast<FunctionDeclarationNode>(expr)) {
            InsertAll(fn->capturedNames, refs);
            return;
        }
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { CollectExprRefs(child, refs); });
    }

    // `function M.f` / `function M:f` writes through the base binding M; `function f` writes f.
    void InsertFunctionPathRef(const std::shared_ptr<FunctionDeclarationNode> &fn, Names &refs) {
        if (fn->bIsLocalDeclaration || fn->bAnonymousInline || fn->functionName.empty())
            return;
        refs.insert(Intern(fn->functionName.substr(0, fn->functionName.find_first_of(".:"))));
    }

    // A binding's own name is not a use of an outer binding: counting it made every redeclaration
    // look like a use of the previous one, so lifetimes of repeated `local temporary` phases chained
    // into one ever-growing block.
    void CollectStatementRefs(const std::shared_ptr<Statement> &stmt, Names &refs) {
        if (!stmt)
            return;
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt)) {
            InsertAll(fn->capturedNames, refs);
            InsertFunctionPathRef(fn, refs);
            return;
        }
        if (auto declaration = NodeCast<VariableDeclarationNode>(stmt)) {
            CollectExprRefs(declaration->value, refs); // the declared identifier is the binding, not a read
            return;
        }
        if (auto expression = NodeCast<ExpressionStatementNode>(stmt)) {
            if (auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration) {
                CollectExprRefs(call->callee, refs);
                for (const auto &arg : call->arguments)
                    CollectExprRefs(arg, refs);
                return;
            }
            if (auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration) {
                CollectExprRefs(call->calledOn, refs);
                for (const auto &arg : call->arguments)
                    CollectExprRefs(arg, refs);
                return;
            }
        }
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) { CollectExprRefs(expr, refs); });
        ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) {
            if (const auto settled = m_listRefs.find(&body); settled != m_listRefs.end()) {
                refs.insert(settled->second.begin(), settled->second.end());
                return;
            }
            for (const auto &child : body)
                CollectStatementRefs(child, refs);
        });
    }

    // Scope every nested list, not just function bodies: an inlined region can put hundreds of
    // temporaries in one branch body, and Luau rejects a function with more than 200 locals in
    // scope. Each child block is its own lifetime window.
    void RecurseFunctionBodies(const std::shared_ptr<Statement> &stmt) {
        if (!stmt)
            return;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &expr) {
            const auto fn = NodeCast<FunctionDeclarationNode>(expr);
            if (!fn || !fn->lpFunctionBody)
                return;
            ScopeDeclarations(fn->lpFunctionBody->body);
        });
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->lpFunctionBody) {
            ScopeDeclarations(fn->lpFunctionBody->body);
            return;
        }
        // A repeat body is not a closed scope: its `until` condition is evaluated inside it and may
        // read a body local. ProcessList gets those condition refs as live-out; the interval pass
        // does not, so scoping the list here would hide the binding from the condition.
        if (const auto repeat = NodeCast<RepeatStatementNode>(stmt); repeat && repeat->body) {
            for (const auto &child : repeat->body->body)
                RecurseFunctionBodies(child);
            return;
        }
        ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) { ScopeDeclarations(body); });
    }

    static bool IsExported(const std::shared_ptr<Statement> &stmt) {
        const auto *variable = NodeAs<VariableDeclarationNode>(stmt);
        const auto *function = NodeAs<FunctionDeclarationNode>(stmt);
        const auto *type = NodeAs<ClassDeclarationNode>(stmt);
        return (variable && variable->bExported) || (function && function->bExported) || (type && type->bExported);
    }

    // Module-level constructs (`export ...`, class declarations) must stay in the list they belong to:
    // wrapping one in a `do ... end` detaches it from the module's export surface.
    static bool IsModuleLevel(const std::shared_ptr<Statement> &stmt) {
        if (!stmt)
            return false;
        if (NodeCast<ClassDeclarationNode>(stmt) != nullptr || IsExported(stmt))
            return true;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsHoistedImpl)
            return true;
        return false;
    }

    // A statement that only introduces a binding (or is a comment) for register-lifetime purposes.
    static bool IsDeclarationOnly(const std::shared_ptr<Statement> &stmt) {
        if (!stmt)
            return true;
        if (NodeCast<CommentNode>(stmt) != nullptr)
            return true;
        if (NodeCast<VariableDeclarationNode>(stmt) != nullptr)
            return true;
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration)
            return true;
        const auto expression = NodeCast<ExpressionStatementNode>(stmt);
        if (!expression)
            return false;
        if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
            return true;
        if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
            return true;
        return false;
    }

    // Every name a statement binds as a fresh local in this list.
    static void CollectDeclaredNames(const std::shared_ptr<Statement> &stmt, std::vector<std::string> &out) {
        if (!stmt)
            return;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(stmt)) {
            if (const auto id = NodeCast<IdentifierExpressionNode>(declaration->identifier); id && id->identifier)
                out.push_back(id->identifier->name);
            return;
        }
        if (const auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && !fn->bAnonymousInline) {
            out.push_back(fn->functionName);
            return;
        }
        if (const auto declaration = NodeCast<ClassDeclarationNode>(stmt); declaration && declaration->bLocal) {
            out.push_back(declaration->className);
            return;
        }
        const auto collectRets = [&](const std::vector<std::shared_ptr<Expression>> &rets) {
            for (const auto &ret : rets)
                if (const auto id = NodeCast<IdentifierExpressionNode>(ret); id && id->identifier)
                    out.push_back(id->identifier->name);
        };
        if (const auto expression = NodeCast<ExpressionStatementNode>(stmt)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                collectRets(call->rets);
            else if (const auto call = NodeCast<NameCallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration)
                collectRets(call->rets);
        }
    }

    // Per-binding last use in this list. A use extends the latest declaration of that name at or before
    // it, so a later declaration of the same name opens a fresh binding instead of reusing the old one:
    // phases like `do local temporary = {...}; use(temporary) end` stay separate.
    std::vector<size_t> BindingLastUses(
        const std::vector<std::shared_ptr<Statement>> &body, const std::vector<Names> &refs,
        const std::vector<std::vector<std::string>> &declNames
    ) {
        const size_t n = body.size();
        std::vector<size_t> lifeLastUse(n, 0);
        boost::unordered_flat_map<uint32_t, size_t> currentDecl;
        for (size_t i = 0; i < n; ++i) {
            for (const auto name : refs[i])
                if (const auto it = currentDecl.find(name); it != currentDecl.end())
                    lifeLastUse[it->second] = i;
            for (const auto &name : declNames[i])
                currentDecl[Intern(name)] = i;
        }
        return lifeLastUse;
    }

    // A block scopes away every binding declared inside it, so its end must cover the last use of each
    // of them; otherwise an inner declaration used later silently turns into a global write. Each
    // declaration's region is its own span chained through every declaration span it overlaps to the
    // right; merging those spans right to left on a stack answers every start in one pass.
    static std::vector<size_t> EnclosedRegionEnds(const std::vector<std::vector<std::string>> &declNames, const std::vector<size_t> &lifeLastUse) {
        std::vector<size_t> ends(declNames.size(), 0);
        std::vector<std::pair<size_t, size_t>> merged;
        for (size_t d = declNames.size(); d-- > 0;) {
            if (declNames[d].empty())
                continue;
            size_t end = (std::max)(d, lifeLastUse[d]);
            while (!merged.empty() && merged.back().first <= end) {
                end = (std::max)(end, merged.back().second);
                merged.pop_back();
            }
            merged.emplace_back(d, end);
            ends[d] = end;
        }
        return ends;
    }

    // A declaration whose uses all sit inside one contiguous run of this list is wrapped in its own
    // `do ... end`. The lifter hoists names to the lowest scope dominating every access; for a big
    // script that leaves dozens of function-scope locals alive to the end, and Luau's 200-register
    // limit rejects the recompile although the original compiled fine. Wrapping ends the binding's
    // lifetime at its last use.
    void ScopeDeclarations(std::vector<std::shared_ptr<Statement>> &body) {
        for (const auto &stmt : body)
            RecurseFunctionBodies(stmt);

        const size_t n = body.size();
        std::vector<Names> refs(n);
        for (size_t i = 0; i < n; ++i)
            CollectStatementRefs(body[i], refs[i]);
        auto &listRefs = m_listRefs[&body];
        listRefs.clear();
        for (const auto &statementRefs : refs)
            listRefs.insert(statementRefs.begin(), statementRefs.end());
        if (n < 3)
            return;
        std::vector<std::vector<std::string>> declNames(n);
        for (size_t i = 0; i < n; ++i)
            CollectDeclaredNames(body[i], declNames[i]);
        const std::vector<size_t> lifeLastUse = BindingLastUses(body, refs, declNames);

        // Without blocks every binding of this list stays live to its end; a block is only worth its
        // nesting when that approaches Luau's 200-local limit or a later redeclaration would be renamed.
        constexpr size_t kLocalPressure = 150;
        size_t declaredCount = 0;
        std::unordered_map<std::string, size_t> lastDecl;
        for (size_t i = 0; i < n; ++i) {
            declaredCount += declNames[i].size();
            for (const auto &name : declNames[i])
                lastDecl[name] = i;
        }
        const bool pressure = declaredCount >= kLocalPressure;
        const std::vector<size_t> regionEnds = EnclosedRegionEnds(declNames, lifeLastUse);
        std::vector<size_t> moduleLevelBefore(n + 1, 0), declarationOnlyBefore(n + 1, 0);
        for (size_t i = 0; i < n; ++i) {
            moduleLevelBefore[i + 1] = moduleLevelBefore[i] + IsModuleLevel(body[i]);
            declarationOnlyBefore[i + 1] = declarationOnlyBefore[i] + IsDeclarationOnly(body[i]);
        }

        std::vector<std::pair<size_t, size_t>> intervals;
        for (size_t d = 0; d < n; ++d) {
            if (declNames[d].empty() || IsModuleLevel(body[d]))
                continue;
            if (!pressure && !std::any_of(declNames[d].begin(), declNames[d].end(), [&](const std::string &name) { return lastDecl[name] > d; }))
                continue;
            const size_t lastUse = lifeLastUse[d];
            // a binding that dies with the list gains nothing from a block
            if (lastUse <= d || lastUse + 1 >= n)
                continue;
            // enclosing declarations can pull the region to the list end; a block that spans the whole
            // list scopes nothing away and would only hide top-level constructs from later passes
            const size_t regionEnd = regionEnds[d];
            if (regionEnd + 1 >= n)
                continue;
            if (moduleLevelBefore[regionEnd + 1] != moduleLevelBefore[d])
                continue;
            // A region holding only declarations ends no observable lifetime: the values are consumed by
            // later statements (which the region would have to include) or by closures that keep them.
            if (declarationOnlyBefore[regionEnd + 1] - declarationOnlyBefore[d] == regionEnd + 1 - d)
                continue;
            intervals.emplace_back(d, regionEnd);
        }
        if (intervals.empty())
            return;

        std::vector<size_t> intervalEnd(n, 0);
        for (const auto [start, end] : intervals)
            intervalEnd[start] = (std::max)(intervalEnd[start], end + 1);

        struct OpenBlock {
            std::shared_ptr<BlockStatementNode> block;
            size_t end;
        };
        std::vector<std::shared_ptr<Statement>> rebuilt;
        std::vector<OpenBlock> open;
        const auto append = [&](const std::shared_ptr<Statement> &statement) {
            if (open.empty())
                rebuilt.push_back(statement);
            else
                open.back().block->body.push_back(statement);
        };
        for (size_t i = 0; i < n; ++i) {
            if (intervalEnd[i] != 0) {
                auto block = Fission::MakeShared<BlockStatementNode>();
                block->bEmitAsDoBlock = true;
                append(block);
                // a child that outlives every enclosing block extends it rather than escaping it
                for (auto &outer : open)
                    outer.end = (std::max)(outer.end, intervalEnd[i]);
                open.push_back({block, intervalEnd[i]});
            }
            append(body[i]);
            while (!open.empty() && open.back().end == i + 1)
                open.pop_back();
        }
        body = std::move(rebuilt);
    }

    // Scope each child list before splitting this list at local redefinitions.
    void ProcessList(
        std::vector<std::shared_ptr<Statement>> &stmts, Names &refsOut, const Names *liveOut = nullptr, Names *capturesOut = nullptr
    ) {
        MergeSplitDeclarations(stmts);
        const size_t n = stmts.size();
        if (n == 0)
            return;

        std::vector<Names> refs(n);
        std::vector<Names> captures(n);
        std::vector<std::string> declName(n);
        bool bailMulti = false;
        for (size_t i = 0; i < n; ++i) {
            Fission::CheckDecompileDeadline();
            bool multi = false;
            declName[i] = DeclaredLocalName(stmts[i], multi);
            if (multi)
                bailMulti = true; // a statement binding >1 local: phase scoping unsupported, leave as-is
            ProcessStatement(stmts[i], refs[i], captures[i]);
            if (capturesOut)
                capturesOut->insert(captures[i].begin(), captures[i].end());
        }
        if (bailMulti) {
            for (auto &r : refs)
                for (const auto &nm : r)
                    refsOut.insert(nm);
            return;
        }

        auto bubble = [&]() {
            for (auto &r : refs)
                for (const auto &nm : r)
                    refsOut.insert(nm);
        };

        // Cut before every redefinition (a `local X` whose name was already declared earlier in this
        // list), pulling the next phase's leading comments along.
        std::vector<size_t> cuts;
        {
            std::unordered_set<std::string> seen;
            size_t segStart = 0;
            for (size_t i = 0; i < n; ++i) {
                if (!declName[i].empty() && seen.count(declName[i]) != 0) {
                    size_t cut = i;
                    while (cut > segStart && NodeCast<CommentNode>(stmts[cut - 1]) != nullptr)
                        --cut;
                    if (cut > segStart) {
                        cuts.push_back(cut);
                        segStart = cut;
                    }
                }
                if (!declName[i].empty())
                    seen.insert(declName[i]);
            }
        }
        if (cuts.empty()) {
            bubble();
            return;
        }

        // Per-lifetime last use, keyed by declaration index. A use at i extends the lifetime of the
        // latest declaration of that name at or before i, so a binding is NOT considered live past a
        // later redefinition of the same name (uses after the redefinition belong to the new binding).
        // A declaration's own bound name is excluded from its ref-set by ProcessStatement, so a
        // redefinition whose RHS does not read the old binding does not block its own cut.
        boost::unordered_flat_map<uint32_t, size_t> currentDecl;
        std::vector<size_t> lifeLastUse(n);
        std::vector<size_t> previousDeclaration(n, n);
        for (size_t i = 0; i < n; ++i) {
            for (const auto &nm : refs[i]) {
                auto it = currentDecl.find(nm);
                if (it != currentDecl.end())
                    lifeLastUse[it->second] = i;
            }
            if (!declName[i].empty()) {
                const auto [current, inserted] = currentDecl.try_emplace(Intern(declName[i]), i);
                if (!inserted) {
                    previousDeclaration[i] = current->second;
                    current->second = i;
                }
            }
        }
        if (liveOut)
            for (const auto &nm : *liveOut)
                if (auto it = currentDecl.find(nm); it != currentDecl.end())
                    lifeLastUse[it->second] = n;

        const auto originalCuts = cuts;
        for (size_t s = 0; s < cuts.size(); ++s) {
            const size_t previous = s == 0 ? 0 : originalCuts[s - 1];
            const size_t next = s + 1 < originalCuts.size() ? originalCuts[s + 1] : n;
            for (size_t i = previous; i < originalCuts[s]; ++i) {
                if (!declName[i].empty() && lifeLastUse[i] >= originalCuts[s] && lifeLastUse[i] < next)
                    cuts[s] = (std::min)(cuts[s], i);
            }
        }
        std::sort(cuts.begin(), cuts.end());
        cuts.erase(std::unique(cuts.begin(), cuts.end()), cuts.end());

        std::vector<size_t> bounds;
        bounds.reserve(cuts.size() + 2);
        bounds.push_back(0);
        for (size_t c : cuts)
            bounds.push_back(c);
        bounds.push_back(n);
        const size_t segCount = bounds.size() - 1;

        // segEndAt[i] = end (exclusive) of the segment containing i.
        std::vector<size_t> segEndAt(n, n);
        for (size_t s = 0; s < segCount; ++s)
            for (size_t i = bounds[s]; i < bounds[s + 1]; ++i)
                segEndAt[i] = bounds[s + 1];

        // crossing[d]: the lifetime declared at d is used at or after its segment's end (a do-block
        // around that segment would scope it away). A lifetime with no use is dead -> non-crossing.
        std::vector<bool> crossing(n, false);
        for (size_t i = 0; i < n; ++i) {
            if (declName[i].empty())
                continue;
            crossing[i] = lifeLastUse[i] >= segEndAt[i];
        }

        for (size_t i = n; i-- > 0;) {
            if (declName[i].empty() || !crossing[i] || previousDeclaration[i] == n || !CanDemoteLocal(stmts[i]))
                continue;
            const uint32_t declared = Intern(declName[i]);
            const bool initializerCapturesPrevious = captures[i].contains(declared) && !NodeCast<FunctionDeclarationNode>(stmts[i]);
            const bool previousFunctionCapturesSelf =
                captures[previousDeclaration[i]].contains(declared) && NodeCast<FunctionDeclarationNode>(stmts[previousDeclaration[i]]);
            if (initializerCapturesPrevious || previousFunctionCapturesSelf ||
                std::any_of(captures.begin() + previousDeclaration[i] + 1, captures.begin() + i, [&](const auto &names) {
                    return names.contains(declared);
                }))
                continue;
            crossing[previousDeclaration[i]] = true;
            DemoteLocal(stmts[i]);
            declName[i].clear();
            crossing[i] = false;
        }

        std::vector<bool> wrapped(segCount, false);
        for (size_t s = 0; s < segCount; ++s) {
            bool hasLocal = false;
            bool hasCrossing = false;
            for (size_t i = bounds[s]; i < bounds[s + 1]; ++i) {
                hasLocal |= !declName[i].empty();
                hasCrossing |= (!declName[i].empty() && crossing[i]) || IsExported(stmts[i]);
            }
            wrapped[s] = hasLocal && !hasCrossing;
        }

        std::vector<std::shared_ptr<Statement>> rebuilt;
        for (size_t s = 0; s < segCount; ++s) {
            std::vector<std::shared_ptr<Statement>> seg;
            for (size_t i = bounds[s]; i < bounds[s + 1]; ++i)
                seg.push_back(stmts[i]);
            if (seg.empty())
                continue;
            if (wrapped[s]) {
                // keep leading comments (e.g. the function-info block) outside the do-block
                size_t lead = 0;
                while (lead < seg.size() && NodeCast<CommentNode>(seg[lead]) != nullptr)
                    ++lead;
                for (size_t k = 0; k < lead; ++k)
                    rebuilt.push_back(seg[k]);
                if (lead < seg.size()) {
                    auto block = Fission::MakeShared<BlockStatementNode>();
                    block->bEmitAsDoBlock = true;
                    block->body.assign(seg.begin() + lead, seg.end());
                    rebuilt.push_back(block);
                }
            } else {
                rebuilt.insert(rebuilt.end(), seg.begin(), seg.end());
            }
        }
        stmts = std::move(rebuilt);

        bubble();
    }

    // Merging `local x` with the following `x = <rhs>` changes what a closure in <rhs> sees: `local f = function() f() end`
    // does not put `f` in scope for the body, while `local f; f = function() f() end` does.
    static bool CapturesNameInClosure(const std::shared_ptr<Expression> &expr, const std::string &name) {
        return DeclarationHoister::CapturesNameInClosure(expr, name);
    }

    // `local X` immediately followed by `X = <rhs>` means "evaluate <rhs> against the binding that
    // was in scope, then rebind X": the lifter separates the pair so a `local function` can capture
    // the new binding. Leaving them apart lets a later scope wrap the declaration away from its
    // assignment; the RHS then reads the fresh nil instead of the value it was lifted from.
    static void MergeSplitDeclarations(std::vector<std::shared_ptr<Statement>> &body) {
        DeclarationHoister::EffectCache effects;
        std::optional<DeclarationHoister::ReferenceCaptureScan> scan;
        for (size_t i = 0; i + 1 < body.size();) {
            auto declaration = NodeCast<VariableDeclarationNode>(body[i]);
            auto assignment = NodeCast<AssignmentStatementNode>(body[i + 1]);
            if (declaration == nullptr || assignment == nullptr || declaration->value != nullptr || declaration->bConst) {
                ++i;
                continue;
            }
            const auto declared = NodeCast<IdentifierExpressionNode>(declaration->identifier);
            const auto assigned = NodeCast<IdentifierExpressionNode>(assignment->left);
            if (declared == nullptr || assigned == nullptr || !declared->identifier || !assigned->identifier || declared->identifier->bHeldRegister ||
                declared->identifier->name != assigned->identifier->name || CapturesNameInClosure(assignment->right, declared->identifier->name)) {
                ++i;
                continue;
            }
            if (!DeclarationHoister::ExpressionMentions(assignment->right, declared->identifier->name)) {
                if (!scan)
                    scan.emplace(body, effects);
                if (scan->Keeps(i + 2, declared->identifier->name)) {
                    ++i;
                    continue;
                }
            }
            declaration->value = assignment->right;
            body.erase(body.begin() + static_cast<std::ptrdiff_t>(i) + 1);
            if (scan)
                scan->Erased();
        }
    }

    // Single local name a statement binds as a fresh local (the redefinition trigger), or "".
    // The lifter emits `local` from four node kinds: VariableDeclaration, a local FunctionDeclaration,
    // and a Call / NameCall whose result is bound (rets + bIsLocalDeclaration). Sets `multi` when a
    // statement binds more than one local (or via a non-identifier target); multi-name phase scoping
    // is unsupported, so the caller leaves the whole list untouched.
    static std::string DeclaredLocalName(const std::shared_ptr<Statement> &stmt, bool &multi) {
        multi = false;
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            if (auto id = NodeCast<IdentifierExpressionNode>(decl->identifier); id && id->identifier)
                return id->identifier->name;
            return "";
        }
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt); fn && fn->bIsLocalDeclaration && !fn->bAnonymousInline)
            return fn->functionName;
        if (auto declaration = NodeCast<ClassDeclarationNode>(stmt); declaration && declaration->bLocal)
            return declaration->className;
        // call-result local, e.g. `local v = o:m()`; usually an ExpressionStatement wrapping the call.
        if (auto inner = LocalDeclCall(stmt)) {
            if (auto c = NodeCast<CallExpressionNode>(inner))
                return SingleRetName(c->rets, multi);
            if (auto nc = NodeCast<NameCallExpressionNode>(inner))
                return SingleRetName(nc->rets, multi);
        }
        return "";
    }

    static bool CanDemoteLocal(const std::shared_ptr<Statement> &stmt) {
        if (auto declaration = NodeCast<VariableDeclarationNode>(stmt))
            return declaration->value != nullptr;
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt))
            return fn->bIsLocalDeclaration && !fn->bAnonymousInline;
        return LocalDeclCall(stmt) != nullptr;
    }

    static void DemoteLocal(std::shared_ptr<Statement> &stmt) {
        if (auto declaration = NodeCast<VariableDeclarationNode>(stmt)) {
            stmt = Fission::MakeShared<AssignmentStatementNode>(declaration->identifier, declaration->value);
            return;
        }
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt)) {
            fn->bIsLocalDeclaration = false;
            return;
        }
        if (auto call = NodeCast<CallExpressionNode>(LocalDeclCall(stmt)))
            call->bIsLocalDeclaration = false;
        else if (auto nameCall = NodeCast<NameCallExpressionNode>(LocalDeclCall(stmt)))
            nameCall->bIsLocalDeclaration = false;
    }

    // The underlying Call/NameCall of a call-result local declaration (`local rets = f()`), whether it
    // sits directly in the list or inside an ExpressionStatement; nullptr if the statement is not one.
    static std::shared_ptr<Expression> LocalDeclCall(const std::shared_ptr<Statement> &stmt) {
        std::shared_ptr<Expression> e;
        if (auto es = NodeCast<ExpressionStatementNode>(stmt))
            e = es->expression;
        else
            e = NodeCast<Expression>(stmt);
        if (auto c = NodeCast<CallExpressionNode>(e); c && c->bIsLocalDeclaration && !c->rets.empty())
            return c;
        if (auto nc = NodeCast<NameCallExpressionNode>(e); nc && nc->bIsLocalDeclaration && !nc->rets.empty())
            return nc;
        return nullptr;
    }

    static std::string SingleRetName(const std::vector<std::shared_ptr<Expression>> &rets, bool &multi) {
        if (rets.size() != 1) {
            multi = true; // `local a, b = f()`; unsupported
            return "";
        }
        auto id = NodeCast<IdentifierExpressionNode>(rets[0]);
        if (!id || !id->identifier) {
            multi = true; // non-identifier bind target; bail conservatively
            return "";
        }
        return id->identifier->name;
    }

    // Collect the names a statement REFERENCES (uses/writes), recursing into nested blocks and inline
    // closures (which are scoped in passing). A declaration's own bound name is excluded so it does
    // not count as a use of itself.
    void ProcessStatement(const std::shared_ptr<Statement> &stmt, Names &refs, Names &captures) {
        if (!stmt)
            return;
        if (auto decl = NodeCast<VariableDeclarationNode>(stmt)) {
            ScanExpr(decl->value, refs, captures); // RHS only; the bound LHS name is the declaration, not a use
            return;
        }
        if (auto fn = NodeCast<FunctionDeclarationNode>(stmt)) {
            InsertAll(fn->capturedNames, captures);
            if (fn->lpFunctionBody)
                ProcessList(fn->lpFunctionBody->body, refs);
            return;
        }
        if (auto es = NodeCast<ExpressionStatementNode>(stmt)) {
            ScanCallOrExpr(es->expression, refs, captures);
            return;
        }
        if (NodeCast<CallExpressionNode>(stmt) || NodeCast<NameCallExpressionNode>(stmt)) {
            ScanCallOrExpr(NodeCast<Expression>(stmt), refs, captures);
            return;
        }
        if (auto expr = NodeCast<Expression>(stmt)) {
            ScanExpr(expr, refs, captures);
            return;
        }
        // an assignment's bare-identifier LHS write to a scoped-away local is unsafe, so targets count as uses
        const auto repeat = NodeCast<RepeatStatementNode>(stmt);
        Names conditionRefs;
        ForEachStatementExpression(stmt, [&](const std::shared_ptr<Expression> &e) { ScanExpr(e, repeat ? conditionRefs : refs, captures); });
        refs.insert(conditionRefs.begin(), conditionRefs.end());
        ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &body) { ProcessList(body, refs, repeat ? &conditionRefs : nullptr, &captures); });
    }

    // Scan a call used as a statement: callee/args are uses; rets are uses only when the call is NOT
    // a local declaration (a local decl's rets are the bound names). Falls back to a plain expression
    // scan when `e` is not a call.
    void ScanCallOrExpr(const std::shared_ptr<Expression> &e, Names &refs, Names &captures) {
        if (auto c = NodeCast<CallExpressionNode>(e)) {
            ScanExpr(c->callee, refs, captures);
            for (const auto &a : c->arguments)
                ScanExpr(a, refs, captures);
            if (!c->bIsLocalDeclaration)
                for (const auto &r : c->rets)
                    ScanExpr(r, refs, captures);
            return;
        }
        if (auto nc = NodeCast<NameCallExpressionNode>(e)) {
            ScanExpr(nc->calledOn, refs, captures);
            for (const auto &a : nc->arguments)
                ScanExpr(a, refs, captures);
            if (!nc->bIsLocalDeclaration)
                for (const auto &r : nc->rets)
                    ScanExpr(r, refs, captures);
            return;
        }
        ScanExpr(e, refs, captures);
    }

    void ScanExpr(const std::shared_ptr<Expression> &expr, Names &refs, Names &captures) {
        if (!expr)
            return;
        if (expr->nodeKind == ASTNodeKind::IdentifierExpression) {
            const auto id = std::static_pointer_cast<IdentifierExpressionNode>(expr);
            if (id->identifier)
                refs.insert(Intern(id->identifier->name));
            return;
        }
        if (expr->nodeKind == ASTNodeKind::FunctionDeclarationNode) {
            const auto fn = std::static_pointer_cast<FunctionDeclarationNode>(expr);
            InsertAll(fn->capturedNames, captures);
            if (fn->lpFunctionBody)
                ProcessList(fn->lpFunctionBody->body, refs); // scope inside inline closures too
            return;
        }
        ForEachSubExpression(expr, [&](const std::shared_ptr<Expression> &child) { ScanExpr(child, refs, captures); });
    }
};
