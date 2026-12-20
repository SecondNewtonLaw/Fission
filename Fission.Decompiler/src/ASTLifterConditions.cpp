//
// Created by Dottik on 23/9/2026.
//

#include "ASTLifter.hpp"
#include "ASTLifterShared.hpp"
#include "FissionAllocator.hpp"

#include <algorithm>
#include <functional>
#include <map>
#include <limits>
#include <queue>
#include <set>

#ifndef NDEBUG
#if defined(__clang__)
#pragma clang optimize off
#endif
#endif

std::optional<ASTLifter::BoolMaterialization> ASTLifter::DetectBooleanMaterialization(uint32_t headerId, bool build) {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (headerId >= blocks.size())
        return std::nullopt;
    const auto &H = blocks[headerId];
    if (!H.ifStatementTrue.has_value() || !H.ifStatementFalse.has_value() || !H.lpTail)
        return std::nullopt;

    const uint32_t tIdx = *H.ifStatementTrue;  // jump-taken target
    const uint32_t fIdx = *H.ifStatementFalse; // fall-through
    if (tIdx >= blocks.size() || fIdx >= blocks.size())
        return std::nullopt;

    auto firstReal = [&](const BasicBlock &blk) -> const LiftedInstruction * {
        if (!blk.lpHead || !blk.lpTail)
            return nullptr;
        for (int i = blk.lpHead->instructionIndex; i <= blk.lpTail->instructionIndex; ++i) {
            const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
            if (ins.operation != LiftedOperation::NOP)
                return &ins;
        }
        return nullptr;
    };
    auto countReal = [&](const BasicBlock &blk) -> int {
        if (!blk.lpHead || !blk.lpTail)
            return 0;
        int c = 0;
        for (int i = blk.lpHead->instructionIndex; i <= blk.lpTail->instructionIndex; ++i)
            if (m_currentFunction->lpLiftedFunction->instructions[i].operation != LiftedOperation::NOP)
                ++c;
        return c;
    };
    auto isBoolLoad = [](const LiftedInstruction *ins) {
        return ins && ins->operands.size() >= 2 && ins->operands[0].type == LiftedOperandType::Register &&
               ins->operands[1].type == LiftedOperandType::ImmediateBool;
    };

    // Fall-through block F: exactly one real instruction, a `LOADB Rd,bF` that jumps over T
    // into the merge M, and reached only from the header.
    const auto &F = blocks[fIdx];
    if (countReal(F) != 1)
        return std::nullopt;
    const LiftedInstruction *fLoad = firstReal(F);
    if (!fLoad || fLoad->operation != LiftedOperation::LOADNJUMP || !isBoolLoad(fLoad))
        return std::nullopt;
    if (F.successors.size() != 1 || F.predecessors.size() != 1 || F.predecessors[0] != headerId)
        return std::nullopt;
    const uint32_t mIdx = F.successors[0];

    // Jump target T: exactly `LOADB Rd,bT` for the same register, falling into M.
    const auto &T = blocks[tIdx];
    if (countReal(T) != 1)
        return std::nullopt;
    const LiftedInstruction *tLoad = firstReal(T);
    if (!tLoad || tLoad->operation != LiftedOperation::LOAD || !isBoolLoad(tLoad))
        return std::nullopt;
    if (T.successors.size() != 1 || T.successors[0] != mIdx || T.predecessors.size() != 1 || T.predecessors[0] != headerId)
        return std::nullopt;

    const uint8_t reg = fLoad->operands[0].value.reg;
    if (tLoad->operands[0].value.reg != reg)
        return std::nullopt;
    const bool bF = fLoad->operands[1].value.imm.b;
    const bool bT = tLoad->operands[1].value.imm.b;
    if (bF == bT)
        return std::nullopt; // not a true/false split; leave it alone.

    // The merge must be entered only from the two loads, so that `reg` is provably the diamond's boolean; a loop the merge
    // heads comes back to it from inside, past the diamond
    if (mIdx >= blocks.size() ||
        std::ranges::count_if(blocks[mIdx].predecessors, [&](uint32_t pred) { return pred == tIdx || pred == fIdx; }) != 2 ||
        std::ranges::any_of(blocks[mIdx].predecessors, [&](uint32_t pred) {
            return pred != tIdx && pred != fIdx && !BlockDominates(static_cast<int32_t>(mIdx), static_cast<int32_t>(pred));
        }))
        return std::nullopt;
    if (!build)
        return BoolMaterialization{nullptr, mIdx};

    // Only collapse genuine condition jumps; LiftCondition yields BooleanLiteral
    // for opcodes it cannot turn into a comparison/truth test.
    auto cond = LiftCondition(H.lpTail);
    if (!cond || AsLiteral<BooleanLiteralNode>(cond))
        return std::nullopt;

    // Control reaches T directly when the jump is taken (cond true -> bT) and via
    // F when it is not (cond false -> bF). So reg == cond when bT is true, else !cond.
    std::shared_ptr<Expression> value = (bT && !bF) ? cond : InvertCondition(cond);

    LiftedOperand target = tLoad->operands[0];
    for (const auto &phi : blocks[mIdx].phiNodes)
        if (phi.operands[0].value.reg == reg)
            target = phi.operands[0];
    const bool isDefined = m_definedRegisters.contains(reg);
    const bool isParameter = reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams;
    auto ident = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(target)));

    std::shared_ptr<Statement> assignment;
    if ((target.ssaVersion <= 1 && !isParameter) || !isDefined)
        assignment = Fission::MakeShared<VariableDeclarationNode>(ident, value);
    else
        assignment = Fission::MakeShared<AssignmentStatementNode>(ident, value);
    m_definedRegisters.insert(reg);

    // Consume both boolean loads so block lifting does not re-emit them.
    m_emission.MarkEmitted(fLoad->instructionIndex);
    m_emission.MarkEmitted(tLoad->instructionIndex);

    return BoolMaterialization{assignment, mIdx};
}

// `name` is the rendered spelling a debug local bound to `rendered` can take: the name itself, or the
// name with the pass's numeric shadow suffix (`n5_2`).
static bool RendersAsDebugLocal(std::string_view name, std::string_view rendered) {
    if (name == rendered)
        return true;
    return name.size() > rendered.size() + 1 && name.starts_with(rendered) && name[rendered.size()] == '_' &&
           std::ranges::all_of(name.substr(rendered.size() + 1), [](char c) { return c >= '0' && c <= '9'; });
}

void ASTLifter::HoistPhiLocals(
    int32_t mergeIdx, uint32_t stopBlockId, uint32_t headerBlockId, int32_t headerIndex, const std::shared_ptr<IfStatementNode> &ifStmt,
    std::vector<std::shared_ptr<Statement>> &nodes, const boost::unordered_flat_set<int32_t> &definedBeforeBranches
) {
    if (mergeIdx < 0 || mergeIdx >= static_cast<int32_t>(m_currentFunction->basicBlocks.size()))
        return;

    const auto &mergeBlock = m_currentFunction->basicBlocks[mergeIdx];
    if (mergeBlock.phiNodes.empty())
        return;

    // Top-level statements of a branch body; null-safe.
    auto branchBody = [](const std::shared_ptr<BlockStatementNode> &branch) -> std::vector<std::shared_ptr<Statement>> * {
        return branch ? &branch->body : nullptr;
    };

    std::vector<std::vector<std::shared_ptr<Statement>> *> branches;
    if (auto *b = branchBody(ifStmt->thenBranch))
        branches.push_back(b);
    if (auto *b = branchBody(ifStmt->elseBranch))
        branches.push_back(b);

    // Does `block` run before the test? A value produced there is live at the branch and is what the
    // merge names, so it belongs to a binding that already exists.
    const auto dominatesHeader = [&](int32_t block) {
        if (block < 0)
            return false;
        return block == static_cast<int32_t>(headerBlockId) || BlockDominates(block, static_cast<int32_t>(headerBlockId));
    };

    // Names this block already declares: a second `local` of the same name would shadow the first.
    std::optional<std::unordered_set<std::string>> declared;
    const auto declaredInBlock = [&]() -> std::unordered_set<std::string> & {
        if (!declared) {
            declared.emplace();
            for (const auto &stmt : nodes)
                if (const auto decl = NodeCast<VariableDeclarationNode>(stmt))
                    if (const auto ident = NodeCast<IdentifierExpressionNode>(decl->identifier); ident && ident->identifier)
                        declared->insert(ident->identifier->name);
        }
        return *declared;
    };

    for (const auto &phi : mergeBlock.phiNodes) {
        if (phi.operands.empty() || phi.operands[0].type != LiftedOperandType::Register)
            continue;
        // without debug locals every arm write of a register shares its name; a merge nothing reads joins none of them
        if (m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() && !m_livePhis.contains(&phi))
            continue;

        int32_t reg = phi.operands[0].value.reg;
        std::string name = m_currentFunction->GetVarName(reg, phi.operands[0].ssaVersion);
        if (name.empty())
            name = std::format("v{}", reg);

        // Find every initialized `local <name> = ...` at branch top-level. If a
        // branch carries one, the value escapes the branch and must be hoisted.
        bool needsHoist = false;
        for (auto *body : branches) {
            // A nested diamond hoisted its own `local <name>` into this arm; the outer merge owns the binding.
            std::erase_if(*body, [&](const std::shared_ptr<Statement> &stmt) {
                const auto decl = NodeCast<VariableDeclarationNode>(stmt);
                const auto ident = decl ? NodeCast<IdentifierExpressionNode>(decl->identifier) : nullptr;
                if (!ident || decl->value != nullptr || !ident->identifier || ident->identifier->name != name)
                    return false;
                needsHoist = true;
                return true;
            });
            for (auto &stmt : *body) {
                // Case 1: `local <name> = <expr>` (VariableDeclarationNode). Convert to a
                // bare assignment so the hoisted pre-declaration is the sole `local`.
                if (auto decl = NodeCast<VariableDeclarationNode>(stmt); decl && decl->value != nullptr) {
                    auto ident = NodeCast<IdentifierExpressionNode>(decl->identifier);
                    if (!ident || !ident->identifier || ident->identifier->name != name)
                        continue;

                    stmt = Fission::MakeShared<AssignmentStatementNode>(decl->identifier, decl->value);
                    needsHoist = true;
                    continue;
                }

                // Calls stay in place; only their local-declaration marker moves to the hoisted binding.
                if (auto exprStmt = NodeCast<ExpressionStatementNode>(stmt)) {
                    auto retMatches = [&](const std::vector<std::shared_ptr<Expression>> &rets) -> bool {
                        if (rets.size() != 1)
                            return false;
                        auto ident = NodeCast<IdentifierExpressionNode>(rets[0]);
                        return ident && ident->identifier && ident->identifier->name == name;
                    };
                    if (auto nameCall = NodeCast<NameCallExpressionNode>(exprStmt->expression); nameCall && retMatches(nameCall->rets)) {
                        nameCall->bIsLocalDeclaration = false;
                        needsHoist = true;
                    } else if (auto call = NodeCast<CallExpressionNode>(exprStmt->expression); call && retMatches(call->rets)) {
                        call->bIsLocalDeclaration = false;
                        needsHoist = true;
                    }
                }
            }
        }

        // Declare only new branch-local merges. Existing outer bindings and enclosing stop-block phis
        // must keep their owning scope or branch declarations will shadow the value seen after the merge.
        bool hoist = needsHoist && mergeIdx != static_cast<int32_t>(stopBlockId);
        const bool untracked = m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty();
        if ((hoist || (untracked && mergeIdx != static_cast<int32_t>(stopBlockId))) && definedBeforeBranches.contains(reg)) {
            // The register slot already holds a value from an enclosing scope, but that alone does not
            // prove the merge targets the same binding: the allocator recycles dead slots, so the
            // enclosing value may be an unrelated temporary (`v28`) while the branch declarations open
            // a *new* debug local in the same slot (`n211`). Converting those declarations to
            // assignments while suppressing the hoist leaks them to a global. The debug local that
            // supplies the merged name gives the answer: if it was already open when the test ran, the
            // name is the enclosing binding and the arms must assign it; if it opens with the branch,
            // the name is new here and its declaration has to be hoisted.
            bool nameOpenBeforeTest = false;
            bool nameNamesAJoint = false;
            for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars) {
                if (local.reg != reg || local.varname.empty())
                    continue;
                if (!RendersAsDebugLocal(name, m_currentFunction->DebugLocalName(local.varname)))
                    continue;
                nameNamesAJoint = true;
                nameOpenBeforeTest |= headerIndex >= 0 && local.startpc <= headerIndex && headerIndex < local.endpc;
            }
            // A phi that consumes a value produced before the test merges into the slot's existing
            // binding (`local x = a or b` keeps the tested `a`), so the arms must keep assigning it.
            bool mergesPriorValue = false;
            for (size_t input = 1; input < phi.operands.size() && !mergesPriorValue; ++input) {
                const auto &operand = phi.operands[input];
                if (operand.type != LiftedOperandType::Register)
                    continue;
                if (const auto *definition = m_currentFunction->GetDefinition(operand))
                    mergesPriorValue = dominatesHeader(BlockOf(definition));
            }
            // without debug locals the slot's earlier values say whether a binding still holds it
            if (untracked)
                hoist = !mergesPriorValue && !OlderLocalEncloses({static_cast<uint8_t>(reg), phi.operands[0].ssaVersion}, static_cast<int32_t>(headerBlockId));
            else
                hoist = nameNamesAJoint && !nameOpenBeforeTest && !mergesPriorValue && !declaredInBlock().contains(name);
        }
        // A merge value that is tested again by an enclosing short-circuit (`local a = (if c then x else y) or
        // z`) belongs to that expression's binding, which the enclosing statement declares. Declaring it at
        // this merge would put the binding inside the inner value's scope, so the outer assignment would read
        // a freshly shadowed local instead of the value computed here.
        if (hoist) {
            const SSARef merged{static_cast<uint8_t>(reg), phi.operands[0].ssaVersion};
            // The tested value can be moved into another register before the test (`or`/`and` on a merged
            // value); follow one move hop so the guard still recognises the short-circuit consumer.
            std::vector<const LiftedInstruction *> pendingUsers;
            if (const auto users = m_currentFunction->users.find(merged); users != m_currentFunction->users.end())
                pendingUsers.assign(users->second.begin(), users->second.end());
            for (size_t index = 0; index < pendingUsers.size() && index < 16 && hoist; ++index) {
                const auto *user = pendingUsers[index];
                if (user->operation == LiftedOperation::JUMPIF || user->operation == LiftedOperation::JUMPIFNOT ||
                    user->operation == LiftedOperation::JUMPXEQK || user->operation == LiftedOperation::CAPTURE) {
                    hoist = false;
                    break;
                }
                if (user->operation == LiftedOperation::MOVE && !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register) {
                    const SSARef moved{static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion};
                    if (const auto users = m_currentFunction->users.find(moved); users != m_currentFunction->users.end())
                        pendingUsers.insert(pendingUsers.end(), users->second.begin(), users->second.end());
                }
            }
        }
        if (hoist) {
            auto identifier = Fission::MakeShared<Identifier>(name);
            if (const auto users = m_currentFunction->users.find({static_cast<uint8_t>(reg), phi.operands[0].ssaVersion});
                users != m_currentFunction->users.end())
                identifier->bCopiedMerge = std::ranges::any_of(users->second, [](const LiftedInstruction *user) { return user->operation == LiftedOperation::MOVE; });
            nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(identifier));
            declaredInBlock().insert(name);
            m_definedRegisters.insert(reg);
        }
    }
}

bool ASTLifter::IsDuplicableValueArm(uint32_t blockId, uint32_t stopBlockId) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (blockId >= blocks.size() || stopBlockId >= blocks.size())
        return false;
    const auto &b = blocks[blockId];
    // only a plain value block whose single successor IS the branch merge; not a header/loop/return, and
    // not a block that flows somewhere else first (duplicating a larger region would be unsound).
    if (b.bType != BlockType::Standard || b.successors.size() != 1 || b.successors[0] != stopBlockId || !b.lpHead || !b.lpTail)
        return false;

    // every real instruction must be a pure, idempotent load/move: re-running it cannot raise, has no
    // side effect, and yields the same value. arithmetic (can raise on bad types), calls, and any
    // table/global/upvalue store are excluded; duplicating those would move or double an effect.
    bool feedsMergePhi = false;
    for (int i = b.lpHead->instructionIndex; i <= b.lpTail->instructionIndex; ++i) {
        const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
        if (ins.operation == LiftedOperation::NOP)
            continue;
        if (ins.operation != LiftedOperation::LOAD && ins.operation != LiftedOperation::MOVE)
            return false;
        if (ins.operands.empty() || ins.operands[0].type != LiftedOperandType::Register)
            return false;
        const int32_t dst = ins.operands[0].value.reg;
        for (const auto &phi : blocks[stopBlockId].phiNodes)
            if (!phi.operands.empty() && phi.operands[0].type == LiftedOperandType::Register && phi.operands[0].value.reg == dst)
                feedsMergePhi = true;
    }
    // require the block to actually feed the merge phi; proves it is a value arm, not an empty block.
    return feedsMergePhi;
}

std::optional<std::vector<uint32_t>>
ASTLifter::SharedTailRegion(uint32_t start, uint32_t stop, size_t maxInstructions, size_t maxBlocks, bool singleEntry) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (start >= blocks.size() || stop >= blocks.size() || start == stop)
        return std::nullopt;
    // forward-only, entered only through `start`, and ending at `stop`, a return, or a `break` out of the innermost loop
    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    std::vector<uint32_t> region;
    boost::unordered_flat_set<uint32_t> inRegion;
    std::vector<uint32_t> pending{start};
    size_t instructions = 0;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        if (id >= blocks.size())
            return std::nullopt;
        // The enclosing loop's latch, header or exit bounds a copied tail.
        if (id == stop || id == loopExit || IsInnermostLoopLatch(id) || (id != start && blocks[id].bType == BlockType::LoopHeader))
            continue;
        // a shared `return` is copied wherever it is reached, so it bounds the tail like the stop does
        if (id != start && blocks[id].bType == BlockType::Return && blocks[id].predecessors.size() > 1)
            continue;
        if (!inRegion.insert(id).second)
            continue;
        const auto &block = blocks[id];
        if (inRegion.size() > maxBlocks || !block.lpHead || (block.successors.empty() && block.bType != BlockType::Return) ||
            IsLifting(id))
            return std::nullopt;
        instructions += static_cast<size_t>(block.lpTail - block.lpHead) + 1;
        if (instructions > maxInstructions)
            return std::nullopt;
        for (const uint32_t successor : block.successors) {
            // a loop wholly inside the tail is copied with it; a back-edge out of the region is not
            if (successor <= id) {
                if (!inRegion.contains(successor))
                    return std::nullopt;
                continue;
            }
            pending.push_back(successor);
        }
        region.push_back(id);
    }
    if (!singleEntry)
        return region;
    // a block that rejoins the stop (or leaves the loop) must be entered only through the region; one whose every path ends in a
    // return is copied wherever it is reached, as a shared return is
    const auto boundary = [&](uint32_t id) {
        return id == stop || id == loopExit || IsInnermostLoopLatch(id) || (id < blocks.size() && blocks[id].bType == BlockType::LoopHeader);
    };
    boost::unordered_flat_set<uint32_t> rejoins;
    for (bool grew = true; grew;) {
        grew = false;
        for (const uint32_t id : region)
            if (!rejoins.contains(id) && std::ranges::any_of(blocks[id].successors, [&](uint32_t successor) {
                    return boundary(successor) || rejoins.contains(successor);
                }))
                grew = rejoins.insert(id).second || grew;
    }
    for (const uint32_t id : region)
        if (id != start && rejoins.contains(id))
            for (const uint32_t predecessor : blocks[id].predecessors)
                if (!inRegion.contains(predecessor))
                    return std::nullopt;
    return region;
}

bool ASTLifter::IsDuplicablePureRegion(uint32_t startId, uint32_t stopBlockId) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (startId >= blocks.size() || stopBlockId >= blocks.size() || startId == stopBlockId)
        return false;

    // cap region size: real short-circuit value regions are a handful of blocks. a hostile deeply nested
    // boolean DAG must not turn each duplication into unbounded work (the global m_valueArmDuplications
    // cap bounds the count of duplications; this bounds the cost of each).
    constexpr size_t kMaxRegionBlocks = 32;

    // a block is part of a pure short-circuit region iff it only loads/moves values (a value block) or
    // branches on a register's truthiness (JUMPIF/JUMPIFNOT terminator). anything else; a store, call,
    // arithmetic, comparison, global/table op; can raise or have an effect, so it is not duplicable.
    const auto isPureValueOrTruthiness = [&](const BasicBlock &b) -> bool {
        if (!b.lpHead || !b.lpTail)
            return false;
        if (b.bType != BlockType::Standard && b.bType != BlockType::IfHeader)
            return false;
        for (int i = b.lpHead->instructionIndex; i <= b.lpTail->instructionIndex; ++i) {
            const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
            switch (ins.operation) {
            case LiftedOperation::NOP:
            case LiftedOperation::LOAD:
            case LiftedOperation::MOVE:
                continue;
            case LiftedOperation::JUMPIF:
            case LiftedOperation::JUMPIFNOT:
                // a truthiness branch on a register is pure, but only valid as the block terminator.
                if (&ins != b.lpTail || ins.operands.empty() || ins.operands[0].type != LiftedOperandType::Register)
                    return false;
                continue;
            default:
                return false;
            }
        }
        return true;
    };

    // forward flood from startId, stopping at stopBlockId (the merge boundary). every block reached must
    // be pure and every successor must stay inside the region or hit stopBlockId; an escape to a
    // non-pure block, a return, or a dangling edge means stopBlockId does not post-dominate the region
    // and re-lifting up to it would pull in something with side effects.
    boost::unordered_flat_set<uint32_t> region;
    std::vector<uint32_t> stack{startId};
    bool feedsMergePhi = false;
    while (!stack.empty()) {
        const uint32_t cur = stack.back();
        stack.pop_back();
        if (cur == stopBlockId)
            continue; // the merge is the boundary; do not traverse into it.
        if (cur >= blocks.size())
            return false;
        if (!region.insert(cur).second)
            continue;
        if (region.size() > kMaxRegionBlocks)
            return false;
        const auto &b = blocks[cur];
        if (!isPureValueOrTruthiness(b) || b.successors.empty())
            return false; // impure, or a pure exit that is not the merge (region does not reconverge).
        // a value block that defines a register read by the merge phi proves this is a value-producing
        // short-circuit, not an arbitrary pure region.
        for (int i = b.lpHead->instructionIndex; i <= b.lpTail->instructionIndex; ++i) {
            const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
            if ((ins.operation != LiftedOperation::LOAD && ins.operation != LiftedOperation::MOVE) || ins.operands.empty() ||
                ins.operands[0].type != LiftedOperandType::Register)
                continue;
            const int32_t dst = ins.operands[0].value.reg;
            for (const auto &phi : blocks[stopBlockId].phiNodes)
                if (!phi.operands.empty() && phi.operands[0].type == LiftedOperandType::Register && phi.operands[0].value.reg == dst)
                    feedsMergePhi = true;
        }
        for (const uint32_t succ : b.successors) {
            if (succ >= blocks.size())
                return false;
            stack.push_back(succ);
        }
    }
    return feedsMergePhi;
}

bool ASTLifter::IsInnermostLoopLatch(uint32_t blockId) const {
    if (!m_currentFunction || blockId >= m_currentFunction->basicBlocks.size())
        return false;
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &latch = blocks[blockId];
    if (latch.bType != BlockType::LoopLatch)
        return false;
    // A latch whose header is still being lifted above the current block belongs to an enclosing
    // loop; a nested body branch to it leaves the nested loop for that outer back-edge.
    if (latch.loopHeader.has_value() && !m_liftingBlocks.empty() && m_liftingBlocks.back() != *latch.loopHeader && IsLifting(*latch.loopHeader))
        return true;
    if (m_loopExitStack.empty())
        return false;
    const uint32_t loopExit = m_loopExitStack.back();
    // An unrolled loop's latch jumps straight to the exit.
    if (std::ranges::find(latch.successors, loopExit) != latch.successors.end())
        return true;
    // A `while`/`repeat` latch jumps back to its header, but records the same exit as the header.
    if (latch.loopExit.has_value() && *latch.loopExit == loopExit)
        return true;
    // a latch recorded with another loop's exit closes the loop its header heads only where a copied tail ends
    if (latch.loopHeader.has_value() && *latch.loopHeader < blocks.size() && (!latch.loopExit.has_value() || m_latchByHeader))
        return blocks[*latch.loopHeader].loopExit == loopExit;
    return false;
}

void ASTLifter::BuildPostDominators() {
    m_postDominators.clear();
    m_postDominatorParent.clear();
    m_postDominatorDepth.clear();
    m_postDominatorsBuilt = true;
    if (!m_currentFunction)
        return;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (blocks.empty())
        return;
    const int32_t virtualExit = static_cast<int32_t>(blocks.size());
    AnalyzedFunction reversed;
    BasicBlock exitBlock;
    exitBlock.dwBlockId = static_cast<uint32_t>(virtualExit);
    reversed.basicBlocks.push_back(exitBlock);
    // derive the reverse edges from the successor lists: `predecessors` need not be populated here
    std::vector<std::vector<uint32_t>> reverseEdges(blocks.size());
    for (size_t i = 0; i < blocks.size(); ++i)
        for (const uint32_t succ : blocks[i].successors)
            if (succ < blocks.size())
                reverseEdges[succ].push_back(blocks[i].dwBlockId);
    for (size_t i = 0; i < blocks.size(); ++i) {
        BasicBlock copy;
        copy.dwBlockId = blocks[i].dwBlockId;
        // dominators of the reversed graph are post-dominators of the original
        copy.successors = reverseEdges[i];
        // the dominator walk reads predecessors to compute semidominators; reversed, those are the
        // original successors
        copy.predecessors = blocks[i].successors;
        if (blocks[i].successors.empty() || blocks[i].bType == BlockType::Return)
            copy.successors.push_back(static_cast<uint32_t>(virtualExit));
        reversed.basicBlocks.push_back(std::move(copy));
    }
    // the virtual exit is the entry the dominator walk starts from
    reversed.basicBlocks.front().successors.clear();
    for (size_t i = 1; i < reversed.basicBlocks.size(); ++i)
        if (std::ranges::find(reversed.basicBlocks[i].successors, static_cast<uint32_t>(virtualExit)) != reversed.basicBlocks[i].successors.end())
            reversed.basicBlocks.front().successors.push_back(reversed.basicBlocks[i].dwBlockId);
    const auto dominators = AnalyzeDenominators(reversed);

    for (const auto &block : blocks) {
        const auto it = dominators.find(static_cast<int32_t>(block.dwBlockId));
        if (it == dominators.end())
            continue;
        const int32_t idom = it->second.idom;
        if (idom >= 0 && idom != virtualExit)
            m_postDominators[static_cast<int32_t>(block.dwBlockId)] = idom;
    }

    m_postDominatorParent.assign(blocks.size(), -1);
    for (const auto &[id, idom] : m_postDominators)
        if (id >= 0 && static_cast<size_t>(id) < blocks.size() && idom != id && idom >= 0 && static_cast<size_t>(idom) < blocks.size())
            m_postDominatorParent[static_cast<size_t>(id)] = idom;
    constexpr uint32_t kUnknown = std::numeric_limits<uint32_t>::max();
    m_postDominatorDepth.assign(blocks.size(), kUnknown);
    std::vector<uint32_t> chain;
    for (size_t start = 0; start < blocks.size(); ++start) {
        chain.clear();
        int32_t cursor = static_cast<int32_t>(start);
        while (cursor >= 0 && m_postDominatorDepth[static_cast<size_t>(cursor)] == kUnknown) {
            chain.push_back(static_cast<uint32_t>(cursor));
            m_postDominatorDepth[static_cast<size_t>(cursor)] = kUnknown - 1; // on the current chain
            cursor = m_postDominatorParent[static_cast<size_t>(cursor)];
        }
        // a dominator tree has no cycles; should one appear, the chain is cut into a root there
        uint32_t depth = cursor < 0 || m_postDominatorDepth[static_cast<size_t>(cursor)] == kUnknown - 1 ? 0 : m_postDominatorDepth[static_cast<size_t>(cursor)] + 1;
        if (cursor >= 0 && depth == 0)
            m_postDominatorParent[chain.back()] = -1;
        for (auto it = chain.rbegin(); it != chain.rend(); ++it)
            m_postDominatorDepth[*it] = depth++;
    }
}

int32_t ASTLifter::NearestCommonPostDominator(uint32_t branchA, uint32_t branchB) {
    if (!m_currentFunction)
        return InvalidBlockId;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (branchA >= blocks.size() || branchB >= blocks.size())
        return InvalidBlockId;
    if (!m_postDominatorsBuilt)
        BuildPostDominators();
    if (m_postDominators.empty())
        return InvalidBlockId;
    // a chain within the walks' hop budget answers by tree climbing: B's chain meets A's first at
    // their lowest common ancestor, and the walk continues outward from there
    if (m_postDominatorDepth.size() == blocks.size() && m_postDominatorDepth[branchA] < 65536 && m_postDominatorDepth[branchB] < 65536) {
        int32_t a = static_cast<int32_t>(branchA);
        int32_t b = static_cast<int32_t>(branchB);
        while (m_postDominatorDepth[static_cast<size_t>(a)] > m_postDominatorDepth[static_cast<size_t>(b)])
            a = m_postDominatorParent[static_cast<size_t>(a)];
        while (m_postDominatorDepth[static_cast<size_t>(b)] > m_postDominatorDepth[static_cast<size_t>(a)])
            b = m_postDominatorParent[static_cast<size_t>(b)];
        while (a != b) {
            a = m_postDominatorParent[static_cast<size_t>(a)];
            b = m_postDominatorParent[static_cast<size_t>(b)];
            if (a < 0 || b < 0)
                return InvalidBlockId;
        }
        for (int32_t cursor = a; cursor >= 0; cursor = m_postDominatorParent[static_cast<size_t>(cursor)]) {
            const uint32_t id = static_cast<uint32_t>(cursor);
            if (id == branchA || id == branchB)
                continue;
            const auto type = blocks[id].bType;
            const bool boundary = type == BlockType::LoopHeader || type == BlockType::LoopLatch || type == BlockType::Continue || type == BlockType::Break ||
                                  type == BlockType::Return || IsInnermostLoopLatch(id) || (!m_loopExitStack.empty() && id == m_loopExitStack.back());
            if (!boundary)
                return static_cast<int32_t>(id);
        }
        return InvalidBlockId;
    }
    boost::unordered_flat_set<uint32_t> ancestors;
    for (int32_t cursor = static_cast<int32_t>(branchA), hops = 0; cursor >= 0 && hops < 65536; ++hops) {
        ancestors.insert(static_cast<uint32_t>(cursor));
        const auto it = m_postDominators.find(cursor);
        if (it == m_postDominators.end() || it->second == cursor)
            break;
        cursor = it->second;
    }
    for (int32_t cursor = static_cast<int32_t>(branchB), hops = 0; cursor >= 0 && hops < 65536; ++hops) {
        const uint32_t id = static_cast<uint32_t>(cursor);
        if (id != branchA && id != branchB && ancestors.contains(id) && id < blocks.size()) {
            const auto type = blocks[id].bType;
            // a loop boundary or an early exit is reached by both arms without being their join;
            // keep walking outward to a real join instead of giving up on the pair
            const bool boundary = type == BlockType::LoopHeader || type == BlockType::LoopLatch || type == BlockType::Continue || type == BlockType::Break ||
                                  type == BlockType::Return || IsInnermostLoopLatch(id) || (!m_loopExitStack.empty() && id == m_loopExitStack.back());
            if (!boundary)
                return static_cast<int32_t>(id);
        }
        const auto it = m_postDominators.find(cursor);
        if (it == m_postDominators.end() || it->second == cursor)
            break;
        cursor = it->second;
    }
    return InvalidBlockId;
}

int32_t ASTLifter::FindMergeBlock(uint32_t branchA, uint32_t branchB, bool loopJumpsExit) {
    if (branchA == branchB)
        return static_cast<int32_t>(branchA);

    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    if (branchB == loopExit)
        std::swap(branchA, branchB);
    const auto cacheKey = std::make_tuple(branchA, branchB, loopExit, loopJumpsExit);
    if (const auto it = m_mergeCache.find(cacheKey); it != m_mergeCache.end())
        return it->second;

    const auto &blocks = m_currentFunction->basicBlocks;
    // a conditional jump into the innermost loop's latch is a `continue`, not flow into the merge; with
    // `loopJumpsExit`, so is a lifted `continue` block's unconditional jump
    const auto continuesLoop = [&](const BasicBlock &from, uint32_t to) {
        if (loopExit == InvalidBlockId || (from.bTerminator != BlockTerminator::Conditional && !(loopJumpsExit && from.bType == BlockType::Continue)))
            return false;
        return IsInnermostLoopLatch(to);
    };
    const auto sharedReturn = [&](uint32_t id) {
        if (const auto cached = m_cfSharedReturns.find(id); cached != m_cfSharedReturns.end() && cached->second.first == m_cfGraphEpoch)
            return cached->second.second;
        const auto &block = blocks[id];
        const bool answer = block.bType == BlockType::Return && block.predecessors.size() > 1 && block.lpHead &&
                            std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
                                return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
                            });
        m_cfSharedReturns.insert_or_assign(id, std::pair<uint32_t, bool>{m_cfGraphEpoch, answer});
        return answer;
    };
    // with `loopJumpsExit`, a statement jump into a shared `return` (an unrolled loop's `break`) lifts as its own `return`
    const auto jumpsToSharedReturn = [&](const BasicBlock &from, uint32_t to) {
        return loopJumpsExit && from.lpTail && from.lpTail->operation == LiftedOperation::JUMP && sharedReturn(to);
    };

    const auto witnessFails = [&](uint32_t m, uint32_t x) {
        if (m == x || x == loopExit)
            return false;
        const auto witness = m_cfPostDominatesWitness.find(x);
        return witness != m_cfPostDominatesWitness.end() && witness->second.loopExit == loopExit && witness->second.loopJumpsExit == loopJumpsExit &&
               witness->second.epoch == m_cfGraphEpoch && !witness->second.path.contains(m);
    };
    // true iff every forward path from x hits M before an exit (back-edges skipped to stay acyclic). The
    // merge must post-dominate both branches; a non-post-dominator causes exponential shared-tail re-lift.
    const auto postDominates = [&](uint32_t m, uint32_t x) -> bool {
        // a `break` arm leaves the region without flowing into any merge
        if (m == x || x == loopExit)
            return true;
        // the walk reads only the CFG, the loop context and the loop links the epoch covers
        const uint64_t key = (static_cast<uint64_t>(m) << 32) | x;
        if (const auto cached = m_cfPostDominates.find(key); cached != m_cfPostDominates.end() && cached->second.loopExit == loopExit &&
                                                             cached->second.loopJumpsExit == loopJumpsExit && cached->second.epoch == m_cfGraphEpoch)
            return cached->second.value;
        const auto finish = [&](bool value) {
            m_cfPostDominates.insert_or_assign(key, CfPostDominates{loopExit, m_cfGraphEpoch, loopJumpsExit, value});
            return value;
        };
        if (witnessFails(m, x))
            return finish(false);
        if (m_cfFloodMarks.size() != blocks.size()) {
            m_cfFloodMarks.assign(blocks.size(), 0);
            m_cfFloodParents.assign(blocks.size(), InvalidBlockId);
            m_cfFloodGeneration = 0;
        }
        if (++m_cfFloodGeneration == 0) {
            std::fill(m_cfFloodMarks.begin(), m_cfFloodMarks.end(), 0);
            m_cfFloodGeneration = 1;
        }
        const uint32_t floodGeneration = m_cfFloodGeneration;
        auto &stack = m_cfFloodStack;
        stack.clear();
        stack.emplace_back(x, InvalidBlockId);
        // the path to `end` avoids m and fails the walk whatever m is
        const auto failWithWitness = [&](uint32_t end) {
            auto &witness = m_cfPostDominatesWitness[x];
            witness.loopExit = loopExit;
            witness.epoch = m_cfGraphEpoch;
            witness.loopJumpsExit = loopJumpsExit;
            witness.path.clear();
            for (uint32_t id = end; id != InvalidBlockId; id = m_cfFloodParents[id])
                witness.path.insert(id);
            return finish(false);
        };
        bool reached = false;
        bool leftRegion = false;
        ForwardReach *mergeReach = nullptr;
        const auto mergeReaches = [&](uint32_t target) {
            if (!mergeReach)
                mergeReach = &m_forwardReach.try_emplace(m, m).first->second;
            return mergeReach->Contains(target, [&](uint32_t id, auto &&add) {
                for (const uint32_t succ : blocks[id].successors)
                    if (succ > id)
                        add(succ);
            });
        };
        // the walk below folded bottom-up, shared by every x asked against this m once walks against it have covered the
        // graph's size; walks that fail early stay cheaper, and a failing x still walks for its witness. Repeated
        // targets keep their folded summaries in a small cache instead of rebuilding them every time another target
        // is asked about.
        constexpr uint8_t kMergeFoldPromoteAfter = 4;
        auto useCount = m_cfMergeWalkUses.find(m);
        if (useCount == m_cfMergeWalkUses.end())
            useCount = m_cfMergeWalkUses.emplace(m, 0).first;
        if (useCount->second < kMergeFoldPromoteAfter)
            ++useCount->second;
        CfMergeWalk *foldSlot = &m_cfMergeWalk;
        bool cachedFold = false;
        if (useCount->second >= kMergeFoldPromoteAfter && x < blocks.size()) {
            cachedFold = true;
            const auto usable = [&](const CfMergeWalk &candidate) {
                return candidate.m == m && candidate.blocks == blocks.data() && candidate.loopExit == loopExit &&
                       candidate.loopJumpsExit == loopJumpsExit && candidate.epoch == m_cfGraphEpoch &&
                       candidate.stamps.size() == blocks.size();
            };
            const auto findUsable = [&] { return std::ranges::find_if(m_cfMergeWalkCache, usable); };
            auto found = findUsable();
            if (found != m_cfMergeWalkCache.end()) {
                foldSlot = &*found;
            } else {
                const auto reusable = [&](const CfMergeWalk &candidate) {
                    return candidate.m == 0 || candidate.m != m || candidate.blocks != blocks.data() ||
                           candidate.loopExit != loopExit || candidate.loopJumpsExit != loopJumpsExit ||
                           candidate.epoch != m_cfGraphEpoch || candidate.stamps.size() != blocks.size();
                };
                auto slot = std::ranges::find_if(m_cfMergeWalkCache, reusable);
                if (slot == m_cfMergeWalkCache.end())
                    slot = std::ranges::min_element(m_cfMergeWalkCache, [](const CfMergeWalk &a, const CfMergeWalk &b) {
                        return a.lastUse < b.lastUse;
                    });
                foldSlot = &*slot;
            }
        }
        auto &fold = *foldSlot;
        bool folded = x < blocks.size();
        if (fold.blocks != blocks.data() || fold.m != m || fold.loopExit != loopExit || fold.loopJumpsExit != loopJumpsExit ||
            fold.epoch != m_cfGraphEpoch || fold.stamps.size() != blocks.size()) {
            fold.blocks = blocks.data();
            fold.m = m;
            fold.loopExit = loopExit;
            fold.loopJumpsExit = loopJumpsExit;
            fold.epoch = m_cfGraphEpoch;
            if (fold.stamps.size() != blocks.size()) {
                fold.stamps.assign(blocks.size(), 0);
                fold.summaries.resize(blocks.size());
                fold.generation = 0;
            }
            ++fold.generation;
            fold.walked = 0;
        }
        if (cachedFold)
            fold.lastUse = ++m_cfMergeWalkClock;
        folded = folded && (cachedFold || fold.walked >= blocks.size());
        const auto walked = [&](const BasicBlock &block, uint32_t succ) {
            return succ > block.dwBlockId && succ != m && !continuesLoop(block, succ) && succ != loopExit && !jumpsToSharedReturn(block, succ);
        };
        fold.stack.clear();
        if (folded && fold.stamps[x] != fold.generation)
            fold.stack.emplace_back(x, 0);
        while (folded && !fold.stack.empty()) {
            auto &[id, next] = fold.stack.back();
            const auto &block = blocks[id];
            if (next < block.successors.size()) {
                const uint32_t succ = block.successors[next++];
                if (walked(block, succ)) {
                    if (succ >= blocks.size())
                        folded = false;
                    else if (fold.stamps[succ] != fold.generation)
                        fold.stack.emplace_back(succ, 0);
                }
                continue;
            }
            CfMergeWalk::Summary summary;
            summary.deadEnd = block.successors.empty() && block.bType != BlockType::Return;
            summary.endJoins = block.successors.empty() && loopExit == InvalidBlockId && m < blocks.size() &&
                               (blocks[m].bType == BlockType::Return || mergeReaches(id));
            for (const uint32_t succ : block.successors) {
                if (succ <= id)
                    summary.lowestBack = (std::min)(summary.lowestBack, succ);
                else if (succ == m)
                    summary.reached = true;
                else if (!walked(block, succ))
                    summary.leaves = true;
                else {
                    const auto &below = fold.summaries[succ];
                    summary.lowestBack = (std::min)(summary.lowestBack, below.lowestBack);
                    summary.belowJoins = summary.belowJoins || below.joins;
                    summary.deadEnd = summary.deadEnd || below.deadEnd;
                    summary.endJoins = summary.endJoins || below.endJoins;
                    summary.reached = summary.reached || below.reached;
                    summary.leaves = summary.leaves || below.leaves;
                }
            }
            summary.joins = summary.belowJoins || (m < blocks.size() && block.bType != BlockType::Return && mergeReaches(id));
            fold.summaries[id] = summary;
            fold.stamps[id] = fold.generation;
            fold.stack.pop_back();
        }
        if (folded) {
            const auto &summary = fold.summaries[x];
            if (!summary.belowJoins && summary.lowestBack >= x && !summary.deadEnd && !summary.endJoins &&
                (summary.reached || (loopJumpsExit && summary.leaves)))
                return finish(true);
        }
        while (!stack.empty()) {
            const auto [cur, parent] = stack.back();
            stack.pop_back();
            if (cur == m)
                continue; // this path reached M
            if (m_cfFloodMarks[cur] == floodGeneration)
                continue;
            m_cfFloodMarks[cur] = floodGeneration;
            m_cfFloodParents[cur] = parent;
            ++fold.walked;
            const auto &block = blocks[cur];
            // flow that reaches M's own continuation without passing M joins past it, whatever exit it takes later
            if (cur != x && m < blocks.size() && block.bType != BlockType::Return && mergeReaches(cur))
                return finish(false);
            for (const uint32_t succ : block.successors) {
                // block ids follow instruction order, so a backward edge continues a loop (bridges and latches alike)
                if (succ <= cur) {
                    if (succ < x)
                        return failWithWitness(cur); // the enclosing loop's next iteration is reached without passing M
                    continue;                 // an inner loop's back-edge: ignore to keep the walk acyclic
                }
                if (succ == m)
                    reached = true;
                else if (continuesLoop(block, succ) || succ == loopExit || jumpsToSharedReturn(block, succ))
                    leftRegion = true; // `continue` and `break` leave the region without flowing into any merge
                else
                    stack.emplace_back(succ, cur);
            }
            // an exit is reachable from x without passing through M; an early `return` leaves the region like `break`.
            // Not when M returns too (arms ending in copies of one `return` are value arms) or M reaches that return (a join).
            if (block.successors.empty() && block.bType != BlockType::Return)
                return failWithWitness(cur);
            if (block.successors.empty() && loopExit == InvalidBlockId && m < blocks.size() && (blocks[m].bType == BlockType::Return || mergeReaches(cur)))
                return finish(false);
        }
        // an arm that only leaves the region imposes no merge of its own
        return finish(reached || (loopJumpsExit && leftRegion));
    };

    int32_t result = -1;
    const auto usesTerminalFold = [&](uint32_t id) {
        const auto &block = blocks.at(id);
        if (block.bType != BlockType::Return)
            return false;
        // statement arms jump to a shared exit; value arms fall into their return
        auto &enteredByJump = m_returnEnteredByJump[id];
        if (enteredByJump.first != block.predecessors.size() + 1)
            enteredByJump = {block.predecessors.size() + 1, std::ranges::any_of(block.predecessors, [&](uint32_t pred) {
                                 return blocks[pred].lpTail && blocks[pred].lpTail->operation == LiftedOperation::JUMP;
                             })};
        if (enteredByJump.second)
            return false;
        // only a short-circuit value, whose merged register is tested on the way here, is consumed before the bare `return`
        const auto testsMergedValue = [&](const LiftedInstruction &phi) {
            return std::ranges::any_of(block.predecessors, [&](uint32_t pred) {
                const auto *tail = blocks[pred].lpTail;
                return tail && (tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
                       tail->operands[0].type == LiftedOperandType::Register && tail->operands[0].value.reg == phi.operands[0].value.reg;
            });
        };
        if (block.lpTail->operands.size() > 1 && block.lpTail->operands[1].value.imm.n == 1 &&
            std::all_of(
                block.lpHead, block.lpTail,
                [](const LiftedInstruction &instruction) {
                    return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
                }
            ) &&
            std::ranges::any_of(block.phiNodes, testsMergedValue))
            return true;
        return std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
            return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
        });
    };
    if (!usesTerminalFold(branchA) && !usesTerminalFold(branchB)) {
        // the walk skips `break` edges, so the loop exit would trivially post-dominate a body that falls into it;
        // a `continue` edge likewise reaches the latch before the code the other paths merge into
        const auto follows = [&](const BasicBlock &block, uint32_t cur, uint32_t succ) {
            return succ > cur && (succ != loopExit || succ == branchA) && (!continuesLoop(block, succ) || succ == branchA || succ == branchB);
        };
        // Fast -1 without the downstream search (which otherwise runs once per loop over the rest
        // of the function, quadratic on sequential loops). Sound only under all of these: the
        // query is not a loop-jumps-exit retry (whose second search can join at the latch), arm A
        // reaches its own latch through follows-edges strictly inside its loop, and both A and its
        // latch sit below the other arm B. Then every candidate the search could test lies past B
        // while the witness path lies below it, so postDominates walks the witness to the latch
        // back-edge and fails it: no merge exists.
        if (!loopJumpsExit) {
            const auto reachesOwnLatch = [&](uint32_t arm, uint32_t other) {
                if (arm >= other || arm >= blocks.size() || arm >= m_loopsOfBlock.size() || arm == loopExit)
                    return false;
                for (const uint32_t index : m_loopsOfBlock[arm]) {
                    if (index >= m_loops.size())
                        continue;
                    const auto &loop = m_loops[index];
                    if (loop.header >= arm || loop.header > loop.latch || loop.latch >= other || loop.latch >= blocks.size())
                        continue;
                    const auto &latch = blocks[loop.latch];
                    if (latch.loopHeader != loop.header || std::ranges::find(latch.successors, loop.header) == latch.successors.end())
                        continue;
                    std::vector<uint32_t> pending{loop.latch};
                    boost::unordered_flat_set<uint32_t> seen{loop.latch};
                    while (!pending.empty()) {
                        const uint32_t cur = pending.back();
                        pending.pop_back();
                        if (cur == arm)
                            return true;
                        for (const uint32_t prev : blocks[cur].predecessors) {
                            if (prev == loop.header || prev >= m_loopsOfBlock.size() || !std::ranges::contains(m_loopsOfBlock[prev], index))
                                continue;
                            // the merge walk traverses only follows-edges; anything else abandons
                            // the path, so the witness must use them too
                            if (!follows(blocks[prev], prev, cur))
                                continue;
                            if (seen.insert(prev).second)
                                pending.push_back(prev);
                        }
                    }
                }
                return false;
            };
            if (reachesOwnLatch(branchA, branchB) || reachesOwnLatch(branchB, branchA)) {
                m_mergeCache.emplace(cacheKey, -1);
                return -1;
            }
        }
        if (!loopJumpsExit && blocks[branchA].successors.size() == 1 && blocks[branchA].successors.front() == branchB &&
            follows(blocks[branchA], branchA, branchB)) {
            const auto merge = static_cast<int32_t>(branchB);
            m_mergeCache.emplace(cacheKey, merge);
            return merge;
        }
        if (!loopJumpsExit && branchA != loopExit && blocks[branchB].successors.size() == 1 && blocks[branchB].successors.front() == branchA &&
            follows(blocks[branchB], branchB, branchA)) {
            const auto merge = static_cast<int32_t>(branchA);
            m_mergeCache.emplace(cacheKey, merge);
            return merge;
        }
        // Both arms flow straight to one shared block through single-successor follows-edges:
        // the ordered search below tests that block first and both post-dominance walks succeed
        // trivially, so answer without flooding the rest of the function (quadratic on long
        // if-chains). The merge is the first block of branchB's chain that also lies on
        // branchA's chain. This is sound because follows-edges strictly increase block ids:
        // everything the search could test before the merge sits below it, while anything the
        // mapped prefix omits (forks past the walk's stop, if any) sits above it, so the two
        // sets cannot overlap and the merge verifies exactly as the search would. Either arm
        // shared would itself win or tie there, which only the full search below can decide,
        // so those fall back. Plain queries only (the retry may join at a shared exit instead),
        // and neither arm may be the loop exit (which takes a different path through the search).
        if (!loopJumpsExit && branchA != loopExit && branchB != loopExit) {
            // Collects single-successor follows-edges from arm into the set; stops at any fork,
            // barrier, or cap, leaving longer chains to the full search below.
            constexpr size_t kMaxChainHops = 64;
            boost::unordered_flat_set<uint32_t> chainA{branchA};
            for (uint32_t cur = branchA, hops = 0; hops < kMaxChainHops; ++hops) {
                if (cur >= blocks.size() || blocks[cur].successors.size() != 1)
                    break;
                const uint32_t next = blocks[cur].successors.front();
                if (next >= blocks.size() || !follows(blocks[cur], cur, next) || next == cur)
                    break;
                cur = next;
                chainA.insert(cur);
            }
            // Descends branchB's chain in order; the first block shared with A is the merge the
            // ordered search tests (and verifies) first. Either arm shared would itself win or
            // tie there, which only the full search below can decide, so those fall back.
            uint32_t found = InvalidBlockId;
            for (uint32_t cur = branchB, hops = 0; hops <= kMaxChainHops; ++hops) {
                if (cur >= blocks.size())
                    break;
                if (chainA.contains(cur)) {
                    if (cur == branchA || cur == branchB)
                        break;
                    found = cur;
                    break;
                }
                if (blocks[cur].successors.size() != 1)
                    break;
                const uint32_t next = blocks[cur].successors.front();
                if (next >= blocks.size() || !follows(blocks[cur], cur, next) || next == cur)
                    break;
                cur = next;
            }
            if (found != InvalidBlockId) {
                m_mergeCache.emplace(cacheKey, static_cast<int32_t>(found));
                return static_cast<int32_t>(found);
            }
        }
        // a block post-dominating branchA is reached from it; the rest need no walk
        ForwardReach fromA(branchA);
        if (branchA == loopExit)
            fromA.frontier = {};
        const auto reachedFromA = [&](uint32_t id) {
            return fromA.Contains(id, [&](uint32_t from, auto &&add) {
                for (const uint32_t succ : blocks[from].successors)
                    if (follows(blocks[from], from, succ))
                        add(succ);
            });
        };
        // nearest block (BFS from branchB) that post-dominates both branches is the immediate merge.
        // a block inside a loop both arms reach only later is passed again each iteration; its join is the header
        const auto insideLaterLoop = [&](uint32_t id) {
            const auto later = [&](uint32_t header) { return header != id && header > branchA && header > branchB; };
            return (id < m_loopsOfBlock.size() && std::ranges::any_of(m_loopsOfBlock[id], [&](uint32_t loop) { return loop < m_loops.size() && later(m_loops[loop].header); })) ||
                   std::ranges::any_of(blocks[id].successors, [&](uint32_t successor) { return successor < id && later(successor); });
        };
        boost::unordered_flat_set<uint32_t> visited;
        std::queue<uint32_t> q;
        q.push(branchB);
        visited.insert(branchB);
        // the walk below climbs from branchB, so it never meets a reach from A that dies out under branchB
        if (!loopJumpsExit && branchA != loopExit && branchA < branchB) {
            reachedFromA(branchB - 1);
            if (fromA.frontier.empty())
                q.pop();
        }
        while (!q.empty()) {
            const uint32_t cur = q.front();
            q.pop();
            // the retry looks for a join before the region's shared exit, not the exit itself
            const bool sharedExit = loopJumpsExit && sharedReturn(cur);
            if (!sharedExit && (branchA == loopExit || reachedFromA(cur)) && !insideLaterLoop(cur) && !witnessFails(cur, branchB) && postDominates(cur, branchA) &&
                postDominates(cur, branchB)) {
                result = static_cast<int32_t>(cur);
                break;
            }
            const auto &block = blocks[cur];
            for (const uint32_t succ : block.successors)
                if (follows(block, cur, succ) && visited.insert(succ).second)
                    q.push(succ);
        }
        // one arm may only leave the region; then the join is where the other arm's flow continues
        // postDominates(InvalidBlockId, x), whose walk has no merge to stop at, folded bottom-up once per block
        const auto regionExits = [&](uint32_t x) -> const CfRegionExits & {
            const auto current = [&](uint32_t id) {
                const auto found = m_cfRegionExits.find(id);
                return found != m_cfRegionExits.end() && found->second.loopExit == loopExit && found->second.loopJumpsExit == loopJumpsExit &&
                       found->second.epoch == m_cfGraphEpoch;
            };
            const auto walked = [&](const BasicBlock &block, uint32_t succ) {
                return succ > block.dwBlockId && !continuesLoop(block, succ) && succ != loopExit && !jumpsToSharedReturn(block, succ);
            };
            std::vector<std::pair<uint32_t, size_t>> stack;
            if (!current(x))
                stack.emplace_back(x, 0);
            while (!stack.empty()) {
                auto &[id, next] = stack.back();
                const auto &block = blocks[id];
                if (next < block.successors.size()) {
                    const uint32_t succ = block.successors[next++];
                    if (walked(block, succ) && !current(succ))
                        stack.emplace_back(succ, 0);
                    continue;
                }
                CfRegionExits exits{loopExit, m_cfGraphEpoch, loopJumpsExit, std::numeric_limits<uint32_t>::max(), false, false};
                exits.deadEnd = block.successors.empty() && block.bType != BlockType::Return;
                for (const uint32_t succ : block.successors) {
                    if (succ <= id)
                        exits.lowestBack = (std::min)(exits.lowestBack, succ);
                    else if (!walked(block, succ))
                        exits.leaves = true;
                    else {
                        const auto &below = m_cfRegionExits.at(succ);
                        exits.lowestBack = (std::min)(exits.lowestBack, below.lowestBack);
                        exits.deadEnd = exits.deadEnd || below.deadEnd;
                        exits.leaves = exits.leaves || below.leaves;
                    }
                }
                m_cfRegionExits.insert_or_assign(id, exits);
                stack.pop_back();
            }
            return m_cfRegionExits.at(x);
        };
        const auto onlyLeavesRegion = [&](uint32_t x) {
            if (x == loopExit)
                return true;
            const auto &exits = regionExits(x);
            return exits.lowestBack >= x && !exits.deadEnd && loopJumpsExit && exits.leaves;
        };
        if (const bool leavesA = result < 0 && loopJumpsExit && onlyLeavesRegion(branchA); result < 0 && loopJumpsExit && leavesA != onlyLeavesRegion(branchB)) {
            // the arm that stays in the region rejects most candidates, and its failed walks leave witnesses that reject the rest
            const uint32_t staying = leavesA ? branchB : branchA, leaving = leavesA ? branchA : branchB;
            // ascending over everything either arm reaches; the forward reach from A grows in id order as it is asked
            // the fallthrough arm is the `then` body, never the join
            // a block inside a loop neither arm is in is entered through that loop's header, so it is no join of theirs
            const auto insideForeignLoop = [&](uint32_t id) {
                const auto armIn = [&](uint32_t arm, uint32_t loop) { return arm < m_loopsOfBlock.size() && std::ranges::contains(m_loopsOfBlock[arm], loop); };
                return id < m_loopsOfBlock.size() && std::ranges::any_of(m_loopsOfBlock[id], [&](uint32_t loop) {
                           return loop < m_loops.size() && m_loops[loop].header != id && !armIn(branchA, loop) && !armIn(branchB, loop);
                       });
            };
            for (uint32_t cur = (std::min)(branchA, branchB); cur < blocks.size(); ++cur)
                if ((visited.contains(cur) || reachedFromA(cur)) && cur != branchB && !insideForeignLoop(cur) && !witnessFails(cur, branchB) &&
                    postDominates(cur, staying) && postDominates(cur, leaving)) {
                    result = static_cast<int32_t>(cur);
                    break;
                }
        }
        // Per-branch loop join: a block inside a loop body can only join arms that both enter
        // the loop. When one arm reaches the loop's exit through ordinary flow without passing
        // the header (it bypasses the body), the statement continues at the exit; a break arms
        // that simply leave the region do not count as a bypass.
        if (result >= 0 && static_cast<size_t>(result) < m_loopsOfBlock.size()) {
            const uint32_t resultId = static_cast<uint32_t>(result);
            const auto plainReaches = [&](uint32_t from, uint32_t to) {
                if (from == to)
                    return true;
                boost::unordered_flat_set<uint32_t> seen;
                std::vector<uint32_t> pending{from};
                while (!pending.empty()) {
                    const uint32_t id = pending.back();
                    pending.pop_back();
                    if (id == to)
                        return true;
                    if (id >= blocks.size() || !seen.insert(id).second)
                        continue;
                    for (const uint32_t succ : blocks[id].successors)
                        pending.push_back(succ);
                }
                return false;
            };
            // whether `arm` reaches `exit` without entering the loop: answered for every arm at once, from the exit backwards
            const auto bypassesBody = [&](uint32_t arm, uint32_t header, uint32_t exit) {
                if (arm == header || header == exit)
                    return false;
                if (arm == exit)
                    return true;
                if (arm >= blocks.size())
                    return false;
                if (m_cfEnteredFromBlocks != blocks.data() || m_cfEnteredFrom.size() != blocks.size()) {
                    m_cfEnteredFromBlocks = blocks.data();
                    m_cfEnteredFrom.assign(blocks.size(), {});
                    for (uint32_t id = 0; id < blocks.size(); ++id)
                        for (const uint32_t succ : blocks[id].successors)
                            if (succ < blocks.size())
                                m_cfEnteredFrom[succ].push_back(id);
                }
                auto &memo = m_cfBypass;
                if (memo.blocks != blocks.data() || memo.reaches.size() != blocks.size() || memo.header != header || memo.exit != exit ||
                    memo.loopExit != loopExit || memo.loopJumpsExit != loopJumpsExit || memo.epoch != m_cfGraphEpoch) {
                    memo.blocks = blocks.data();
                    memo.header = header;
                    memo.exit = exit;
                    memo.loopExit = loopExit;
                    memo.loopJumpsExit = loopJumpsExit;
                    memo.epoch = m_cfGraphEpoch;
                    memo.reaches.assign(blocks.size(), 0);
                    memo.reaches[exit] = 1;
                    std::vector<uint32_t> pending{exit};
                    while (!pending.empty()) {
                        const uint32_t to = pending.back();
                        pending.pop_back();
                        // a break/continue edge leaves the region; it is not a body bypass
                        if (loopExit != InvalidBlockId && to == loopExit)
                            continue;
                        for (const uint32_t from : m_cfEnteredFrom[to]) {
                            const auto &block = blocks[from];
                            if (memo.reaches[from] || from == header || block.bType == BlockType::LoopHeader || block.bType == BlockType::LoopLatch ||
                                continuesLoop(block, to))
                                continue;
                            memo.reaches[from] = 1;
                            pending.push_back(from);
                        }
                    }
                }
                return memo.reaches[arm] != 0;
            };
            for (const uint32_t loop : m_loopsOfBlock[resultId]) {
                if (loop >= m_loops.size())
                    continue;
                const uint32_t header = m_loops[loop].header;
                if (header == resultId || header >= blocks.size() || !blocks[header].loopExit)
                    continue;
                const uint32_t exit = *blocks[header].loopExit;
                if (exit >= blocks.size() || exit == resultId)
                    continue;
                if (!bypassesBody(branchA, header, exit) && !bypassesBody(branchB, header, exit))
                    continue;
                if (plainReaches(branchA, exit) && plainReaches(branchB, exit))
                    result = static_cast<int32_t>(exit);
                break;
            }
        }
    }

    m_mergeCache.emplace(cacheKey, result);
    return result;
}

std::optional<ASTLifter::OrChainInfo> ASTLifter::DetectOrChain(uint32_t headerId, bool build) {
    // A `build` call always follows its own `build == false` probe of the same header, so the probe's
    // structure is still current: skip the guard region and the shape walk it would repeat.
    const bool reuseProbe = build && m_cfChainShape.pending && m_cfChainShape.headerId == headerId;
    if (!reuseProbe)
        m_cfChainShape = CfChainShape{};
    if (!reuseProbe)
        if (auto guard = DetectGuardRegion(headerId, build)) {
            return guard;
        }
    const auto &blocks = m_currentFunction->basicBlocks;
    if (headerId >= blocks.size())
        return std::nullopt;
    const auto &head = blocks[headerId];
    if (head.bType != BlockType::IfHeader || !head.ifStatementTrue.has_value() || !head.ifStatementFalse.has_value())
        return std::nullopt;

    // The shared OR target is the head's jump-to-true edge. Every link of the
    // chain must reach this same block.
    const uint32_t body = head.ifStatementTrue.value();
    // A block whose phi output is read later merges a value, not just control flow: walking past it
    // would drop that value (its stores and the branch that produced them) and hand the rest to the
    // wrong arm. Only a block that carries no observable merge is a pure control-flow trampoline.
    const auto carriesMergedValue = [&](uint32_t id) {
        if (id >= blocks.size())
            return true;
        for (const auto &phi : blocks[id].phiNodes) {
            if (phi.operands.empty() || phi.operands[0].type != LiftedOperandType::Register)
                continue;
            const SSARef merged{static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion};
            const auto users = m_currentFunction->users.find(merged);
            if (users != m_currentFunction->users.end() && !users->second.empty())
                return true;
        }
        return false;
    };
    // Trampolines only move control: unconditional jumps and constant boolean loads that
    // skip forward. Shuffled layouts put short-circuit operands behind such blocks.
    const auto isTrampoline = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType == BlockType::IfHeader || b.successors.size() != 1)
            return false;
        if (carriesMergedValue(id))
            return false;
        for (const LiftedInstruction *inst = b.lpHead; inst && inst <= b.lpTail; ++inst)
            if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::JUMP && inst->operation != LiftedOperation::LOADNJUMP &&
                inst->operation != LiftedOperation::PHI)
                return false;
        return true;
    };
    // A test on a boolean constant always takes one edge.
    const auto constantTaken = [&](uint32_t id, uint32_t &target, bool requireFalse) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType != BlockType::IfHeader || !b.lpTail || !b.ifStatementTrue.has_value() || !b.ifStatementFalse.has_value())
            return false;
        if ((b.lpTail->operation != LiftedOperation::JUMPIF && b.lpTail->operation != LiftedOperation::JUMPIFNOT) || b.lpTail->operands.empty() ||
            b.lpTail->operands[0].type != LiftedOperandType::Register)
            return false;
        const auto *definition = m_currentFunction->GetDefinition(b.lpTail->operands[0]);
        if (!definition || definition->operands.size() < 2 ||
            (definition->operation != LiftedOperation::LOAD && definition->operation != LiftedOperation::LOADNJUMP))
            return false;
        // Skipping the block as a chain link is only sound when the block does nothing but load the
        // tested constant and branch: a value diamond's join can carry stores of its own, and walking
        // past it drops them (and hands the rest of the block to the wrong arm).
        for (const LiftedInstruction *inst = b.lpHead; inst && inst < b.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI || inst == definition)
                continue;
            return false;
        }
        // The loaded constant is the short-circuit value itself when a phi merges it; skipping the
        // block would drop the value the expression produces, not just a control-flow detour.
        if (m_currentFunction->IsConsumedByPhi(b.lpTail->operands[0]))
            return false;
        const auto &source = definition->operands[1];
        bool value = false;
        if (source.type == LiftedOperandType::ImmediateBool) {
            value = source.value.imm.b;
        } else if (source.type == LiftedOperandType::ImmediateConstant) {
            const auto &constant = ConstantAt(source.value.imm.k);
            if (constant.kType != LUA_TBOOLEAN)
                return false;
            value = std::get<bool>(constant.constantData);
        } else {
            return false;
        }
        if (requireFalse && value)
            return false;
        const bool taken = b.lpTail->operation == LiftedOperation::JUMPIF ? value : !value;
        target = taken ? b.ifStatementTrue.value() : b.ifStatementFalse.value();
        return true;
    };
    const auto advanceTrampolines = [&](uint32_t start, bool requireFalseConstant, std::set<uint32_t> &skipped, bool &sawConstant) {
        uint32_t next = start;
        for (int hops = 0; hops < 64 && next < blocks.size(); ++hops) {
            uint32_t taken;
            if (isTrampoline(next)) {
                skipped.insert(next);
                next = blocks[next].successors.front();
                continue;
            }
            if (constantTaken(next, taken, requireFalseConstant)) {
                skipped.insert(next);
                sawConstant = true;
                next = taken;
                continue;
            }
            break;
        }
        return next < blocks.size() ? next : InvalidBlockId;
    };
    const auto truthyClosure = [&](uint32_t id) -> const LiftedInstruction * {
        if (id >= blocks.size())
            return nullptr;
        const auto &b = blocks[id];
        if (!b.lpTail || (b.lpTail->operation != LiftedOperation::JUMPIF && b.lpTail->operation != LiftedOperation::JUMPIFNOT) || b.lpTail->operands.empty() ||
            b.lpTail->operands[0].type != LiftedOperandType::Register)
            return nullptr;
        for (auto *inst = b.lpHead; inst && inst < b.lpTail; ++inst)
            if ((inst->operation == LiftedOperation::NEWCLOSURE || inst->operation == LiftedOperation::DUPCLOSURE) && !inst->operands.empty() &&
                inst->operands[0].type == LiftedOperandType::Register && inst->operands[0].value.reg == b.lpTail->operands[0].value.reg &&
                inst->operands[0].ssaVersion == b.lpTail->operands[0].ssaVersion) {
                // `x and function() end or y` also carries the closure out as the value; only a bare test folds to true
                const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
                if (users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const auto *user) { return user != b.lpTail; }))
                    return nullptr;
                return inst;
            }
        return nullptr;
    };
    // Structure confirmed. Lift each link's condition (the condition under which it reaches
    // `body`) and OR-fold left to right.
    const auto buildChainCondition = [&](const std::vector<std::pair<uint32_t, bool>> &links) -> std::shared_ptr<Expression> {
        std::vector<std::shared_ptr<Expression>> conditions;
        conditions.reserve(links.size());
        for (const auto &[blockId, invert] : links) {
            auto c = truthyClosure(blockId)
                         ? std::shared_ptr<Expression>(Fission::MakeShared<BooleanLiteralNode>(blocks[blockId].lpTail->operation == LiftedOperation::JUMPIF))
                         : LiftCondition(blocks[blockId].lpTail);
            if (invert)
                c = InvertCondition(c);
            conditions.push_back(std::move(c));
        }
        while (conditions.size() > 1) {
            std::vector<std::shared_ptr<Expression>> next;
            next.reserve((conditions.size() + 1) / 2);
            for (size_t i = 0; i < conditions.size(); i += 2) {
                if (i + 1 == conditions.size())
                    next.push_back(std::move(conditions[i]));
                else
                    next.push_back(Fission::MakeShared<BinaryExpressionNode>("or", std::move(conditions[i]), std::move(conditions[i + 1])));
            }
            conditions = std::move(next);
        }
        return std::move(conditions.front());
    };
    if (reuseProbe) {
        CfChainShape shape = std::move(m_cfChainShape);
        m_cfChainShape = CfChainShape{};
        return OrChainInfo{buildChainCondition(shape.links), shape.body, shape.elseIdx, std::move(shape.chainBlocks)};
    }
    const auto pureJumpTrampoline = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType == BlockType::IfHeader || b.successors.size() != 1 || carriesMergedValue(id))
            return false;
        for (const LiftedInstruction *inst = b.lpHead; inst && inst <= b.lpTail; ++inst)
            if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::JUMP && inst->operation != LiftedOperation::PHI)
                return false;
        return true;
    };
    const auto reachesBody = [&](uint32_t start) {
        uint32_t next = start;
        for (int hops = 0; hops < 8 && next != body && next < blocks.size() && pureJumpTrampoline(next); ++hops)
            next = blocks[next].successors.front();
        return next == body;
    };
    const auto isLink = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType != BlockType::IfHeader || !b.ifStatementTrue.has_value() || !b.ifStatementFalse.has_value() ||
            (!reachesBody(b.ifStatementTrue.value()) && !reachesBody(b.ifStatementFalse.value())))
            return false;
        const auto *closure = truthyClosure(id);
        for (auto *inst = b.lpHead; inst && inst < b.lpTail; ++inst)
            if (inst != closure && inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::PHI && !RendersInline(inst))
                return false;
        return true;
    };

    // `a or (false and b)` is just `a`: the false edge runs through the constant-false test,
    // which always reaches the statement's continuation. Return the single-term form.
    // A body that only loads a boolean is the true arm of a materialised value (`(a and b)` stores
    // the tested value); folding the false edge away would drop it, so that is a value diamond,
    // not a statement guard.
    const auto booleanValueArm = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &arm = blocks[id];
        if (arm.bType != BlockType::Standard || !arm.lpHead || !arm.lpTail || arm.successors.size() != 1)
            return false;
        bool boolLoad = false;
        for (const LiftedInstruction *inst = arm.lpHead; inst && inst <= arm.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP)
                continue;
            if (inst->operation != LiftedOperation::LOAD && inst->operation != LiftedOperation::MOVE)
                return false;
            boolLoad |= inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::ImmediateBool;
        }
        return boolLoad;
    };
    if (blocks[body].bType != BlockType::IfHeader) {
        std::set<uint32_t> skipped;
        bool sawConstant = false;
        const uint32_t next = advanceTrampolines(head.ifStatementFalse.value(), true, skipped, sawConstant);
        if (sawConstant && next != InvalidBlockId && next != body && !isLink(next) && !booleanValueArm(body)) {
            OrChainInfo info;
            info.bodyIdx = body;
            info.elseIdx = next;
            info.chainBlocks = {headerId};
            info.passedBlocks.assign(skipped.begin(), skipped.end());
            if (!build)
                return info;
            info.condition = LiftCondition(head.lpTail);
            return info;
        }
    }

    // Structural walk (no condition lifting): follow the run while each link shares `body`.
    struct Link {
        uint32_t blockId;
        bool invert;
    };
    std::vector<Link> links;
    // visited links, stamped per walk; a nested walk falls back to its own set
    const bool stamped = !m_chainWalkActive;
    struct WalkScope {
        bool &active;
        bool owner;
        ~WalkScope() {
            if (owner)
                active = false;
        }
    } walkScope{m_chainWalkActive, stamped};
    m_chainWalkActive = true;
    if (stamped) {
        if (m_chainStamp.size() < blocks.size())
            m_chainStamp.resize(blocks.size(), 0);
        if (++m_chainEpoch == 0) {
            std::ranges::fill(m_chainStamp, 0);
            m_chainEpoch = 1;
        }
    }
    boost::unordered_flat_set<uint32_t> nestedGuard;
    struct Guard {
        ASTLifter &self;
        bool stamped;
        boost::unordered_flat_set<uint32_t> &nested;
        bool contains(uint32_t id) const { return stamped ? id < self.m_chainStamp.size() && self.m_chainStamp[id] == self.m_chainEpoch : nested.contains(id); }
        void insert(uint32_t id) {
            if (stamped)
                self.m_chainStamp[id] = self.m_chainEpoch;
            else
                nested.insert(id);
        }
    } guard{*this, stamped, nestedGuard};
    uint32_t cur = headerId;
    uint32_t elseIdx = InvalidBlockId;
    bool complete = false;
    bool invertedFinal = false;
    bool truthyFinal = false;
    // a link whose fall-through is an earlier link of the run: a walk starting past that link would not stop there
    bool loopsBack = false;

    const auto rejects = [&](size_t linkCount) {
        if (!complete || linkCount < 2 || elseIdx == InvalidBlockId)
            return true;
        // The then-arm must be a statement arm, not a short-circuit link of a materialised value. `x and y`
        // stores the value in a register and tests it, and the join of that test (an immediate successor)
        // merges the tested value on the edge that keeps it. Such a block computes the value the enclosing
        // expression produces; lifting it as a guard would drop that value and hand the rest of the body to
        // the wrong edge. A real arm's test is a plain condition, never merged at its own join.
        if (blocks[body].lpTail && (blocks[body].lpTail->operation == LiftedOperation::JUMPIF || blocks[body].lpTail->operation == LiftedOperation::JUMPIFNOT) &&
            !blocks[body].lpTail->operands.empty() && blocks[body].lpTail->operands[0].type == LiftedOperandType::Register) {
            const auto &tested = blocks[body].lpTail->operands[0];
            for (const uint32_t successor : blocks[body].successors) {
                if (successor >= blocks.size() || successor == elseIdx)
                    continue;
                for (const auto &phi : blocks[successor].phiNodes) {
                    for (size_t i = 1; i < phi.operands.size(); ++i)
                        if (phi.operands[i].type == LiftedOperandType::Register && phi.operands[i].value.reg == tested.value.reg &&
                            phi.operands[i].ssaVersion == tested.ssaVersion)
                            return true;
                }
            }
        }
        if (!invertedFinal && !truthyFinal) {
            // Every link jumps to `body`: an `and` guard, read as `not a or not b`. Only when `body` is a real
            // arm that joins `elseIdx` later; if `body` is itself the join, this is a folded `x = a and b` value.
            const int32_t join = FindMergeBlock(body, elseIdx);
            if (join >= 0 && (static_cast<uint32_t>(join) == body || static_cast<uint32_t>(join) == elseIdx ||
                CanReach(elseIdx, body, static_cast<uint32_t>(join), {headerId})))
                return true;
        }
        return false;
    };

    // A walk from a later link of a rejected run follows the same links to the same end, unless a link's
    // fall-through is also entered from before this start; it then ends there instead.
    if (auto &last = m_rejectedChainWalk; last.blockCount == blocks.size() && last.body == body) {
        if (const auto at = last.position.find(headerId); at != last.position.end() && last.lowestPredecessorAfter[at->second] >= at->second) {
            complete = last.complete;
            elseIdx = last.elseIdx;
            invertedFinal = last.invertedFinal;
            truthyFinal = last.truthyFinal;
            if (rejects(last.lowestPredecessorAfter.size() - at->second))
                return std::nullopt;
            complete = invertedFinal = truthyFinal = false;
            elseIdx = InvalidBlockId;
        }
    }

    std::vector<uint32_t> skippedArms;
    const auto skipPureTrampolines = [&](uint32_t start) {
        std::vector<uint32_t> skipped;
        uint32_t next = start;
        for (int hops = 0; hops < 8 && next != body && pureJumpTrampoline(next); ++hops) {
            skipped.push_back(next);
            next = blocks[next].successors.front();
        }
        return std::pair{next, std::move(skipped)};
    };
    while (cur < blocks.size() && !guard.contains(cur)) {
        const auto &b = blocks[cur];
        if (b.bType != BlockType::IfHeader || !b.ifStatementTrue.has_value() || !b.ifStatementFalse.has_value())
            break;
        if (!b.lpTail || b.bTerminator != BlockTerminator::Conditional)
            break;

        const uint32_t bt = b.ifStatementTrue.value();
        const uint32_t bf = b.ifStatementFalse.value();
        const auto [trueArm, trueSkipped] = skipPureTrampolines(bt);
        const auto [falseArm, falseSkipped] = skipPureTrampolines(bf);

        if (trueArm == body) {
            links.push_back({cur, false});
            guard.insert(cur);
            skippedArms.insert(skippedArms.end(), trueSkipped.begin(), trueSkipped.end());
            // a test also reached from outside the chain is a join of the enclosing code, not the next term
            const bool enteredFromChain = bf < blocks.size() && std::ranges::all_of(blocks[bf].predecessors, [&](uint32_t p) { return guard.contains(p); });
            if (isLink(bf) && enteredFromChain) {
                if (!guard.contains(bf)) {
                    cur = bf; // fall-through is the next link
                    continue;
                }
                loopsBack = true;
            }
            elseIdx = bf;
            complete = true;
            truthyFinal = truthyClosure(cur) != nullptr;
            break;
        }
        if (falseArm == body) {
            links.push_back({cur, true}); // inverted final term: false edge reaches body
            guard.insert(cur);
            skippedArms.insert(skippedArms.end(), falseSkipped.begin(), falseSkipped.end());
            elseIdx = bt;
            complete = true;
            invertedFinal = true;
            break;
        }
        break; // does not share the body -> end of (non-)chain
    }

    if (rejects(links.size())) {
        if (!loopsBack && links.size() > 2 && std::ranges::none_of(links, [&](const Link &link) { return link.invert && link.blockId != links.back().blockId; })) {
            auto &last = m_rejectedChainWalk;
            last.blockCount = blocks.size();
            last.body = body;
            last.elseIdx = elseIdx;
            last.complete = complete;
            last.invertedFinal = invertedFinal;
            last.truthyFinal = truthyFinal;
            last.position.clear();
            for (uint32_t i = 0; i < links.size(); ++i)
                last.position.emplace(links[i].blockId, i);
            last.lowestPredecessorAfter.assign(links.size(), static_cast<uint32_t>(links.size()));
            for (size_t i = links.size() - 1; i-- > 0;) {
                uint32_t lowest = last.lowestPredecessorAfter[i + 1];
                for (const uint32_t pred : blocks[links[i + 1].blockId].predecessors)
                    if (const auto at = last.position.find(pred); at != last.position.end())
                        lowest = std::min(lowest, at->second);
                last.lowestPredecessorAfter[i] = lowest;
            }
            // an inverted final link tests another body; a walk cannot start there
            if (invertedFinal)
                last.position.erase(links.back().blockId);
        }
        return std::nullopt;
    }

    OrChainInfo info;
    info.bodyIdx = body;
    info.elseIdx = elseIdx;
    info.chainBlocks.reserve(links.size() + skippedArms.size());
    for (const auto &lk : links)
        info.chainBlocks.push_back(lk.blockId);
    info.chainBlocks.insert(info.chainBlocks.end(), skippedArms.begin(), skippedArms.end());
    if (!build) {
        m_cfChainShape.pending = true;
        m_cfChainShape.headerId = headerId;
        m_cfChainShape.body = body;
        m_cfChainShape.elseIdx = elseIdx;
        m_cfChainShape.links.clear();
        for (const auto &lk : links)
            m_cfChainShape.links.emplace_back(lk.blockId, lk.invert);
        m_cfChainShape.chainBlocks = info.chainBlocks;
        return info;
    }

    std::vector<std::pair<uint32_t, bool>> walkLinks;
    walkLinks.reserve(links.size());
    for (const auto &lk : links)
        walkLinks.emplace_back(lk.blockId, lk.invert);
    info.condition = buildChainCondition(walkLinks);
    return info;
}

bool ASTLifter::LeavesEmptyArm(const BasicBlock &test) const {
    const auto &code = m_currentFunction->lpLiftedFunction->instructions;
    for (auto at = static_cast<size_t>(test.lpTail->instructionIndex) + 1; at < code.size() && code[at].operation == LiftedOperation::NOP; ++at)
        if (!code[at].operands.empty())
            return true;
    return false;
}

std::optional<ASTLifter::OrChainInfo> ASTLifter::DetectGuardRegion(uint32_t headerId, bool build) {
    const auto &blocks = m_currentFunction->basicBlocks;
    using Expr = std::shared_ptr<Expression>;

    // Luau computes a condition term other than and/or/not/comparison into one register and tests it once
    // (compileConditionValue -> compileExprAuto): a single-entry region whose paths join at a test block
    // holding the only phi, for that register.
    struct ValueTerm {
        uint32_t test;
        std::set<uint32_t> region;
        std::vector<const LiftedInstruction *> leading;
    };
    const auto leadsTest = [&](const LiftedInstruction *inst, const BasicBlock &test, const LiftedOperand &joined) {
        if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || !test.lpTail)
            return false;
        const SSARef ref{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
        const auto users = m_currentFunction->users.find(ref);
        if (users == m_currentFunction->users.end() || users->second.size() != 1 || users->second.front() != test.lpTail)
            return false;
        const auto &operands = test.lpTail->operands;
        const auto at = [&](uint8_t reg, int32_t version) {
            return std::ranges::find_if(operands, [&](const LiftedOperand &operand) {
                return operand.type == LiftedOperandType::Register && operand.value.reg == reg && operand.ssaVersion == version;
            });
        };
        const auto own = at(ref.regIndex, ref.version), merged = at(static_cast<uint8_t>(joined.value.reg), joined.ssaVersion);
        return own != operands.end() && merged != operands.end() && own < merged;
    };
    // rebuilds the value flowing from `x` into `join`; with build == false it only checks the shape
    std::map<std::pair<uint32_t, uint32_t>, Expr> valueMemo;
    std::function<std::optional<Expr>(const ValueTerm &, uint32_t, uint32_t, bool)> valueOf;
    const auto edgeValue = [&](uint32_t from, uint32_t join, bool build) -> std::optional<Expr> {
        const auto &target = blocks[join];
        const auto at = std::ranges::find(target.predecessors, from);
        const auto index = static_cast<size_t>(at - target.predecessors.begin()) + 1;
        if (at == target.predecessors.end() || target.phiNodes.size() != 1 || index >= target.phiNodes.front().operands.size())
            return std::nullopt;
        if (!build)
            return Expr{};
        const auto &input = target.phiNodes.front().operands[index];
        const auto *definition = input.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(input) : nullptr;
        if (definition && (definition->operation == LiftedOperation::NEWCLOSURE || definition->operation == LiftedOperation::DUPCLOSURE))
            return Fission::MakeShared<BooleanLiteralNode>(true);
        return LiftExpression(input, true);
    };
    const auto diamond = [&](const ValueTerm &term, uint32_t x, uint32_t join, bool build) -> std::optional<Expr> {
        const auto &block = blocks[x];
        const uint32_t yesArm = *block.ifStatementTrue, noArm = *block.ifStatementFalse;
        const auto arm = [&](uint32_t target) { return target == join ? edgeValue(x, join, build) : valueOf(term, target, join, build); };
        const auto *tail = block.lpTail;
        // `r = a; JUMPIF(NOT) r -> join` keeps `a` as the value on that edge: `a or rest` / `a and rest`
        if ((tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
            tail->operands[0].type == LiftedOperandType::Register && (yesArm == join || noArm == join)) {
            const auto &target = blocks[join];
            const auto at = std::ranges::find(target.predecessors, x);
            const auto index = static_cast<size_t>(at - target.predecessors.begin()) + 1;
            if (at != target.predecessors.end() && target.phiNodes.size() == 1 && index < target.phiNodes.front().operands.size()) {
                const auto &input = target.phiNodes.front().operands[index];
                if (input.type == LiftedOperandType::Register && input.value.reg == tail->operands[0].value.reg &&
                    input.ssaVersion == tail->operands[0].ssaVersion) {
                    const bool truthyToJoin = (tail->operation == LiftedOperation::JUMPIF) == (yesArm == join);
                    Expr left = build ? LiftExpression(tail->operands[0], true) : Expr{};
                    const auto rest = arm(yesArm == join ? noArm : yesArm);
                    if (!rest)
                        return std::nullopt;
                    return build ? Expr(Fission::MakeShared<BinaryExpressionNode>(truthyToJoin ? "or" : "and", left, *rest)) : Expr{};
                }
            }
        }
        Expr condition = build ? LiftCondition(tail) : Expr{};
        auto yes = arm(yesArm);
        auto no = yes ? arm(noArm) : std::nullopt;
        if (!yes || !no)
            return std::nullopt;
        if (!build)
            return Expr{};
        // a comparison already is the boolean its `true`/`false` arms spell out
        const auto literal = [](const Expr &value, bool expected) {
            const auto boolean = AsLiteral<BooleanLiteralNode>(value);
            return boolean && boolean->value == expected;
        };
        const auto comparison = [](const Expr &value) {
            const auto compare = NodeCast<BinaryExpressionNode>(value);
            return compare &&
                   (compare->op == "==" || compare->op == "~=" || compare->op == "<" || compare->op == "<=" || compare->op == ">" || compare->op == ">=");
        };
        if (const auto negated = NodeCast<UnaryExpressionNode>(condition); negated && negated->op == "not " && comparison(negated->operand)) {
            condition = negated->operand;
            std::swap(yes, no);
        }
        const auto negation = NodeCast<UnaryExpressionNode>(condition);
        const bool boolean = comparison(condition) || (negation && negation->op == "not ");
        if (boolean && literal(*yes, true) && literal(*no, false))
            return condition;
        if (boolean && literal(*no, false))
            return Expr(Fission::MakeShared<BinaryExpressionNode>("and", condition, *yes));
        if (boolean && literal(*yes, true))
            return Expr(Fission::MakeShared<BinaryExpressionNode>("or", condition, *no));
        if (const auto negated = NodeCast<UnaryExpressionNode>(condition); negated && negated->op == "not ")
            return Expr(Fission::MakeShared<IfExpressionNode>(negated->operand, *no, *yes));
        return Expr(Fission::MakeShared<IfExpressionNode>(condition, *yes, *no));
    };
    valueOf = [&](const ValueTerm &term, uint32_t x, uint32_t join, bool build) -> std::optional<Expr> {
        if (x == join || !term.region.contains(x))
            return std::nullopt;
        if (build)
            if (const auto memo = valueMemo.find({x, join}); memo != valueMemo.end())
                return memo->second;
        const auto &block = blocks[x];
        std::optional<Expr> result;
        if (block.bTerminator == BlockTerminator::Conditional) {
            if (!block.ifStatementTrue || !block.ifStatementFalse)
                return std::nullopt;
            const int32_t inner = FindMergeBlock(*block.ifStatementTrue, *block.ifStatementFalse);
            if (inner < 0)
                return std::nullopt;
            if (static_cast<uint32_t>(inner) == join) {
                result = diamond(term, x, join, build);
            } else {
                // an inner value (a nested if-expression or and/or) joins first; its phi reads as that value
                const auto innerId = static_cast<uint32_t>(inner);
                if (!term.region.contains(innerId) || blocks[innerId].phiNodes.size() != 1)
                    return std::nullopt;
                const auto innerValue = diamond(term, x, innerId, build);
                if (!innerValue)
                    return std::nullopt;
                if (build) {
                    const auto &out = blocks[innerId].phiNodes.front().operands[0];
                    m_valueTermOverrides[SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion}] = *innerValue;
                }
                result = valueOf(term, innerId, join, build);
            }
        } else {
            if (block.successors.size() != 1)
                return std::nullopt;
            const uint32_t next = block.successors.front();
            result = next == join ? edgeValue(x, join, build) : valueOf(term, next, join, build);
        }
        if (build && result)
            valueMemo[{x, join}] = *result;
        return result;
    };
    const auto detectValueTerm = [&](uint32_t entryId) -> std::optional<ValueTerm> {
        const auto &entry = blocks[entryId];
        if (entry.bTerminator != BlockTerminator::Conditional || !entry.ifStatementTrue || !entry.ifStatementFalse)
            return std::nullopt;
        const int32_t join = FindMergeBlock(*entry.ifStatementTrue, *entry.ifStatementFalse);
        if (join < 0 || static_cast<uint32_t>(join) <= entryId)
            return std::nullopt;
        auto testId = static_cast<uint32_t>(join);
        // a value tested only to pick an enclosing value (`if (if b then x else y) then 1 else 2`) belongs to that outer term
        for (int depth = 0; depth < 8; ++depth) {
            const auto &inner = blocks[testId];
            if (inner.bType != BlockType::IfHeader || !inner.ifStatementTrue || !inner.ifStatementFalse || inner.phiNodes.size() != 1)
                break;
            const auto &out = inner.phiNodes.front().operands[0];
            const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion});
            if (users == m_currentFunction->users.end())
                break;
            // `(x and y) == (z or w)`: the first value joins, then the second, and the comparison reads both
            if (users->second.size() == 1 && users->second.front() != inner.lpTail) {
                const int32_t later = BlockOf(users->second.front());
                if (later <= static_cast<int32_t>(testId))
                    break;
                const auto &comparison = blocks[later];
                if (comparison.bType != BlockType::IfHeader || comparison.phiNodes.size() != 1 ||
                    comparison.bTerminator != BlockTerminator::Conditional ||
                    !leadsTest(&inner.phiNodes.front(), comparison, comparison.phiNodes.front().operands[0]))
                    break;
                testId = static_cast<uint32_t>(later);
                continue;
            }
            if (!std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == inner.lpTail; }))
                break;
            const int32_t outer = FindMergeBlock(*inner.ifStatementTrue, *inner.ifStatementFalse);
            if (outer <= static_cast<int32_t>(testId) || static_cast<size_t>(outer) >= blocks.size())
                break;
            const auto &candidate = blocks[outer];
            if (candidate.bType != BlockType::IfHeader || candidate.phiNodes.size() != 1 || candidate.bTerminator != BlockTerminator::Conditional)
                break;
            testId = static_cast<uint32_t>(outer);
        }
        const auto &test = blocks[testId];
        if (test.bType != BlockType::IfHeader || !test.ifStatementTrue || !test.ifStatementFalse || test.phiNodes.size() != 1 || !test.lpTail ||
            test.bTerminator != BlockTerminator::Conditional)
            return std::nullopt;
        const auto &phiOut = test.phiNodes.front().operands[0];
        const int32_t valueReg = phiOut.value.reg;
        ValueTerm term{testId, {}, {}};
        std::vector<uint32_t> walk{entryId};
        while (!walk.empty()) {
            const uint32_t id = walk.back();
            walk.pop_back();
            if (id == testId || term.region.contains(id))
                continue;
            if (id < entryId || id > testId || term.region.size() >= 16)
                return std::nullopt;
            const auto &block = blocks[id];
            // a nested value joins in its own block, read only by that block's test or as the test's earlier operand
            const auto innerJoin = [&] {
                const auto &out = block.phiNodes.front().operands[0];
                const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion});
                return block.bTerminator == BlockTerminator::Conditional && users != m_currentFunction->users.end() &&
                       (std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == block.lpTail; }) ||
                        leadsTest(&block.phiNodes.front(), test, phiOut));
            };
            if (!block.lpHead || block.successors.empty() || block.phiNodes.size() > 1 ||
                (block.phiNodes.size() == 1 && block.phiNodes.front().operands[0].value.reg != valueReg && !innerJoin()))
                return std::nullopt;
            for (const uint32_t successor : block.successors) {
                if (successor <= id)
                    return std::nullopt;
                walk.push_back(successor);
            }
            term.region.insert(id);
        }
        // entered only through the entry, left only through the test
        for (const uint32_t id : term.region)
            if (id != entryId)
                for (const uint32_t pred : blocks[id].predecessors)
                    if (!term.region.contains(pred))
                        return std::nullopt;
        for (const uint32_t pred : test.predecessors)
            if (!term.region.contains(pred))
                return std::nullopt;
        // the joined value is read only by the test
        if (const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(valueReg), phiOut.ssaVersion});
            users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (BlockOf(user) != static_cast<int32_t>(testId))
                    return std::nullopt;
        // every write of the value register is a value the expression reads; everything else inlines into it
        std::set<std::pair<int32_t, int32_t>> readVersions;
        for (const uint32_t id : term.region) {
            for (const auto &phi : blocks[id].phiNodes)
                for (size_t i = 1; i < phi.operands.size(); ++i)
                    readVersions.insert({phi.operands[0].value.reg, phi.operands[i].ssaVersion});
            const auto *tail = blocks[id].lpTail;
            if ((tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
                tail->operands[0].type == LiftedOperandType::Register && tail->operands[0].value.reg == valueReg)
                readVersions.insert({valueReg, tail->operands[0].ssaVersion});
        }
        for (size_t i = 1; i < test.phiNodes.front().operands.size(); ++i)
            readVersions.insert({valueReg, test.phiNodes.front().operands[i].ssaVersion});
        std::vector<uint32_t> checked(term.region.begin(), term.region.end());
        checked.push_back(testId);
        for (const uint32_t id : checked) {
            const auto &block = blocks[id];
            for (const LiftedInstruction *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
                if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI)
                    continue;
                if (inst == block.lpTail && (block.bTerminator == BlockTerminator::Conditional || inst->operation == LiftedOperation::JUMP))
                    continue;
                if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register && id != testId) {
                    if (readVersions.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion}))
                        continue;
                    // a temporary the term reads before reusing the register (`b % 4 == 0` evaluated into it) inlines like any other
                    if (inst->operands[0].value.reg == valueReg) {
                        const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(valueReg), inst->operands[0].ssaVersion});
                        if (users == m_currentFunction->users.end() || !std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                                const int32_t at = BlockOf(user);
                                return user->operation != LiftedOperation::PHI && at >= 0 &&
                                       (term.region.contains(static_cast<uint32_t>(at)) || static_cast<uint32_t>(at) == testId);
                            }))
                            return std::nullopt;
                    }
                }
                if (!RendersInline(inst)) {
                    // the test's operand computed ahead of the term renders ahead of it too: `(b % 4 == 0) == (b ~= 255 and c)`
                    if (id == entryId && leadsTest(inst, test, phiOut)) {
                        term.leading.push_back(inst);
                        continue;
                    }
                    return std::nullopt;
                }
            }
        }
        if (!valueOf(term, entryId, testId, false))
            return std::nullopt;
        return term;
    };

    std::set<uint32_t> headers, leaves, termBlocks, transparent;
    std::map<uint32_t, ValueTerm> valueTerms; // by entry
    std::map<uint32_t, uint32_t> termEntryOf; // test -> entry
    const auto detectTerm = [&](uint32_t entryId) { return detectValueTerm(entryId); };
    enum class Walk { Complete, TooManyExits, Rejected };
    std::set<uint32_t> oneSided;
    // tests with ids above `lastTerm` are exits rather than terms
    const auto walk = [&](uint32_t lastTerm) {
        headers.clear();
        leaves.clear();
        termBlocks.clear();
        transparent.clear();
        valueTerms.clear();
        termEntryOf.clear();
        std::vector<uint32_t> pending{headerId};
        while (!pending.empty()) {
            const auto id = pending.back();
            pending.pop_back();
            if (id >= blocks.size() || id < headerId || headers.size() > 24)
                return Walk::Rejected;
            if (leaves.size() > 2)
                return Walk::TooManyExits;
            if (headers.contains(id) || leaves.contains(id) || valueTerms.contains(id))
                continue;
            if (id > lastTerm || oneSided.contains(id)) {
                leaves.insert(id);
                continue;
            }
            if (id != headerId && !termBlocks.contains(id)) {
                const auto term = detectTerm(id);
                if (term && term->test <= lastTerm) {
                    const uint32_t testId = term->test;
                    if (headers.contains(testId) || termBlocks.contains(testId))
                        return Walk::Rejected;
                    termBlocks.insert(term->region.begin(), term->region.end());
                    termBlocks.insert(testId);
                    headers.insert(testId);
                    termEntryOf[testId] = id;
                    for (const auto successor : {*blocks[testId].ifStatementTrue, *blocks[testId].ifStatementFalse}) {
                        if (successor <= testId)
                            return Walk::Rejected;
                        pending.push_back(successor);
                    }
                    valueTerms.emplace(id, *term);
                    continue;
                }
            }
            const auto &block = blocks[id];
            if (block.bType == BlockType::Standard && block.successors.size() == 1 && block.phiNodes.empty() && block.lpHead && block.lpTail) {
                bool inlineOnly = true;
                for (const LiftedInstruction *inst = block.lpHead; inst && inst <= block.lpTail; ++inst)
                    if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::PHI && !RendersInline(inst)) {
                        inlineOnly = false;
                        break;
                    }
                if (inlineOnly) {
                    transparent.insert(id);
                    pending.push_back(block.successors.front());
                    continue;
                }
            }
            // the header's own merges join the code before the `if` (a loop it heads included), not a condition term
            bool conditionOnly = block.bType == BlockType::IfHeader && block.ifStatementTrue && block.ifStatementFalse && (block.phiNodes.empty() || (id == headerId && std::ranges::all_of(block.predecessors, [&](uint32_t p) { return p < id || BlockDominates(id, p); })));
            if (conditionOnly && id != headerId)
                for (auto *inst = block.lpHead; inst < block.lpTail; ++inst)
                    if (inst->operation != LiftedOperation::NOP && !RendersInline(inst))
                        conditionOnly = false;
            if (!conditionOnly) {
                leaves.insert(id);
                continue;
            }
            headers.insert(id);
            for (const auto successor : {*block.ifStatementTrue, *block.ifStatementFalse}) {
                if (successor <= id)
                    return Walk::Rejected;
                pending.push_back(successor);
            }
        }
        return leaves.size() > 2 ? Walk::TooManyExits : Walk::Complete;
    };
    // the then-body may open with its own test; every condition term is emitted before it, so retreat the latest term to an exit
    const auto resolveArm = [&](uint32_t target) {
        for (int hops = 0; hops < 16 && transparent.contains(target) && target < blocks.size() && blocks[target].successors.size() == 1; ++hops)
            target = blocks[target].successors.front();
        return target;
    };
    for (uint32_t lastTerm = InvalidBlockId;;) {
        const auto result = walk(lastTerm);
        if (result == Walk::Rejected)
            return std::nullopt;
        if (result == Walk::Complete) {
            // a test reaching only one exit decides nothing: it opens what follows the condition (an empty `elseif`)
            std::vector<uint32_t> found;
            for (const auto id : headers) {
                if (id == headerId || leaves.size() != 2)
                    continue;
                std::set<uint32_t> reached, seen{id};
                std::vector<uint32_t> stack{id};
                while (!stack.empty() && reached.size() < 2) {
                    const auto at = stack.back();
                    stack.pop_back();
                    for (const auto next : {*blocks[at].ifStatementTrue, *blocks[at].ifStatementFalse}) {
                        const uint32_t raw = valueTerms.contains(next) ? valueTerms.at(next).test : next;
                        const uint32_t step = resolveArm(raw);
                        if (leaves.contains(step))
                            reached.insert(step);
                        else if (headers.contains(step) && seen.insert(step).second)
                            stack.push_back(step);
                    }
                }
                if (reached.size() < 2)
                    found.push_back(id);
            }
            // with no body, the test ahead of an empty `elseif` arm fails into the next condition
            if (leaves.size() == 1) {
                const uint32_t shared = *leaves.begin();
                for (const auto id : headers) {
                    const auto &test = blocks[id];
                    const uint32_t next = *test.ifStatementTrue == shared ? *test.ifStatementFalse : *test.ifStatementFalse == shared ? *test.ifStatementTrue : InvalidBlockId;
                    if (next != InvalidBlockId && next > id && headers.contains(next) && !oneSided.contains(next) && LeavesEmptyArm(test)) {
                        found.push_back(next);
                        break;
                    }
                }
            }
            const auto marked = oneSided.size();
            oneSided.insert(found.begin(), found.end());
            if (oneSided.size() == marked)
                break;
            continue;
        }
        if (headers.size() < 2)
            return std::nullopt;
        lastTerm = *headers.rbegin() - 1;
    }
    // a condition with no body sends every test to one block; its jumps' polarity tells which read as the `then` side
    const bool bodiless = leaves.size() == 1;
    if (headers.size() < 2 || (leaves.size() != 2 && !bodiless))
        return std::nullopt;
    const auto bareReturn = [&](uint32_t id) {
        const auto &block = blocks[id];
        return block.bType == BlockType::Return && block.lpTail->operands.size() > 1 && block.lpTail->operands[1].value.imm.n == 1 &&
               std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &inst) {
                   return inst.operation == LiftedOperation::NOP || inst.operation == LiftedOperation::RETURN;
               });
    };
    if (m_entryReachableOf != m_currentFunction || m_entryReachable.size() != blocks.size()) {
        m_entryReachableOf = m_currentFunction;
        m_entryReachable.assign(blocks.size(), 0);
        if (!blocks.empty()) {
            std::vector<uint32_t> stack{blocks.front().dwBlockId};
            m_entryReachable[stack.front()] = 1;
            while (!stack.empty()) {
                const uint32_t id = stack.back();
                stack.pop_back();
                for (const uint32_t succ : blocks[id].successors)
                    if (succ < blocks.size() && !m_entryReachable[succ]) {
                        m_entryReachable[succ] = 1;
                        stack.push_back(succ);
                    }
            }
        }
    }
    const auto &reachable = m_entryReachable;
    for (const auto id : headers)
        if (id != headerId && !termEntryOf.contains(id))
            for (const auto pred : blocks[id].predecessors)
                if (!headers.contains(pred) && !transparent.contains(pred) && (pred >= blocks.size() || (reachable[pred] && blocks[pred].bType != BlockType::Dead)))
                    return std::nullopt;
    for (const auto &[entry, term] : valueTerms)
        for (const auto pred : blocks[entry].predecessors)
            if (!headers.contains(pred) && !transparent.contains(pred) && (pred >= blocks.size() || (reachable[pred] && blocks[pred].bType != BlockType::Dead)))
                return std::nullopt;
    // a def folded into the condition no longer reaches a phi that reads it on the path out of its test
    for (const auto leaf : leaves)
        for (const auto &phi : blocks[leaf].phiNodes)
            for (size_t i = 1; i < phi.operands.size(); ++i)
                if (const auto *def = phi.operands[i].type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(phi.operands[i]) : nullptr) {
                    const int defBlock = BlockOf(def);
                    if (defBlock >= 0 && static_cast<uint32_t>(defBlock) != headerId &&
                        (headers.contains(static_cast<uint32_t>(defBlock)) || termBlocks.contains(static_cast<uint32_t>(defBlock))))
                        return std::nullopt;
                }

    uint32_t body = *leaves.begin(), exit = *leaves.rbegin();
    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    const bool exitLeavesIteration = exit == loopExit || (loopExit != InvalidBlockId && blocks[exit].bType == BlockType::LoopLatch &&
                                                          std::ranges::find(blocks[exit].successors, loopExit) != blocks[exit].successors.end());
    // when the condition fails into a later test (the next `elseif`), the body is where the last test succeeds into
    const auto opensTest = [&](uint32_t id) {
        return oneSided.contains(id) || (blocks[id].bType == BlockType::IfHeader && blocks[id].bTerminator == BlockTerminator::Conditional);
    };
    const auto &lastTest = blocks[*headers.rbegin()];
    const uint32_t lastYes = resolveArm(*lastTest.ifStatementTrue);
    const uint32_t lastNo = resolveArm(*lastTest.ifStatementFalse);
    const uint32_t succeedsInto = !NegatedJump(*lastTest.lpTail) && leaves.contains(lastYes) ? lastYes : lastNo;
    const bool elseContinues = !bodiless && LeavesEmptyArm(lastTest) && leaves.contains(succeedsInto) && opensTest(succeedsInto == body ? exit : body);
    if (elseContinues && succeedsInto != body)
        std::swap(body, exit);
    if (!bodiless && !elseContinues && (bareReturn(body) || exitLeavesIteration))
        std::swap(body, exit);
    // pure value arms fold into one short-circuit value expression further up
    if (const int32_t join = bodiless || oneSided.contains(exit) ? -1 : FindMergeBlock(body, exit); join >= 0) {
        const auto pureArm = [&](uint32_t arm) {
            return arm == static_cast<uint32_t>(join) || IsDuplicableValueArm(arm, join) || IsDuplicablePureRegion(arm, join);
        };
        if (pureArm(body) && pureArm(exit))
            return std::nullopt;
    }

    std::vector<uint32_t> chainBlocks(headers.begin(), headers.end());
    chainBlocks.insert(chainBlocks.end(), termBlocks.begin(), termBlocks.end());
    chainBlocks.insert(chainBlocks.end(), transparent.begin(), transparent.end());
    if (!build)
        return OrChainInfo{nullptr, body, exit, std::move(chainBlocks)};
    const auto binary = [](const char *op, const Expr &lhs, const Expr &rhs) -> Expr { return Fission::MakeShared<BinaryExpressionNode>(op, lhs, rhs); };
    std::map<uint32_t, Expr> conditions;
    const uint32_t thenSide = bodiless ? InvalidBlockId - 1 : body, elseSide = bodiless ? InvalidBlockId - 2 : exit;
    conditions[thenSide] = Fission::MakeShared<BooleanLiteralNode>(true);
    conditions[elseSide] = Fission::MakeShared<BooleanLiteralNode>(false);
    const auto overridesBefore = m_valueTermOverrides;
    struct Test {
        Expr condition;
        uint32_t yes, no;
    };
    std::map<uint32_t, Test> tests;
    bool duplicated = false;
    for (auto it = headers.rbegin(); it != headers.rend(); ++it) {
        const auto &block = blocks[*it];
        const auto termEntry = termEntryOf.find(*it);
        if (termEntry != termEntryOf.end()) {
            for (const auto *leading : valueTerms.at(termEntry->second).leading)
                m_valueTermOverrides[SSARef{static_cast<uint8_t>(leading->operands[0].value.reg), leading->operands[0].ssaVersion}] =
                    LiftExpression(leading->operands[0], true);
            const auto &out = block.phiNodes.front().operands[0];
            m_valueTermOverrides[SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion}] =
                *valueOf(valueTerms.at(termEntry->second), termEntry->second, *it, true);
        }
        auto condition = LiftCondition(block.lpTail);
        // InvertCondition flips a comparison in place; the fold below needs it as lifted
        Expr lifted = condition;
        if (const auto compare = NodeCast<BinaryExpressionNode>(condition); compare && (compare->op == "==" || compare->op == "~="))
            lifted = Fission::MakeShared<BinaryExpressionNode>(*compare);
        // the last test always jumps to the else side
        const auto side = [&](uint32_t target, bool jump) {
            target = resolveArm(target);
            if (!bodiless || target != body)
                return target;
            return !jump ? thenSide : NegatedJump(*block.lpTail) || *block.ifStatementTrue == *block.ifStatementFalse ? elseSide : thenSide;
        };
        const uint32_t yesTarget = side(*block.ifStatementTrue, true), noTarget = side(*block.ifStatementFalse, false);
        auto yes = conditions.at(yesTarget), no = conditions.at(noTarget);
        // a header testing a literal (`c and false`) yields that literal too: only the leaves are decided
        const auto leaf = [&](uint32_t target) -> std::optional<bool> {
            return target == thenSide ? std::optional{true} : target == elseSide ? std::optional{false} : std::nullopt;
        };
        const auto yesBool = leaf(yesTarget), noBool = leaf(noTarget);
        Expr result;
        if (yesBool && noBool && *yesBool != *noBool)
            result = *yesBool ? condition : InvertCondition(condition);
        else if (yesBool && noBool)
            result = Fission::MakeShared<IfExpressionNode>(condition, yes, no);
        else if (yesBool)
            result = *yesBool ? binary("or", condition, no) : binary("and", InvertCondition(condition), no);
        else if (noBool)
            result = *noBool ? binary("or", InvertCondition(condition), yes) : binary("and", condition, yes);
        else if (auto either = NodeCast<BinaryExpressionNode>(no); either && either->op == "or" && either->right == yes)
            result = binary("or", binary("and", InvertCondition(condition), either->left), yes);
        else if (auto either = NodeCast<BinaryExpressionNode>(yes); either && either->op == "or" && either->right == no)
            result = binary("or", binary("and", condition, either->left), no);
        else {
            result = Fission::MakeShared<IfExpressionNode>(condition, yes, no);
            duplicated = true;
        }
        const auto node = [&](uint32_t target) {
            target = resolveArm(target);
            return valueTerms.contains(target) ? valueTerms.at(target).test : target;
        };
        tests[*it] = Test{lifted, node(yesTarget), node(noTarget)};
        conditions[*it] = result;
        if (termEntry != termEntryOf.end())
            conditions[termEntry->second] = result;
    }
    m_valueTermOverrides = overridesBefore;
    // shared tests (`(a and b or c and d) and e`) fold like the compiler emitted them: a test entered only from x and sharing one of
    // x's exits joins x by and/or, until one test remains
    if (duplicated) {
        std::map<uint32_t, int> entries;
        for (const auto &[id, test] : tests) {
            ++entries[test.yes];
            ++entries[test.no];
        }
        for (bool merged = true; merged && tests.size() > 1;) {
            merged = false;
            for (auto &[id, x] : tests) {
                const auto fold = [&](uint32_t next) {
                    const auto found = tests.find(next);
                    if (found == tests.end() || found->first == id || entries[next] != 1)
                        return false;
                    const Test y = found->second;
                    if (x.yes == next && x.no == y.no)
                        x.condition = binary("and", x.condition, y.condition);
                    else if (x.yes == next && x.no == y.yes)
                        x.condition = binary("or", InvertCondition(x.condition), y.condition);
                    else if (x.no == next && x.yes == y.yes)
                        x.condition = binary("or", x.condition, y.condition);
                    else if (x.no == next && x.yes == y.no)
                        x.condition = binary("and", InvertCondition(x.condition), y.condition);
                    else
                        return false;
                    --entries[y.yes == x.yes || y.yes == x.no ? y.yes : y.no];
                    x.yes = y.yes;
                    x.no = y.no;
                    tests.erase(found);
                    return true;
                };
                if (fold(x.yes) || fold(x.no)) {
                    merged = true;
                    break;
                }
            }
        }
        if (tests.size() == 1 && tests.begin()->first == headerId) {
            const auto &only = tests.begin()->second;
            if (only.yes == thenSide && only.no == elseSide)
                return OrChainInfo{only.condition, body, exit, std::move(chainBlocks)};
            if (only.yes == elseSide && only.no == thenSide)
                return OrChainInfo{InvertCondition(only.condition), body, exit, std::move(chainBlocks)};
        }
    }
    return OrChainInfo{conditions.at(headerId), body, exit, std::move(chainBlocks)};
}
