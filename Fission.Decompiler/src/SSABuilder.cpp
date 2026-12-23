#include "SSABuilder.hpp"
#include "Deserializer.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <array>
#include <libassert/assert.hpp>
#include <vector>

static const std::array<AccessType, 256> kOpcodeAccessTable = [] {
    std::array<AccessType, 256> table{};
    table.fill(AccessType::NoAccess);

    auto set = [&](LiftedOperation op, AccessType type) { table[static_cast<size_t>(op)] = type; };

    for (auto op : {LiftedOperation::SETGLOBAL,   LiftedOperation::SETUPVAL,       LiftedOperation::SETTABLE,    LiftedOperation::SETTABLEKS,
                    LiftedOperation::SETTABLEN,   LiftedOperation::SETLIST,        LiftedOperation::RETURN,      LiftedOperation::JUMPIF,
                    LiftedOperation::JUMPIFNOT,   LiftedOperation::JUMPIFEQ,       LiftedOperation::JUMPIFLE,    LiftedOperation::JUMPIFLT,
                    LiftedOperation::JUMPIFNOTEQ, LiftedOperation::JUMPIFNOTLE,    LiftedOperation::JUMPIFNOTLT, LiftedOperation::JUMPXEQK,
                    LiftedOperation::CAPTURE,     LiftedOperation::FASTCALL,       LiftedOperation::FASTPCALL,   LiftedOperation::FASTCALL1,
                    LiftedOperation::FASTCALL2,   LiftedOperation::FASTCALL2K,     LiftedOperation::FORGLOOP,    LiftedOperation::FORGPREP_NEXT,
                    LiftedOperation::FORGPREP,    LiftedOperation::FORGPREP_INEXT, LiftedOperation::FORNPREP,    LiftedOperation::FASTCALL3,
                    LiftedOperation::SETUDATAKS,  LiftedOperation::NEWCLASSMEMBER, LiftedOperation::CMPPROTO,    LiftedOperation::FORNLOOP}) {
        set(op, AccessType::Read);
    }

    for (auto op :
         {LiftedOperation::LOAD,          LiftedOperation::LOADNJUMP, LiftedOperation::MOVE,       LiftedOperation::GETGLOBAL,  LiftedOperation::GETUPVAL,
          LiftedOperation::GETIMPORT,     LiftedOperation::GETTABLE,  LiftedOperation::GETTABLEKS, LiftedOperation::GETTABLEN,  LiftedOperation::NEWCLOSURE,
          LiftedOperation::NAMECALL,      LiftedOperation::ADD,       LiftedOperation::SUB,        LiftedOperation::MUL,        LiftedOperation::DIV,
          LiftedOperation::MOD,           LiftedOperation::POW,       LiftedOperation::ADDK,       LiftedOperation::SUBK,       LiftedOperation::MULK,
          LiftedOperation::DIVK,          LiftedOperation::MODK,      LiftedOperation::POWK,       LiftedOperation::AND,        LiftedOperation::OR,
          LiftedOperation::ANDK,          LiftedOperation::ORK,       LiftedOperation::NOT,        LiftedOperation::MINUS,      LiftedOperation::LENGTH,
          LiftedOperation::NEWTABLE,      LiftedOperation::DUPTABLE,  LiftedOperation::GETVARARGS, LiftedOperation::DUPCLOSURE, LiftedOperation::SUBRK,
          LiftedOperation::CONCAT,        LiftedOperation::DIVRK,     LiftedOperation::IDIV,       LiftedOperation::IDIVK,      LiftedOperation::GETUDATAKS,
          LiftedOperation::NAMECALLUDATA, LiftedOperation::NEWCLASS,  LiftedOperation::CONDVALUE}) {
        set(op, AccessType::Write);
    }

    set(LiftedOperation::CALL, AccessType::Read);
    set(LiftedOperation::CALLFB, AccessType::Read);
    set(LiftedOperation::RETURN, AccessType::Deferred);

    return table;
}();

AccessType SSABuilder::GetRegisterAccess(const LiftedInstruction &op, size_t operandIndex) {
    if (op.operation == LiftedOperation::CAPTURE && operandIndex == 1 && op.operands.size() > 1 && op.operands[0].value.imm.n == 2)
        return AccessType::NoAccess;

    const AccessType baseType = kOpcodeAccessTable[static_cast<size_t>(op.operation)];

    if (baseType == AccessType::Write) {
        return (operandIndex == 0) ? AccessType::Write : AccessType::Read;
    }

    if (baseType == AccessType::ReadWrite) {
        return (operandIndex == 0) ? AccessType::ReadWrite : AccessType::Read;
    }

    return baseType;
}

static bool ReadsOperand(const LiftedInstruction &inst, size_t operandIndex) {
    const AccessType access = SSABuilder::GetRegisterAccess(inst, operandIndex);
    return inst.operands[operandIndex].type == LiftedOperandType::Register && (access == AccessType::Read || access == AccessType::ReadWrite);
}

bool SSABuilder::WritesFirstOperand(const LiftedInstruction &inst) {
    if (inst.operands.empty() || inst.operands[0].type != LiftedOperandType::Register)
        return false;
    const AccessType access = GetRegisterAccess(inst, 0);
    return access == AccessType::Write || access == AccessType::ReadWrite;
}

bool SSABuilder::IsMultret(const LiftedInstruction &inst) {
    switch (inst.operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
        return inst.operands.size() > 2 && inst.operands[2].value.imm.n == 0;
    case LiftedOperation::GETVARARGS:
        return inst.operands.size() > 1 && inst.operands[1].value.imm.n == 0;
    default:
        return false;
    }
}

std::optional<RegisterRange> SSABuilder::GetImplicitReads(const LiftedInstruction &inst) {
    const auto &ops = inst.operands;
    // counts are encoded plus one, 0 standing for "up to the top"
    const auto counted = [](int first, int32_t encoded) { return RegisterRange{first, (std::max)(encoded - 1, 0), encoded == 0}; };
    switch (inst.operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
        if (ops.size() > 1)
            return counted(ops[0].value.reg + 1, ops[1].value.imm.n);
        break;
    case LiftedOperation::RETURN:
        if (ops.size() > 1)
            return counted(ops[0].value.reg, ops[1].value.imm.n);
        break;
    case LiftedOperation::SETLIST:
        if (ops.size() > 2)
            return counted(ops[1].value.reg, ops[2].value.imm.n);
        break;
    case LiftedOperation::CONCAT:
        if (ops.size() > 2)
            return RegisterRange{ops[1].value.reg, (std::max)(ops[2].value.reg - ops[1].value.reg + 1, 0), false};
        break;
    case LiftedOperation::FORNPREP:
    case LiftedOperation::FORNLOOP:
    case LiftedOperation::FORGPREP:
    case LiftedOperation::FORGPREP_INEXT:
    case LiftedOperation::FORGPREP_NEXT:
    case LiftedOperation::FORGLOOP:
        if (!ops.empty())
            return RegisterRange{ops[0].value.reg, 3, false};
        break;
    default:
        break;
    }
    return std::nullopt;
}

std::vector<int> SSABuilder::GetImplicitDefinitions(const LiftedInstruction &inst) {
    std::vector<int> defs;
    switch (inst.operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB: {
        if (inst.operands.size() < 3)
            break; // hostile bytecode: truncated instruction
        int regStart = inst.operands[0].value.reg;
        int retCount = inst.operands[2].value.imm.n;
        int effectiveRetCount = (retCount == 0) ? 1 : (retCount - 1);
        for (int k = 0; k < effectiveRetCount; ++k) {
            defs.push_back(regStart + k);
        }
        break;
    }
    case LiftedOperation::NAMECALL:
    case LiftedOperation::NAMECALLUDATA: {
        if (inst.operands.empty())
            break;
        int regA = inst.operands[0].value.reg;
        defs.push_back(regA + 1); // Implicit Self
        break;
    }
    case LiftedOperation::GETVARARGS: {
        if (inst.operands.size() < 2)
            break;
        int baseReg = inst.operands[0].value.reg;
        int count = inst.operands[1].value.imm.n;
        int effectiveCount = (count == 0) ? 1 : (count - 1);
        for (int k = 0; k < effectiveCount; ++k) {
            defs.push_back(baseReg + k);
        }
        break;
    }
    case LiftedOperation::FORNLOOP: {
        if (!inst.operands.empty())
            defs.push_back(inst.operands[0].value.reg + 2);
        break;
    }
    case LiftedOperation::FORGLOOP: {
        if (inst.operands.empty())
            break;
        // Loop variables need definitions at the latch so header phis separate pre-loop values.
        const int base = inst.operands[0].value.reg;
        const int numVars = inst.operands.size() > 2 ? (inst.operands[2].value.imm.n & 0xFF) : 0;
        defs.push_back(base + 2);
        for (int k = 0; k < numVars; ++k)
            defs.push_back(base + 3 + k);
        break;
    }
    default:
        break;
    }
    return defs;
}

std::vector<int> &SSABuilder::VersionsOf(int32_t reg) {
    if (static_cast<size_t>(reg) >= versionStack.size())
        throw Fission::DecompilerError(std::format("malformed bytecode: register R{} is outside the function's stack space", reg));
    return versionStack[reg];
}

int32_t SSABuilder::NewVersion(int32_t reg) {
    auto &versions = VersionsOf(reg);
    versions.push_back(versionCounter[reg]++);
    return versions.back();
}

// Build gives every register its entry version, which nothing pops.
int32_t SSABuilder::CurrentVersion(int32_t reg) { return VersionsOf(reg).back(); }

static bool IsLoopPrep(LiftedOperation operation) {
    return operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT ||
           operation == LiftedOperation::FORGPREP_NEXT;
}

static bool IsFastcall(LiftedOperation operation) {
    return operation == LiftedOperation::FASTCALL || operation == LiftedOperation::FASTCALL1 || operation == LiftedOperation::FASTCALL2 ||
           operation == LiftedOperation::FASTCALL2K || operation == LiftedOperation::FASTCALL3;
}

// FORGLOOP assigns a generic-for's variables before every body run, so the header's entry edge carries none of them.
static std::bitset<256> GenericForVariables(const AnalyzedFunction &func, const BasicBlock &header, int maxRegs) {
    std::bitset<256> variables;
    if (!header.loopLatch || *header.loopLatch >= func.basicBlocks.size())
        return variables;
    const auto *latchTail = func.basicBlocks[*header.loopLatch].lpTail;
    if (!latchTail || latchTail->operation != LiftedOperation::FORGLOOP || latchTail->operands.size() < 3)
        return variables;
    const int base = latchTail->operands[0].value.reg;
    const int numVars = latchTail->operands[2].value.imm.n & 0xFF;
    const int end = std::min(maxRegs + 1, base + 3 + numVars);
    for (int reg = base + 3; reg < end; ++reg)
        variables[reg] = true;
    return variables;
}

// A path without a producer reads a stale top, which no program does: the producers on the other paths decide, and must agree.
void SSABuilder::FindOpenTops(const AnalyzedFunction &func) {
    static constexpr int kClosed = -1, kUnclear = -2, kEntering = -3;
    struct Reader {
        const LiftedInstruction *inst;
        uint32_t block;
        int first, top; // the producer, by its place in the code
    };
    m_openTops.clear();
    const auto &blocks = func.basicBlocks;
    const auto *code = func.lpLiftedFunction->instructions.data();
    const auto resultOf = [&](int producer) { return producer < 0 ? producer : static_cast<int>(code[producer].operands[0].value.reg); };
    std::vector<Reader> readers;
    std::vector<int> leaving(blocks.size(), kEntering);
    for (const auto &block : blocks) {
        if (!block.lpHead)
            continue;
        int top = kEntering;
        for (const LiftedInstruction *inst = block.lpHead; inst <= block.lpTail; ++inst) {
            if (const auto range = GetImplicitReads(*inst); range && range->open) {
                readers.push_back({inst, block.dwBlockId, range->first, top});
                top = kClosed;
            }
            if (IsMultret(*inst))
                top = static_cast<int>(inst - code);
            else if (inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB)
                top = kClosed;
        }
        leaving[block.dwBlockId] = top;
    }

    std::vector<int> entering(blocks.size(), kClosed);
    std::vector<bool> reached(blocks.size(), false);
    if (!std::ranges::all_of(readers, [&](const Reader &reader) { return resultOf(reader.top) >= reader.first; })) {
        std::vector<uint32_t> worklist{0};
        reached[0] = true;
        while (!worklist.empty()) {
            Fission::CheckDecompileDeadline();
            const uint32_t id = worklist.back();
            worklist.pop_back();
            const int top = leaving[id] == kEntering ? entering[id] : leaving[id];
            for (const uint32_t succ : blocks[id].successors) {
                if (succ >= blocks.size())
                    continue; // hostile bytecode: wild jump target
                const int known = entering[succ];
                const int met = (top == kClosed || top == known) ? known : (known == kClosed ? top : kUnclear);
                if (reached[succ] && met == known)
                    continue;
                reached[succ] = true;
                entering[succ] = met;
                worklist.push_back(succ);
            }
        }
    }

    for (const auto &reader : readers) {
        const int top = resultOf(reader.top == kEntering ? entering[reader.block] : reader.top);
        if (top >= reader.first)
            m_openTops.emplace(reader.inst, top);
        else if (reached[reader.block])
            throw Fission::DecompilerError(
                std::format("malformed bytecode: no single multret producer sets the stack top instruction {} reads", reader.inst->instructionIndex)
            );
    }
}

std::optional<RegisterRange> SSABuilder::ImplicitReads(const LiftedInstruction &inst) const {
    auto range = GetImplicitReads(inst);
    if (range && range->open)
        if (const auto top = m_openTops.find(&inst); top != m_openTops.end())
            range->count = top->second - range->first + 1;
    return range;
}

void SSABuilder::FindNotedPaths(const AnalyzedFunction &func) {
    notedPaths.clear();
    if (func.selectorsFrom == 0)
        return;
    const auto &blocks = func.basicBlocks;
    const auto &constants = func.lpLiftedFunction->lpDeserialized->constants;
    // the test alone in its block, of a selector
    const auto testIn = [&](uint32_t id) -> const LiftedInstruction * {
        if (id >= blocks.size() || !blocks[id].lpHead || !blocks[id].ifStatementTrue || !blocks[id].ifStatementFalse)
            return nullptr;
        const auto *at = blocks[id].lpHead;
        while (at < blocks[id].lpTail && at->operation == LiftedOperation::NOP)
            ++at;
        const bool tests = at->operation == LiftedOperation::JUMPIF || at->operation == LiftedOperation::JUMPIFNOT ||
                           (at->operation == LiftedOperation::JUMPXEQK && at->operands.size() == 4);
        return at == blocks[id].lpTail && tests && at->operands[0].value.reg >= func.selectorsFrom ? at : nullptr;
    };
    for (const auto &block : blocks) {
        const auto *test = block.lpHead && block.successors.size() == 1 ? testIn(block.successors.front()) : nullptr;
        if (!test)
            continue;
        const uint8_t selector = test->operands[0].value.reg;
        const auto *note = block.lpTail;
        uint32_t in = block.dwBlockId;
        for (size_t steps = 0; steps < blocks.size() && (note->operation == LiftedOperation::NOP || note->operation == LiftedOperation::JUMP); ++steps)
            if (note > blocks[in].lpHead) {
                --note;
            } else if (const auto &before = blocks[in].predecessors; before.size() == 1 && blocks[before.front()].successors.size() == 1) {
                in = before.front();
                note = blocks[in].lpTail;
            } else {
                break;
            }
        if (note->operation != LiftedOperation::LOAD || note->operands[0].value.reg != selector)
            continue;
        const auto &noted = note->operands[1];
        uint32_t at = block.successors.front();
        for (size_t steps = 0; test && test->operands[0].value.reg == selector && steps < blocks.size(); ++steps, test = testIn(at)) {
            std::optional<bool> jumps;
            if (test->operation == LiftedOperation::JUMPXEQK) {
                const auto &constant = constants[test->operands[2].value.imm.k].constantData;
                if (const auto *number = std::get_if<LuauNumber>(&constant); number && noted.type == LiftedOperandType::ImmediateInteger)
                    jumps = (*number == static_cast<double>(noted.value.imm.n)) != test->operands[3].value.imm.b;
            } else if (noted.type == LiftedOperandType::ImmediateBool) {
                jumps = noted.value.imm.b == (test->operation == LiftedOperation::JUMPIF);
            }
            if (!jumps)
                break;
            at = *jumps ? *blocks[at].ifStatementTrue : *blocks[at].ifStatementFalse;
            if (at >= blocks.size())
                break;
        }
        if (at < blocks.size() && at != block.successors.front())
            notedPaths[block.dwBlockId].target = at;
    }
}

// The CFG routes the loop latch back into the FOR*PREP block, but the VM runs the prep once: its reads
// happen on entry edges only. `liveInNormal` omits those reads and is what the latch edge observes.
void SSABuilder::ComputeLiveness(
    const AnalyzedFunction &func, int maxRegs, std::vector<std::bitset<256>> &liveIn, std::vector<std::bitset<256>> &liveInNormal
) {
    const size_t numBlocks = func.basicBlocks.size();
    liveIn.assign(numBlocks, {});
    liveInNormal.assign(numBlocks, {});
    genericVariables.assign(numBlocks, {});
    std::vector<std::bitset<256>> use(numBlocks), entryUse(numBlocks), def(numBlocks);

    for (const auto &block : func.basicBlocks) {
        if (!block.lpHead)
            continue;
        const uint32_t bid = block.dwBlockId;

        for (const LiftedInstruction *inst = block.lpHead; inst <= block.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP)
                continue;

            auto &reads = IsLoopPrep(inst->operation) && block.loopLatch.has_value() ? entryUse[bid] : use[bid];
            const auto markRead = [&](int reg) {
                if (reg < 256 && !def[bid][reg])
                    reads[reg] = true;
            };
            for (size_t i = 0; i < inst->operands.size(); ++i)
                if (ReadsOperand(*inst, i))
                    markRead(inst->operands[i].value.reg);
            if (const auto range = ImplicitReads(*inst))
                for (int reg = range->first; reg < range->first + range->count; ++reg)
                    markRead(reg);
            ForEachWrite(*inst, [&](int reg) {
                if (reg < 256)
                    def[bid][reg] = true;
            });
        }
        // a header that reads the register itself reads what its entry edges bring
        genericVariables[bid] = GenericForVariables(func, block, maxRegs) & ~use[bid];
    }

    // backward dataflow: a worklist seeded last-block-first revisits only predecessors of a block whose live-in changed
    std::vector<std::vector<uint32_t>> predecessors(numBlocks);
    for (const auto &block : func.basicBlocks)
        for (const uint32_t succ : block.successors)
            if (succ < numBlocks)
                predecessors[succ].push_back(block.dwBlockId);
    for (const auto &[from, noted] : notedPaths)
        predecessors[noted.target].push_back(from);
    std::vector<uint32_t> worklist(numBlocks);
    for (size_t i = 0; i < numBlocks; ++i)
        worklist[i] = static_cast<uint32_t>(i);
    std::vector<bool> queued(numBlocks, true);
    while (!worklist.empty()) {
        Fission::CheckDecompileDeadline();
        const uint32_t bid = worklist.back();
        worklist.pop_back();
        queued[bid] = false;
        std::bitset<256> liveOut;
        for (const uint32_t succ : func.basicBlocks[bid].successors) {
            if (succ >= numBlocks)
                continue; // hostile bytecode: wild jump target
            const bool latchEdge = func.basicBlocks[succ].loopLatch == bid;
            liveOut |= latchEdge ? liveInNormal[succ] : (liveIn[succ] & ~genericVariables[succ]);
        }
        if (const auto noted = notedPaths.find(bid); noted != notedPaths.end()) {
            const auto *test = func.basicBlocks[func.basicBlocks[bid].successors.front()].lpTail;
            liveOut &= liveIn[noted->second.target];
            liveOut[test->operands[0].value.reg] = true;
            noted->second.read = liveOut;
        }
        const auto normal = use[bid] | (liveOut & ~def[bid]);
        const auto incoming = normal | entryUse[bid];
        if (incoming == liveIn[bid] && normal == liveInNormal[bid])
            continue;
        liveIn[bid] = incoming;
        liveInNormal[bid] = normal;
        for (const uint32_t pred : predecessors[bid])
            if (!queued[pred]) {
                queued[pred] = true;
                worklist.push_back(pred);
            }
    }
}

void SSABuilder::CreatePhiNodes(AnalyzedFunction *lpOriginalFunction, const std::map<int32_t, DominatorInfo> &domInfo) {
    if (lpOriginalFunction->basicBlocks.empty())
        return;

    int numParams = 0;
    int maxRegs = 255;
    if (lpOriginalFunction->lpLiftedFunction && lpOriginalFunction->lpLiftedFunction->lpDeserialized) {
        maxRegs = lpOriginalFunction->lpLiftedFunction->lpDeserialized->maxstacksize;
        numParams = lpOriginalFunction->lpLiftedFunction->lpDeserialized->numparams;
    }

    std::vector<std::bitset<256>> liveIn, liveInNormal;
    FindOpenTops(*lpOriginalFunction);
    FindNotedPaths(*lpOriginalFunction);
    ComputeLiveness(*lpOriginalFunction, maxRegs, liveIn, liveInNormal);
    entryOnlyPhis.assign(lpOriginalFunction->basicBlocks.size(), {});

    std::vector<std::vector<int>> defBlocks(maxRegs + 1);

    if (lpOriginalFunction->lpLiftedFunction) {
        for (int i = 0; i < numParams; ++i) {
            defBlocks[i].push_back(0);
        }
    }

    for (auto &block : lpOriginalFunction->basicBlocks) {
        if (block.predecessors.size() < 2)
            continue;

        std::ranges::stable_sort(block.predecessors, [&](uint32_t a, uint32_t b) {
            bool aIsLatch = (a == block.loopLatch.value_or(-1));
            bool bIsLatch = (b == block.loopLatch.value_or(-1));

            if (aIsLatch != bIsLatch) {
                return !aIsLatch;
            }
            return a < b;
        });
    }

    for (const auto &block : lpOriginalFunction->basicBlocks) {
        if (!block.lpHead)
            continue;

        for (const LiftedInstruction *inst = block.lpHead; inst <= block.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP)
                continue;

            ForEachWrite(*inst, [&](int reg) {
                if (reg <= maxRegs && (defBlocks[reg].empty() || static_cast<uint32_t>(defBlocks[reg].back()) != block.dwBlockId))
                    defBlocks[reg].push_back(block.dwBlockId);
            });
        }
    }

    std::vector<int> workList;
    workList.reserve(lpOriginalFunction->basicBlocks.size());

    // Matching block count lets one bounds check protect frontier and liveness arrays.
    std::vector<int> hasPhi(lpOriginalFunction->basicBlocks.size(), 0);
    std::vector<int> inWorkList(lpOriginalFunction->basicBlocks.size(), 0);
    int visitedToken = 0;

    for (int reg = 0; reg <= maxRegs; ++reg) {
        if (defBlocks[reg].empty())
            continue;

        visitedToken++;
        workList = defBlocks[reg];

        for (uint32_t blk : workList) {
            if (blk < inWorkList.size())
                inWorkList[blk] = visitedToken;
        }

        size_t idx = 0;
        while (idx < workList.size()) {
            int blockId = workList[idx++];

            auto it = domInfo.find(blockId);
            if (it == domInfo.end())
                continue;

            for (uint32_t frontierId : it->second.dominanceFrontier) {
                if (frontierId >= hasPhi.size())
                    continue;

                // Skip dead phis.
                if (!liveIn[frontierId][reg])
                    continue;

                BasicBlock *frontierBlock = &lpOriginalFunction->basicBlocks[frontierId];
                const bool entryOnly = !liveInNormal[frontierId][reg];
                if (entryOnly) {
                    const auto entryEdges = std::ranges::count_if(frontierBlock->predecessors, [&](uint32_t p) { return frontierBlock->loopLatch != p; });
                    if (entryEdges < 2)
                        continue;
                }

                if (hasPhi[frontierId] != visitedToken) {
                    hasPhi[frontierId] = visitedToken;
                    entryOnlyPhis[frontierId][reg] = entryOnly;

                    LiftedInstruction phi{LiftedOperation::PHI, -1};
                    // An entry-block phi carries a trailing operand for the function-entry edge.
                    phi.operands.resize(1 + frontierBlock->predecessors.size() + (frontierId == 0 ? 1 : 0));

                    phi.operands[0].type = LiftedOperandType::Register;
                    phi.operands[0].value.reg = reg;

                    for (size_t k = 1; k < phi.operands.size(); ++k) {
                        phi.operands[k].type = LiftedOperandType::Register;
                        phi.operands[k].value.reg = reg;
                        phi.operands[k].ssaVersion = -1;
                    }

                    frontierBlock->phiNodes.push_back(std::move(phi));
                    Explain(
                        *frontierBlock, "inserted phi for R{} because B{} is in B{}'s dominance frontier and R{} is live on entry", reg, frontierId, blockId,
                        reg
                    );

                    if (inWorkList[frontierId] != visitedToken) {
                        inWorkList[frontierId] = visitedToken;
                        workList.push_back(frontierId);
                    }
                }
            }
        }
    }
}

// The prep runs on the loop's entry edge alone, so of the block's phi it reads what that edge brings.
static int32_t EntryVersion(const BasicBlock &header, int reg, int32_t version) {
    if (!header.loopLatch || header.predecessors.size() != 2 || !std::ranges::contains(header.predecessors, *header.loopLatch))
        return version;
    const size_t entry = header.predecessors[0] == *header.loopLatch ? 2 : 1;
    for (const auto &phi : header.phiNodes)
        if (phi.operands[0].value.reg == reg && phi.operands[0].ssaVersion == version && phi.operands[entry].ssaVersion >= 0)
            return phi.operands[entry].ssaVersion;
    return version;
}

std::vector<int> SSABuilder::RenameBlock(int blockId, AnalyzedFunction &func) {
    if (blockId < 0 || static_cast<size_t>(blockId) >= func.basicBlocks.size())
        return {};

    BasicBlock &block = func.basicBlocks[blockId];

    std::vector<int> varsDefinedHere;
    varsDefinedHere.reserve(16);

    const int numParameters =
        func.lpLiftedFunction && func.lpLiftedFunction->lpDeserialized ? static_cast<int>(func.lpLiftedFunction->lpDeserialized->numparams) : 0;

    const auto define = [&](int reg, LiftedInstruction *definition) {
        const int32_t version = NewVersion(reg);
        func.definitionMap[SSARef{reg, version}] = definition;
        varsDefinedHere.push_back(reg);
    };
    const auto use = [&](int reg, int32_t version, LiftedInstruction *user) {
        const SSARef ref{reg, version};
        func.useCounts[ref]++;
        func.users[ref].push_back(user);
    };
    // Version 0 is the function entry value. A non-parameter register still on it was
    // never written on any path reaching this read, so the VM would read a stack
    // leftover. That read has no defined meaning; refuse the chunk instead of
    // inventing a value for it.
    const auto requireWritten = [&](int reg, int32_t version) {
        if (version == 0 && reg >= numParameters)
            throw Fission::DecompilerError(std::format("malformed bytecode: register R{} is read before any write", reg));
    };

    for (auto &phi : block.phiNodes) {
        const int reg = phi.operands[0].value.reg;
        if (blockId == 0 && phi.operands.size() > block.predecessors.size() + 1) {
            phi.operands.back().ssaVersion = CurrentVersion(reg);
            use(reg, phi.operands.back().ssaVersion, &phi);
        }
        define(reg, &phi);
        phi.operands[0].ssaVersion = CurrentVersion(reg);
    }

    for (LiftedInstruction *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
        if (inst->operation == LiftedOperation::NOP)
            continue;

        // a fastcall only hints its CALL, which reads the same registers again
        const bool hint = IsFastcall(inst->operation);
        const bool list = inst->operation == LiftedOperation::SETLIST;
        const auto range = ImplicitReads(*inst);
        for (size_t i = 0; i < inst->operands.size(); ++i) {
            if (!ReadsOperand(*inst, i))
                continue;
            auto &op = inst->operands[i];
            const int reg = op.value.reg;
            op.ssaVersion = CurrentVersion(reg);
            const bool firstItem = list && i == 1;
            if (!hint && !firstItem)
                requireWritten(reg, op.ssaVersion);
            // the range counts the registers it covers itself
            if (!hint && !firstItem && (list || !range || !range->Contains(reg)))
                use(reg, op.ssaVersion, inst);
        }

        if (range) {
            // the loop variable is named after the phi FORNPREP reads
            const bool entryRead = IsLoopPrep(inst->operation) && inst->operation != LiftedOperation::FORNPREP;
            std::vector<int32_t> versions;
            versions.reserve(static_cast<size_t>(range->count));
            for (int reg = range->first; reg < range->first + range->count; ++reg) {
                const int32_t version = entryRead ? EntryVersion(block, reg, CurrentVersion(reg)) : CurrentVersion(reg);
                if (inst->operation == LiftedOperation::RETURN && !range->open)
                    requireWritten(reg, version);
                versions.push_back(version);
                use(reg, version, inst);
            }
            // the list runs on past its last register only while that one still holds the producer's first result
            if (range->open && !versions.empty()) {
                const auto tail = func.definitionMap.find(SSARef{range->first + range->count - 1, versions.back()});
                if (tail == func.definitionMap.end() || (tail->second->operation != LiftedOperation::PHI && !IsMultret(*tail->second)))
                    throw Fission::DecompilerError(
                        std::format("malformed bytecode: instruction {} reads multret results overwritten since", inst->instructionIndex)
                    );
            }
            // RETURN's first operand carries the base register version.
            if (inst->operation == LiftedOperation::RETURN && !versions.empty())
                inst->operands[0].ssaVersion = versions.front();
            func.implicitUses[inst] = std::move(versions);
        }

        ForEachWrite(*inst, [&](int reg) { define(reg, inst); });
        if (WritesFirstOperand(*inst))
            inst->operands[0].ssaVersion = CurrentVersion(inst->operands[0].value.reg);
    }

    for (const uint32_t succId : block.successors) {
        if (succId >= func.basicBlocks.size())
            continue; // hostile bytecode: wild jump target
        BasicBlock &succ = func.basicBlocks[succId];
        const auto edge = std::ranges::find(succ.predecessors, block.dwBlockId);
        if (edge == succ.predecessors.end())
            continue;
        const auto predIndex = static_cast<size_t>(edge - succ.predecessors.begin());
        const bool latchEdge = succ.loopLatch == block.dwBlockId;
        const auto noted = notedPaths.find(block.dwBlockId);

        for (auto &phi : succ.phiNodes) {
            const int reg = phi.operands[0].value.reg;
            auto &input = phi.operands[predIndex + 1];
            if (!latchEdge && genericVariables[succId][reg]) {
                input.ssaVersion = -1; // loop var: nothing flows in from the entry edge
                Explain(succ, "phi R{} input[{}] from B{} = undefined because generic-for entry has no loop value", reg, predIndex, block.dwBlockId);
                continue;
            }
            if (latchEdge && entryOnlyPhis[succId][reg]) {
                input.ssaVersion = -1;
                Explain(succ, "phi R{} input[{}] from latch B{} = undefined because only the loop prep reads it", reg, predIndex, block.dwBlockId);
                continue;
            }
            if (noted != notedPaths.end() && !noted->second.read[reg]) {
                input.ssaVersion = -1;
                Explain(succ, "phi R{} input[{}] from B{} = undefined because nothing on that path reads it", reg, predIndex, block.dwBlockId);
                continue;
            }
            // an entry value of a register above the parameters is a stack leftover; the lifter refuses a read that can see it
            input.ssaVersion = CurrentVersion(reg);
            use(reg, input.ssaVersion, &phi);
            Explain(succ, "phi R{} input[{}] from B{} = R{}#{} from the current dominator stack", reg, predIndex, block.dwBlockId, reg, input.ssaVersion);
        }
    }

    if (!varsDefinedHere.empty() || !block.phiNodes.empty())
        ExplainDetail(block, "renamed {} definitions, including {} phi outputs, under dominator-stack state", varsDefinedHere.size(), block.phiNodes.size());

    return varsDefinedHere;
}

void SSABuilder::Rename(int blockId, AnalyzedFunction &func, const std::map<int32_t, DominatorInfo> &domInfo) {
    struct Frame {
        int blockId;
        bool exiting = false;
        std::vector<int> definitions;
    };

    std::vector<Frame> frames;
    frames.push_back({blockId, false, {}});
    while (!frames.empty()) {
        Frame frame = std::move(frames.back());
        frames.pop_back();

        if (frame.exiting) {
            for (int reg : frame.definitions)
                versionStack[reg].pop_back();
            continue;
        }
        if (frame.blockId < 0 || static_cast<size_t>(frame.blockId) >= func.basicBlocks.size())
            continue;

        frames.push_back({frame.blockId, true, RenameBlock(frame.blockId, func)});
        if (auto it = domInfo.find(frame.blockId); it != domInfo.end())
            for (auto child = it->second.children.rbegin(); child != it->second.children.rend(); ++child)
                frames.push_back({*child, false, {}});
    }
}

void SSABuilder::Build(AnalyzedFunction &func) {
    DEBUG_ASSERT(!func.basicBlocks.empty());
    DEBUG_ASSERT(func.lpLiftedFunction != nullptr);
    if (m_debugNotes && m_debugNotes->Enabled())
        m_debugFunction = std::format(
            "F{} ({})", func.lpLiftedFunction->lpDeserialized ? static_cast<int>(func.lpLiftedFunction->lpDeserialized->bytecodeId) : -1,
            func.lpLiftedFunction->name
        );
    int totalRegs = 255;
    if (func.lpLiftedFunction && func.lpLiftedFunction->lpDeserialized) {
        totalRegs = func.lpLiftedFunction->lpDeserialized->maxstacksize;
    }
    Explain("function {}: building SSA for {} blocks and {} registers", m_debugFunction, func.basicBlocks.size(), totalRegs);

    this->versionStack.assign(totalRegs + 1, {});
    this->versionCounter.assign(totalRegs + 1, 0);

    for (auto &stack : this->versionStack) {
        stack.reserve(8);
    }

    const auto domInfo = AnalyzeDenominators(func);

    this->CreatePhiNodes(&func, domInfo);

    for (int r = 0; r <= totalRegs; ++r) {
        NewVersion(r);
    }

    Rename(0, func, domInfo);

    size_t phiCount = 0;
    for (const auto &block : func.basicBlocks)
        phiCount += block.phiNodes.size();
    Explain("function {}: SSA complete with {} phi nodes and {} definitions", m_debugFunction, phiCount, func.definitionMap.size());

    for (auto &sub : func.innerFunctions)
        this->Build(sub);
}
