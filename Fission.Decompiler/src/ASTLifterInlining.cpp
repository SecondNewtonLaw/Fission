//
// Created by Dottik on 23/9/2026.
//

#include "ASTLifter.hpp"
#include "ASTLifterShared.hpp"
#include "Analysis/ChunkFacts.hpp"
#include "Analysis/InstructionEffects.hpp"
#include "Analysis/ProgramEquivalence.hpp"
#include "DenominatorAnalysis.hpp"
#include "FloatingPointClassify.hpp"
#include "SSABuilder.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <functional>
#include <limits>
#include <ranges>
#include <span>

#ifndef NDEBUG
#if defined(__clang__)
#pragma clang optimize off
#endif
#endif

// A builtin fast path reads the call's arguments ahead of the CALL that consumes them.
static bool IsTableStore(const LiftedInstruction &inst) {
    return inst.operation == LiftedOperation::SETLIST || inst.operation == LiftedOperation::SETTABLE || inst.operation == LiftedOperation::SETTABLEKS ||
           inst.operation == LiftedOperation::SETTABLEN;
}

static const LiftedOperand &StoredTable(const LiftedInstruction &store) { return store.operands[store.operation == LiftedOperation::SETLIST ? 0 : 1]; }

static bool BuildsTable(const LiftedInstruction &inst) { return inst.operation == LiftedOperation::NEWTABLE || inst.operation == LiftedOperation::DUPTABLE; }

static bool SameRegisterValue(const LiftedOperand &a, const LiftedOperand &b) {
    return a.type == LiftedOperandType::Register && b.type == LiftedOperandType::Register && a.value.reg == b.value.reg && a.ssaVersion == b.ssaVersion;
}

static bool IsCall(const LiftedInstruction &inst) { return inst.operation == LiftedOperation::CALL || inst.operation == LiftedOperation::CALLFB; }

static bool LooksUpMethod(const LiftedInstruction &inst) {
    return inst.operation == LiftedOperation::NAMECALL || inst.operation == LiftedOperation::NAMECALLUDATA;
}

static bool OpensGenericFor(const LiftedInstruction &inst) {
    return inst.operation == LiftedOperation::FORGPREP || inst.operation == LiftedOperation::FORGPREP_NEXT || inst.operation == LiftedOperation::FORGPREP_INEXT;
}

static const LiftedInstruction *NextInstruction(const std::vector<LiftedInstruction> &instructions, const LiftedInstruction &inst) {
    for (auto next = static_cast<size_t>(inst.instructionIndex) + 1; next < instructions.size(); ++next)
        if (instructions[next].operation != LiftedOperation::NOP)
            return &instructions[next];
    return nullptr;
}

static bool IsArithmetic(LiftedOperation op) {
    switch (op) {
    case LiftedOperation::ADD:
    case LiftedOperation::SUB:
    case LiftedOperation::MUL:
    case LiftedOperation::DIV:
    case LiftedOperation::IDIV:
    case LiftedOperation::MOD:
    case LiftedOperation::POW:
    case LiftedOperation::ADDK:
    case LiftedOperation::SUBK:
    case LiftedOperation::MULK:
    case LiftedOperation::DIVK:
    case LiftedOperation::IDIVK:
    case LiftedOperation::MODK:
    case LiftedOperation::POWK:
        return true;
    default:
        return false;
    }
}

static std::vector<LiftedOperand> RegisterRun(int32_t first, const std::vector<int32_t> &versions) {
    std::vector<LiftedOperand> run(versions.size());
    for (size_t k = 0; k < versions.size(); ++k) {
        run[k].type = LiftedOperandType::Register;
        run[k].value.reg = static_cast<uint8_t>(first + static_cast<int32_t>(k));
        run[k].ssaVersion = versions[k];
    }
    return run;
}

// Consumers that evaluate an inlined call in place: returns, calls, arithmetic, indexing, stores, and optionally branch tests.
static bool EvaluatesInlinedCall(LiftedOperation op, bool branches) {
    switch (op) {
    case LiftedOperation::SETTABLE:
    case LiftedOperation::SETTABLEKS:
    case LiftedOperation::SETTABLEN:
    case LiftedOperation::SETGLOBAL:
    case LiftedOperation::SETUPVAL:
    case LiftedOperation::RETURN:
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
    case LiftedOperation::NAMECALL:
    case LiftedOperation::ADD:
    case LiftedOperation::SUB:
    case LiftedOperation::MUL:
    case LiftedOperation::DIV:
    case LiftedOperation::IDIV:
    case LiftedOperation::MOD:
    case LiftedOperation::POW:
    case LiftedOperation::CONCAT:
    case LiftedOperation::MINUS:
    case LiftedOperation::NOT:
    case LiftedOperation::LENGTH:
    case LiftedOperation::GETTABLE:
    case LiftedOperation::GETTABLEKS:
    case LiftedOperation::GETTABLEN:
    case LiftedOperation::SETLIST:
    case LiftedOperation::CONDVALUE:
        return true;
    case LiftedOperation::JUMPIFEQ:
    case LiftedOperation::JUMPIFNOTEQ:
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTLT:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFNOTLE:
    case LiftedOperation::JUMPIF:
    case LiftedOperation::JUMPIFNOT:
    case LiftedOperation::JUMPXEQK:
        return branches;
    default:
        return false;
    }
}

void ASTLifter::ConsumeInlinedDefs(const LiftedOperand &operand) {
    if (operand.type != LiftedOperandType::Register)
        return;
    auto *def = m_currentFunction->GetDefinition(operand);
    if (!def || def->operation == LiftedOperation::PHI || m_emission.FoldConsumed(def->instructionIndex))
        return;
    // a method setup is part of the call expression that consumes it
    const bool callSetup = def->operation == LiftedOperation::NAMECALL || def->operation == LiftedOperation::NAMECALLUDATA;
    if (!callSetup && !ShouldInline(def))
        return;
    m_emission.MarkFoldConsumed(def->instructionIndex);
    ConsumeInlinedInputs(*def);
}

void ASTLifter::ConsumeInlinedInputs(const LiftedInstruction &def) {
    for (const auto &input : ValueInputs(def))
        ConsumeInlinedDefs(input);
}

bool ASTLifter::IsDiamondBoolLoad(const LiftedOperand &operand) const {
    if (operand.type != LiftedOperandType::Register)
        return false;
    const auto *def = m_currentFunction->GetDefinition(operand);
    return def && m_diamondBoolLoads.contains(def);
}

std::vector<LiftedOperand> ASTLifter::SetListElements(const LiftedInstruction &setList) const {
    const auto versions = m_currentFunction->implicitUses.find(&setList);
    if (versions == m_currentFunction->implicitUses.end() || setList.operands.size() < 2)
        return {};
    return RegisterRun(setList.operands[1].value.reg, versions->second);
}

std::vector<LiftedOperand> ASTLifter::CallArguments(const LiftedInstruction &call) const {
    const auto versions = m_currentFunction->implicitUses.find(&call);
    if (versions == m_currentFunction->implicitUses.end() || call.operands.empty())
        return {};
    return RegisterRun(call.operands[0].value.reg + 1, versions->second);
}

std::vector<LiftedOperand> ASTLifter::ValueInputs(const LiftedInstruction &def) const {
    const bool call = def.operation == LiftedOperation::CALL || def.operation == LiftedOperation::CALLFB;
    if (def.operation == LiftedOperation::CONCAT && def.operands.size() > 2)
        if (const auto versions = m_currentFunction->implicitUses.find(&def); versions != m_currentFunction->implicitUses.end())
            if (auto run = RegisterRun(def.operands[1].value.reg, versions->second);
                static_cast<int>(run.size()) == def.operands[2].value.reg - def.operands[1].value.reg + 1)
                return run;
    std::vector<LiftedOperand> inputs = call ? CallArguments(def) : std::vector<LiftedOperand>{};
    for (size_t index = call ? 0 : 1; index < def.operands.size(); ++index)
        if (const auto access = SSABuilder::GetRegisterAccess(def, index);
            def.operands[index].type == LiftedOperandType::Register &&
            (def.operation == LiftedOperation::PHI || access == AccessType::Read || access == AccessType::ReadWrite))
            inputs.push_back(def.operands[index]);
    return inputs;
}

const LiftedInstruction *ASTLifter::SoleUser(const SSARef &ref) const {
    const auto users = m_currentFunction->users.find(ref);
    if (users == m_currentFunction->users.end() || users->second.empty())
        return nullptr;
    if (!m_registersShuffled)
        return std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == users->second.front(); })
                   ? users->second.front()
                   : nullptr;
    const LiftedInstruction *sole = nullptr;
    for (const LiftedInstruction *user : users->second) {
        if (!user || (user->operation == LiftedOperation::PHI && !m_livePhis.contains(user)))
            continue;
        if (sole && sole != user)
            return nullptr;
        sole = user;
    }
    return sole;
}

// Over the straight-line code after `user` up to an unconditional transfer: `reg` is never written again while a register
// above it is. A merge or an inlined body ends the evidence.
bool ASTLifter::RegisterHeldAfterUse(int32_t reg, const LiftedInstruction *user, const std::function<bool(const LiftedInstruction *)> &inlined) const {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto isTransfer = [](LiftedOperation op) {
        return op == LiftedOperation::JUMP || op == LiftedOperation::RETURN || op == LiftedOperation::BREAK || op == LiftedOperation::FORNLOOP ||
               op == LiftedOperation::FORGLOOP;
    };
    // Every step the walk takes before the transfer is answered from per-instruction state, so a query is a few lookups
    // instead of a scan over the rest of the block.
    if (reg >= 0 && reg < 256) {
        if (m_emHeldOf != m_currentFunction) {
            const size_t count = instructions.size();
            m_emHeldBlocker.assign(count, 0);
            m_emHeldEnd.assign(count, static_cast<int32_t>(count) - 1);
            m_emHeldMaxDef.assign(count, -1);
            for (auto &defining : m_emDefInstructions)
                defining.clear();
            int32_t end = static_cast<int32_t>(count) - 1, highest = -1;
            bool blocked = false;
            for (size_t at = count; at-- > 0;) {
                const auto &instruction = instructions[at];
                if (isTransfer(instruction.operation)) {
                    end = static_cast<int32_t>(at);
                    highest = -1;
                    blocked = false;
                }
                const int32_t block = BlockOf(&instruction);
                bool structural = instruction.operation != LiftedOperation::NOP;
                if (block >= 0)
                    structural = (blocks[block].lpHead == &instruction && blocks[block].predecessors.size() != 1 && blocks[block].lpTail &&
                                  !std::all_of(
                                      &instruction, static_cast<const LiftedInstruction *>(blocks[block].lpTail) + 1,
                                      [](const LiftedInstruction &step) {
                                          return step.operation == LiftedOperation::NOP || step.operation == LiftedOperation::JUMP ||
                                                 step.operation == LiftedOperation::RETURN;
                                      }
                                  )) ||
                                 inlined(&instruction) ||
                                 // a rebuilt call's frame sits wherever recovery put it
                                 (at < m_currentFunction->lpLiftedFunction->recoveredCallAt.size() &&
                                  m_currentFunction->lpLiftedFunction->recoveredCallAt[at] >= 0);
                blocked = blocked || structural;
                if (const auto defs = m_defsByInstruction.find(&instruction); defs != m_defsByInstruction.end())
                    for (const auto &ref : defs->second) {
                        highest = (std::max)(highest, static_cast<int32_t>(ref.regIndex));
                        m_emDefInstructions[ref.regIndex].push_back(static_cast<int32_t>(at));
                    }
                m_emHeldBlocker[at] = blocked ? 1 : 0;
                m_emHeldEnd[at] = end;
                m_emHeldMaxDef[at] = highest;
            }
            for (auto &defining : m_emDefInstructions)
                std::ranges::reverse(defining);
            m_emHeldOf = m_currentFunction;
        }
        const int32_t index = user->instructionIndex;
        if (index >= 0 && static_cast<size_t>(index) < instructions.size()) {
            // a transfer ends the walk before it records anything; a later blocking step or a write of `reg` ends it false
            if (isTransfer(user->operation))
                return false;
            const int32_t end = m_emHeldEnd[index];
            if (index + 1 > end || m_emHeldBlocker[index + 1])
                return false;
            const auto &defining = m_emDefInstructions[reg];
            const auto first = std::ranges::lower_bound(defining, index);
            if (first != defining.end() && *first <= end)
                return false;
            return m_emHeldMaxDef[index + 1] > reg;
        }
    }
    bool above = false;
    for (auto k = static_cast<size_t>(user->instructionIndex); k < instructions.size(); ++k) {
        const auto *at = &instructions[k];
        if (at != user) {
            const int32_t block = BlockOf(at);
            if (block < 0) {
                if (at->operation == LiftedOperation::NOP)
                    continue;
                return false;
            }
            // a merge that only transfers control allocates nothing; any other merge may come with a different frame
            if (blocks[block].lpHead == at && blocks[block].predecessors.size() != 1 && blocks[block].lpTail &&
                !std::all_of(at, static_cast<const LiftedInstruction *>(blocks[block].lpTail) + 1, [](const LiftedInstruction &step) {
                    return step.operation == LiftedOperation::NOP || step.operation == LiftedOperation::JUMP || step.operation == LiftedOperation::RETURN;
                }))
                return false;
            // an inlined body allocates its own frame above the call's arguments
            if (inlined(at))
                return false;
        }
        if (const auto defs = m_defsByInstruction.find(at); defs != m_defsByInstruction.end()) {
            if (std::ranges::any_of(defs->second, [&](const SSARef &def) { return def.regIndex == reg; }))
                return false;
            above = above || (at != user && std::ranges::any_of(defs->second, [&](const SSARef &def) { return def.regIndex > reg; }));
        }
        if (at->operation == LiftedOperation::JUMP || at->operation == LiftedOperation::RETURN || at->operation == LiftedOperation::BREAK ||
            at->operation == LiftedOperation::FORNLOOP || at->operation == LiftedOperation::FORGLOOP)
            return above;
    }
    return above;
}

bool ASTLifter::DecidesBefore(const LiftedInstruction *reader, const LiftedInstruction &step) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    const int32_t block = BlockOf(reader);
    return reader->instructionIndex < step.instructionIndex && block >= 0 && blocks[block].lpTail == reader && blocks[block].successors.size() == 2;
}

bool ASTLifter::OperandsOfNextWrite(int32_t reg, const LiftedInstruction *user) const {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    std::vector<SSARef> above;
    for (size_t k = static_cast<size_t>(user->instructionIndex) + 1; k < instructions.size() && k <= static_cast<size_t>(user->instructionIndex) + 256; ++k) {
        const auto &step = instructions[k];
        if (step.operation == LiftedOperation::RETURN || step.operation == LiftedOperation::BREAK || step.operation == LiftedOperation::FORNLOOP ||
            step.operation == LiftedOperation::FORGLOOP)
            return false;
        const auto defs = m_defsByInstruction.find(&step);
        if (defs == m_defsByInstruction.end())
            continue;
        if (std::ranges::none_of(defs->second, [&](const SSARef &def) { return def.regIndex == reg; })) {
            for (const auto &def : defs->second)
                if (def.regIndex > reg)
                    above.push_back(def);
            continue;
        }
        if (above.empty())
            return false;
        // the call this write loads the callee or an argument of reads it with the arguments above, and a loop its three values together
        std::vector<const LiftedInstruction *> takers{&step};
        for (const auto &def : defs->second)
            if (const auto users = m_currentFunction->users.find(def); def.regIndex == reg && users != m_currentFunction->users.end())
                for (const auto *reader : users->second)
                    switch (reader->operation) {
                    case LiftedOperation::CALL:
                    case LiftedOperation::CALLFB:
                    case LiftedOperation::FORNPREP:
                    case LiftedOperation::FORGPREP:
                    case LiftedOperation::FORGPREP_NEXT:
                    case LiftedOperation::FORGPREP_INEXT:
                        if (reader->operands[0].value.reg <= reg)
                            takers.push_back(reader);
                        break;
                    default:
                        break;
                    }
        // each value written above flows, through readers before this write, into it, or decides what does
        return std::ranges::all_of(above, [&](const SSARef &def) {
            std::vector<SSARef> pending{def}, seen{def};
            while (!pending.empty() && seen.size() < 256) {
                const auto users = m_currentFunction->users.find(pending.back());
                pending.pop_back();
                if (users == m_currentFunction->users.end())
                    continue;
                for (const auto *reader : users->second) {
                    if (std::ranges::contains(takers, reader) || DecidesBefore(reader, step))
                        return true;
                    if (reader->operation != LiftedOperation::PHI && (reader->instructionIndex <= user->instructionIndex || reader->instructionIndex > step.instructionIndex))
                        continue;
                    std::vector<SSARef> outputs;
                    if (const auto defs = m_defsByInstruction.find(reader); defs != m_defsByInstruction.end())
                        outputs = defs->second;
                    else if (reader->operation == LiftedOperation::PHI && !reader->operands.empty())
                        outputs.emplace_back(reader->operands[0].value.reg, reader->operands[0].ssaVersion);
                    // a field stored while its table is built goes where the table does
                    else if (IsTableStore(*reader) && StoredTable(*reader).type == LiftedOperandType::Register && StoredTable(*reader).value.reg > reg)
                        outputs.emplace_back(StoredTable(*reader).value.reg, StoredTable(*reader).ssaVersion);
                    for (const auto &output : outputs)
                        if (std::ranges::find(seen, output) == seen.end()) {
                            seen.push_back(output);
                            pending.push_back(output);
                        }
                }
            }
            return false;
        });
    }
    return false;
}

// Whether what runs after `user` finds `reg` taken: the first register it writes is above it, and not as an operand read together
// with what is written to `reg` next (`math.max(a, b)` loads its arguments first) or by a test that chooses it (`#t > 0 and a or b`).
// Only a local outlives its last read.
bool ASTLifter::HeldPast(int32_t reg, const LiftedInstruction *user) {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto &blocks = m_currentFunction->basicBlocks;
    std::vector<SSARef> above;
    // the frame a rebuilt call runs in is not the compiler's
    const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    const auto callOf = [&](const LiftedInstruction &step) {
        const auto at = static_cast<size_t>(step.instructionIndex);
        return at < rebuilt.size() ? rebuilt[at] : -1;
    };
    const auto framed = [&](const SSARef &def, int32_t call) {
        const auto users = m_currentFunction->users.find(def);
        return users == m_currentFunction->users.end() ||
               std::ranges::all_of(users->second, [&](const auto *reader) { return reader->operation != LiftedOperation::PHI && callOf(*reader) == call; });
    };
    const size_t start = static_cast<size_t>(user->instructionIndex) + 1, end = (std::min)(instructions.size(), start + 256);
    for (size_t k = start; k < end; ++k) {
        const auto &step = instructions[k];
        if (step.operation == LiftedOperation::NOP)
            continue;
        if (const int32_t call = callOf(step); call >= 0)
            if (const auto made = m_defsByInstruction.find(&step);
                made == m_defsByInstruction.end() || std::ranges::all_of(made->second, [&](const SSARef &def) { return framed(def, call); }))
                continue;
        const int32_t block = BlockOf(&step);
        if (block < 0 || (blocks[block].lpHead == &step && blocks[block].predecessors.size() != 1) || MayBeInlined(&step) ||
            step.operation == LiftedOperation::JUMP || step.operation == LiftedOperation::RETURN || step.operation == LiftedOperation::BREAK ||
            step.operation == LiftedOperation::FORNLOOP || step.operation == LiftedOperation::FORGLOOP)
            break;
        const auto defs = m_defsByInstruction.find(&step);
        if (defs == m_defsByInstruction.end())
            continue;
        const auto written = std::ranges::find(defs->second, reg, [](const SSARef &def) { return static_cast<int32_t>(def.regIndex); });
        if (written == defs->second.end()) {
            for (const auto &def : defs->second)
                if (def.regIndex > reg)
                    above.push_back(def);
            continue;
        }
        std::vector<const LiftedInstruction *> readers;
        if (const auto users = m_currentFunction->users.find(*written); users != m_currentFunction->users.end())
            readers.assign(users->second.begin(), users->second.end());
        // a method call reads its object ahead of the call that takes the arguments
        for (size_t at = 0, count = readers.size(); at < count; ++at)
            if (LooksUpMethod(*readers[at]) && static_cast<size_t>(readers[at]->instructionIndex) + 2 < instructions.size())
                readers.push_back(&instructions[readers[at]->instructionIndex + 2]);
        return !std::ranges::all_of(above, [&](const SSARef &def) {
            std::vector<SSARef> pending{def}, seen{def};
            while (!pending.empty() && seen.size() < 256) {
                const auto users = m_currentFunction->users.find(pending.back());
                pending.pop_back();
                if (users == m_currentFunction->users.end())
                    continue;
                for (const auto *reader : users->second) {
                    if (reader == &step || DecidesBefore(reader, step) || std::ranges::contains(readers, reader))
                        return true;
                    if (const auto outputs = m_defsByInstruction.find(reader); outputs != m_defsByInstruction.end())
                        for (const auto &output : outputs->second)
                            if (std::ranges::find(seen, output) == seen.end()) {
                                seen.push_back(output);
                                pending.push_back(output);
                            }
                }
            }
            return false;
        });
    }
    return !above.empty();
}

// code the compiler inlined from another function carries that function's earlier lines
bool ASTLifter::MayBeInlined(const LiftedInstruction *instruction) {
    const auto *deserialized = m_currentFunction->lpLiftedFunction->lpDeserialized;
    if (m_prefixMaxLineOwner != deserialized) {
        m_prefixMaxLineOwner = deserialized;
        m_prefixMaxLine.assign(deserialized ? deserialized->instructions.size() : 0, -1);
        int32_t highest = -1;
        for (size_t pc = 0; pc < m_prefixMaxLine.size(); ++pc) {
            m_prefixMaxLine[pc] = highest;
            highest = (std::max)(highest, deserialized->LineAt(static_cast<int32_t>(pc)).value_or(-1));
        }
    }
    // the origin map names the function a line belongs to; an unrolled loop's arms step back in lines without leaving their own
    const auto &origins = m_currentFunction->lpLiftedFunction->inlineOrigin;
    const auto line = deserialized->LineAt(instruction->instructionIndex);
    const auto pc = static_cast<size_t>(instruction->instructionIndex);
    if (line && pc < origins.size())
        return origins[pc] >= 0;
    return !line || pc >= m_prefixMaxLine.size() || m_prefixMaxLine[pc] > *line;
}

// whether `reg` is given up with the store that reads it, as `a.b` in `a.b.c = x` is: a local would hold it on, and would lie below a
// table made after it
bool ASTLifter::FreedByStore(const LiftedInstruction &store, int32_t reg) {
    const auto *deserialized = m_currentFunction->lpLiftedFunction->lpDeserialized;
    return !m_registersShuffled && IsTableStore(store) && deserialized->locvars.empty() && reg >= deserialized->numparams &&
           (store.operands[0].value.reg != reg || StoredTable(store).value.reg <= reg) && !HeldPast(reg, &store);
}

int32_t ASTLifter::ListFrame(const LiftedInstruction &call, int32_t target, int32_t temp) const {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    const auto rebuiltAt = [&](int32_t at) { return static_cast<size_t>(at) < rebuilt.size() ? rebuilt[at] : -1; };
    const auto between = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register && operand.value.reg > target && operand.value.reg < temp;
    };
    // a rebuilt call takes its arguments from the frame of the body it replaced
    if (const int32_t own = rebuiltAt(call.instructionIndex); own >= 0) {
        int32_t frame = temp;
        for (int32_t k = call.instructionIndex; k >= 0 && rebuiltAt(k) == own; --k)
            for (const auto &operand : instructions[k].operands)
                if (between(operand))
                    frame = (std::min)(frame, static_cast<int32_t>(operand.value.reg));
        return frame;
    }
    for (int32_t k = call.instructionIndex; k >= 0; --k) {
        const auto &step = instructions[k];
        const bool calls = step.operation == LiftedOperation::CALL || step.operation == LiftedOperation::CALLFB;
        if (step.operation == LiftedOperation::SETGLOBAL || step.operation == LiftedOperation::SETUPVAL ||
            (calls && step.operands.size() > 2 && step.operands[2].value.imm.n == 1))
            break;
        if (const auto defs = m_defsByInstruction.find(&step);
            defs != m_defsByInstruction.end() && std::ranges::any_of(defs->second, [&](const SSARef &def) { return def.regIndex < temp; }))
            break;
        if (std::ranges::any_of(step.operands, between))
            return -1;
    }
    return temp;
}

// whether the register of a value a store alone reads is still taken after it: `local x = a or b; t.k = x`
bool ASTLifter::OutlivesRead(const SSARef &value) {
    const auto *deserialized = m_currentFunction->lpLiftedFunction->lpDeserialized;
    const auto *reader = SoleUser(value);
    return reader && IsTableStore(*reader) && !m_registersShuffled && deserialized->locvars.empty() && value.regIndex >= deserialized->numparams &&
           !FreedByStore(*reader, value.regIndex);
}

// whether `reader` is a statement of its own after the line that made what it reads: a store names its target's line, a return and a test go
// by the last line their value was made on
bool ASTLifter::ReadLater(int32_t written, const LiftedInstruction &reader) const {
    const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto line = function->LineAt(written);
    if (!line || !function->locvars.empty() || written >= reader.instructionIndex)
        return false;
    // a rebuilt call has a line of the helper's, and so does what its result goes through on the way
    const auto fromHelper = [&] {
        const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
        std::vector<int32_t> parts{written};
        for (size_t k = 0; !rebuilt.empty() && k < parts.size() && k < 32; ++k) {
            if (static_cast<size_t>(parts[k]) < rebuilt.size() && rebuilt[parts[k]] >= 0)
                return true;
            for (const auto &operand : instructions[parts[k]].operands | std::views::drop(1))
                if (const auto *made = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
                    made && made->operation != LiftedOperation::PHI && made->instructionIndex < parts[k])
                    parts.push_back(made->instructionIndex);
        }
        return false;
    };
    switch (reader.operation) {
    case LiftedOperation::SETTABLE:
    case LiftedOperation::SETTABLEKS:
    case LiftedOperation::SETTABLEN:
    case LiftedOperation::SETGLOBAL:
    case LiftedOperation::SETUPVAL:
        return function->LineAt(reader.instructionIndex).value_or(0) > *line && !fromHelper();
    case LiftedOperation::RETURN:
        if (reader.operands.size() < 2 || reader.operands[1].value.imm.n != 2)
            return false;
        break;
    case LiftedOperation::JUMPIFEQ:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTEQ:
    case LiftedOperation::JUMPIFNOTLE:
    case LiftedOperation::JUMPIFNOTLT: {
        // `a and f(x)`, the comparison on the next line
        const int32_t block = BlockOf(&reader);
        const auto &blocks = m_currentFunction->basicBlocks;
        if (block < 0 || (blocks[block].predecessors.size() == 1 && blocks[blocks[block].predecessors[0]].bType == BlockType::IfHeader))
            return false;
        break;
    }
    case LiftedOperation::JUMPIF:
    case LiftedOperation::JUMPIFNOT:
    case LiftedOperation::JUMPXEQK:
        break;
    default:
        if (reader.operation != LiftedOperation::GETTABLE && reader.operation != LiftedOperation::GETTABLEKS && reader.operation != LiftedOperation::GETTABLEN)
            return false;
    }
    // an expression over several lines goes on past the line it is made on
    if (written > 0 && reader.operation != LiftedOperation::RETURN && function->LineAt(written - 1).value_or(0) > *line)
        return false;
    for (int32_t at = written + 1; at <= reader.instructionIndex; ++at)
        if (instructions[at].operation != LiftedOperation::NOP && function->LineAt(at).value_or(0) <= *line)
            return false;
    return !fromHelper();
}

// ReadLater, from where the value was made whole: a merge by the last of its inputs, a table by its last field
bool ASTLifter::ReadOnLaterLine(const SSARef &value, const LiftedInstruction &reader) {
    const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
    const auto *made = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, value.version});
    if (!made || !function->locvars.empty() || function->lineinfo.empty())
        return false;
    int32_t last = -1;
    if (made->operation == LiftedOperation::PHI) {
        const auto [known, fresh] = m_lastMerged.try_emplace(made, -1);
        if (fresh) {
            constexpr size_t kMostJoins = 32;
            std::vector<const LiftedInstruction *> joins{made};
            for (size_t k = 0; k < joins.size(); ++k)
                for (const auto &input : joins[k]->operands | std::views::drop(1))
                    if (const auto *arm = input.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(input) : nullptr; !arm)
                        continue;
                    else if (arm->operation != LiftedOperation::PHI)
                        known->second = (std::max)(known->second, arm->instructionIndex);
                    else if (joins.size() < kMostJoins && !std::ranges::contains(joins, arm))
                        joins.push_back(arm);
        }
        last = known->second;
    } else {
        last = made->operation == LiftedOperation::NAMECALL ? made->instructionIndex + 2 : made->instructionIndex;
        if (const auto users = BuildsTable(*made) ? m_currentFunction->users.find(value) : m_currentFunction->users.end();
            users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (IsTableStore(*user) && SameRegisterValue(StoredTable(*user), made->operands[0]) && user->instructionIndex < reader.instructionIndex)
                    last = (std::max)(last, user->instructionIndex);
    }
    return last >= 0 && !MayBeInlined(&m_currentFunction->lpLiftedFunction->instructions[last]) && ReadLater(last, reader);
}

// whether a value, or one it merges into, is read the way only a local is: copied up into a call's frame, taken by an operation that
// writes above it, or a boolean made only to be tested. A temporary is made in the slot that needs it.
bool ASTLifter::KeptInLocal(const SSARef &value) {
    const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
    if (m_registersShuffled || !function->locvars.empty() || value.regIndex < function->numparams)
        return false;
    const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    // whether a merge joins the operands of an `and`, `or` or comparison, all but the last tested or made a boolean: a condition jumps
    // on those and leaves no value
    const auto spellsTest = [&](const LiftedInstruction *merge) {
        const auto &blocks = m_currentFunction->basicBlocks;
        std::vector<const LiftedInstruction *> joins{merge};
        size_t plain = 0;
        bool skips = false;
        for (size_t k = 0; k < joins.size(); ++k) {
            const int32_t join = DefinitionBlock(joins[k]);
            for (size_t at = 1; at < joins[k]->operands.size(); ++at) {
                const auto &input = joins[k]->operands[at];
                const auto *made = input.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(input) : nullptr;
                if (!made || join < 0 || at > blocks[join].predecessors.size() || joins.size() > 32)
                    return false;
                const uint32_t from = blocks[join].predecessors[at - 1];
                skips = skips || (from < blocks.size() && blocks[from].bTerminator == BlockTerminator::Conditional);
                if (made->operation == LiftedOperation::NOT || made->operation == LiftedOperation::LOADNJUMP ||
                    (made->operation == LiftedOperation::LOAD && made->operands[1].type == LiftedOperandType::ImmediateBool))
                    continue;
                const auto users = m_currentFunction->users.find({static_cast<uint8_t>(input.value.reg), input.ssaVersion});
                if (users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [](const LiftedInstruction *user) {
                        return user->operation == LiftedOperation::JUMPIF || user->operation == LiftedOperation::JUMPIFNOT;
                    }))
                    continue;
                if (made->operation != LiftedOperation::PHI)
                    ++plain;
                else if (!std::ranges::contains(joins, made))
                    joins.push_back(made);
            }
        }
        return plain == 0 || (plain == 1 && skips);
    };
    const auto readsOf = [&](const SSARef &read) {
        LocalReads reads;
        const auto readers = m_currentFunction->users.find(read);
        if (readers == m_currentFunction->users.end())
            return reads;
        const auto *joined = m_currentFunction->GetDefinition({LiftedOperandType::Register, {read.regIndex}, read.version});
        for (const auto *reader : readers->second) {
            const auto &operands = reader->operands;
            if (reader->operation == LiftedOperation::PHI) {
                const SSARef next{static_cast<uint8_t>(operands[0].value.reg), operands[0].ssaVersion};
                if (m_livePhis.contains(reader) && next.regIndex == read.regIndex && !std::ranges::contains(reads.into, next))
                    reads.into.push_back(next);
                continue;
            }
            const auto at = static_cast<size_t>(reader->instructionIndex);
            if (at < rebuilt.size() && rebuilt[at] >= 0)
                continue;
            reads.local = joined && joined->operation == LiftedOperation::PHI && ReadOnLaterLine(read, *reader);
            if (reads.local)
                return reads;
            if (reader->operation == LiftedOperation::JUMPIF || reader->operation == LiftedOperation::JUMPIFNOT) {
                const auto *made = m_currentFunction->GetDefinition(operands[0]);
                reads.local = readers->second.size() == 1 && made && made->operation == LiftedOperation::PHI && spellsTest(made);
                if (reads.local)
                    return reads;
                continue;
            }
            const bool computes = reader->operation == LiftedOperation::MOVE || LooksUpMethod(*reader) || BinaryOperatorSymbol(reader->operation) ||
                                  reader->operation == LiftedOperation::GETTABLE || reader->operation == LiftedOperation::GETTABLEKS ||
                                  reader->operation == LiftedOperation::GETTABLEN || reader->operation == LiftedOperation::NOT ||
                                  reader->operation == LiftedOperation::MINUS || reader->operation == LiftedOperation::LENGTH;
            reads.local = computes && operands[0].value.reg > read.regIndex;
            if (reads.local)
                return reads;
        }
        return reads;
    };
    std::vector<SSARef> merged{value};
    for (size_t k = 0; k < merged.size() && k < 32; ++k) {
        auto known = m_localReads.find(merged[k]);
        if (known == m_localReads.end())
            known = m_localReads.emplace(merged[k], readsOf(merged[k])).first;
        if (known->second.local)
            return true;
        for (const auto &next : known->second.into)
            if (!std::ranges::contains(merged, next))
                merged.push_back(next);
    }
    return false;
}

// whether `reg` is given up with the call, rebuilt from its inlined body, that `reader` passes it to: a local would hold it on, and
// would lie below where the result goes
bool ASTLifter::FreedByRebuiltCall(const LiftedInstruction &reader, int32_t reg) {
    const auto &function = *m_currentFunction->lpLiftedFunction;
    const auto &rebuilt = function.recoveredCallAt;
    auto last = static_cast<size_t>(reader.instructionIndex);
    // the first instruction of the call fetches the function
    if (last == 0 || last >= rebuilt.size() || rebuilt[last] < 0 || rebuilt[last - 1] != rebuilt[last] || m_registersShuffled ||
        !function.lpDeserialized->locvars.empty() || reg < function.lpDeserialized->numparams)
        return false;
    while (last + 1 < rebuilt.size() && rebuilt[last + 1] == rebuilt[last])
        ++last;
    if (ReplacedByRebuiltCall(reader, reg))
        return true;
    const auto &call = function.instructions[last];
    const auto results = m_defsByInstruction.find(&call);
    int32_t landed = -1;
    if (results != m_defsByInstruction.end() && !results->second.empty()) {
        landed = results->second.front().regIndex;
        if (const auto *copy = SoleUser(results->second.front()); copy && copy->operation == LiftedOperation::MOVE)
            landed = copy->operands[0].value.reg;
    }
    return landed < reg && !HeldPast(reg, &call);
}

// whether the call, rebuilt from its inlined body, that `reader` passes `reg` to leaves its result there
bool ASTLifter::ReplacedByRebuiltCall(const LiftedInstruction &reader, int32_t reg) const {
    const auto &function = *m_currentFunction->lpLiftedFunction;
    const auto &rebuilt = function.recoveredCallAt;
    for (auto at = static_cast<size_t>(reader.instructionIndex) + 1; at < rebuilt.size() && rebuilt[at] >= 0 && rebuilt[at] == rebuilt[at - 1]; ++at)
        if (const auto made = m_defsByInstruction.find(&function.instructions[at]);
            made != m_defsByInstruction.end() && std::ranges::contains(made->second, reg, &SSARef::regIndex))
            return true;
    return false;
}

// whether `reader` takes `reg` as a slot of its own: a call's frame, a list, a concatenation, a loop header. Such a slot is filled for
// that reader alone, never a local. A method call whose object is not a local evaluates it where the method goes.
bool ASTLifter::FillsFrameOf(const LiftedInstruction &reader, int32_t reg) const {
    const int32_t base = reader.operands.empty() ? 0 : reader.operands[0].value.reg;
    switch (reader.operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB: {
        const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
        return base <= reg && (static_cast<size_t>(reader.instructionIndex) >= rebuilt.size() || rebuilt[reader.instructionIndex] < 0);
    }
    case LiftedOperation::FORNPREP:
    case LiftedOperation::FORNLOOP:
    case LiftedOperation::FORGPREP:
    case LiftedOperation::FORGPREP_NEXT:
    case LiftedOperation::FORGPREP_INEXT:
    case LiftedOperation::FORGLOOP:
        return base <= reg && reg < base + 3;
    case LiftedOperation::SETLIST:
        return base < reg;
    case LiftedOperation::RETURN: {
        // locals on top of the stack are returned where they are; past a copied one the list has slots of its own
        const auto returned = m_currentFunction->implicitUses.find(&reader);
        if (reg <= base || returned == m_currentFunction->implicitUses.end())
            return false;
        const auto count = (std::min)(static_cast<size_t>(reg - base), returned->second.size());
        return std::ranges::any_of(std::views::iota(size_t{0}, count), [&](const size_t k) {
            const auto *made = m_currentFunction->GetDefinition({LiftedOperandType::Register, {static_cast<uint8_t>(base + k)}, returned->second[k]});
            return made && made->operation == LiftedOperation::MOVE;
        });
    }
    case LiftedOperation::NAMECALL:
    case LiftedOperation::NAMECALLUDATA:
        return base == reg && reader.operands.size() > 1 && reader.operands[1].type == LiftedOperandType::Register && reader.operands[1].value.reg == reg;
    case LiftedOperation::CONCAT:
        return base != reg || reader.operands.size() < 2 || reader.operands[1].value.reg <= reg;
    default:
        return false;
    }
}

// whether `reader` is an operation whose result has a register below `reg`, taken before `reg` was: only a temporary lies above one, and
// a local declared ahead of another lies below it. `t.k` evaluates `t` in the result's own register.
bool ASTLifter::ComputedAbove(const LiftedInstruction &reader, int32_t reg) {
    const bool computes = BinaryOperatorSymbol(reader.operation) || reader.operation == LiftedOperation::GETTABLE ||
                          reader.operation == LiftedOperation::GETTABLEN || reader.operation == LiftedOperation::NOT ||
                          reader.operation == LiftedOperation::MINUS || reader.operation == LiftedOperation::LENGTH;
    const auto &target = reader.operands[0];
    if (!computes || m_registersShuffled || target.value.reg >= reg || target.value.reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams)
        return false;
    const SSARef result{static_cast<uint8_t>(target.value.reg), target.ssaVersion};
    const auto &versions = OlderValuesOf(result.regIndex).versions;
    return versions.empty() || versions.front() >= result.version || IsTemporary(result) || ShouldInline(&reader);
}

// the loop whose variable `merge` is; it takes over the register the start was put in
const LiftedInstruction *ASTLifter::CountsFrom(const LiftedInstruction &merge) {
    const int32_t owner = merge.operation == LiftedOperation::PHI ? DefinitionBlock(&merge) : -1;
    const auto *prep = owner >= 0 ? m_currentFunction->basicBlocks[owner].lpTail : nullptr;
    return prep && prep->operation == LiftedOperation::FORNPREP && FillsFrameOf(*prep, merge.operands[0].value.reg) ? prep : nullptr;
}

// what the one reader of a value writes over it: `f(x).a`
std::optional<SSARef> ASTLifter::WrittenOver(const SSARef &value) const {
    const auto readers = m_currentFunction->users.find(value);
    if (readers == m_currentFunction->users.end() || readers->second.size() != 1)
        return std::nullopt;
    const auto *reader = readers->second.front();
    if (reader->operation == LiftedOperation::PHI || LooksUpMethod(*reader) || IsCall(*reader) || reader->operands.empty() ||
        reader->operands[0].type != LiftedOperandType::Register || reader->operands[0].value.reg != value.regIndex ||
        reader->operands[0].ssaVersion <= value.version || SSABuilder::GetRegisterAccess(*reader, 0) != AccessType::Write)
        return std::nullopt;
    return SSARef{value.regIndex, reader->operands[0].ssaVersion};
}

// the lookup that is the one reader of a value and writes over it
const LiftedInstruction *ASTLifter::LookupOver(const SSARef &value) const {
    const auto next = WrittenOver(value);
    const auto *made = next ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {next->regIndex}, next->version}) : nullptr;
    return made && (made->operation == LiftedOperation::GETTABLE || made->operation == LiftedOperation::GETTABLEKS ||
                    made->operation == LiftedOperation::GETTABLEN)
               ? made
               : nullptr;
}

bool ASTLifter::SharesLine(const LiftedInstruction &first, const LiftedInstruction &second) const {
    const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
    return function->LineAt(first.instructionIndex) == function->LineAt(second.instructionIndex);
}

// whether a loop header takes the value. Its slots are the only temporaries a call's result is copied down to; anywhere else the
// copy means a `local`
bool ASTLifter::FillsLoopSlot(SSARef value) {
    while (const auto next = WrittenOver(value))
        value = *next;
    const auto readers = m_currentFunction->users.find(value);
    return readers != m_currentFunction->users.end() && std::ranges::any_of(readers->second, [&](const LiftedInstruction *reader) {
               return CountsFrom(*reader) ||
                      ((reader->operation == LiftedOperation::FORNPREP || OpensGenericFor(*reader)) && FillsFrameOf(*reader, value.regIndex));
           });
}

// whether `reader` is a field of the table `value` holds
bool ASTLifter::StoresOwnField(const SSARef &value, const LiftedInstruction &reader) const {
    const auto isValue = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register && operand.value.reg == value.regIndex && operand.ssaVersion == value.version;
    };
    return IsTableStore(reader) && isValue(StoredTable(reader)) && (reader.operation == LiftedOperation::SETLIST || !isValue(reader.operands[0]));
}

// whether `store` takes a table that was filled field by field into a constructor around it, or its register goes to another value at once:
// a local filled that way would hold the register on
bool ASTLifter::StoresNested(const LiftedInstruction &store, int32_t reg) {
    if (!FreedByStore(store, reg))
        return false;
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    for (size_t next = static_cast<size_t>(store.instructionIndex) + 1; next < instructions.size() && BlockOf(&instructions[next]) == BlockOf(&store); ++next)
        if (const auto defs = m_defsByInstruction.find(&instructions[next]); defs != m_defsByInstruction.end() && !defs->second.empty()) {
            if (std::ranges::contains(defs->second, reg, [](const SSARef &def) { return static_cast<int32_t>(def.regIndex); }))
                return true;
            break;
        }
    // no local opens above a table still being built; the outermost is asked first
    std::vector<SSARef> around;
    for (const auto *at = &store; at && around.size() < 256;) {
        const SSARef table{static_cast<uint8_t>(StoredTable(*at).value.reg), StoredTable(*at).ssaVersion};
        const auto *made = m_currentFunction->GetDefinition(StoredTable(*at));
        if (!made || !BuildsTable(*made))
            break;
        around.push_back(table);
        at = nullptr;
        if (const auto readers = m_currentFunction->users.find(table); readers != m_currentFunction->users.end() && !m_frameValues.contains(table))
            for (const auto *reader : readers->second)
                if (!StoresOwnField(table, *reader)) {
                    at = !at && IsTableStore(*reader) ? reader : nullptr;
                    if (!at)
                        break;
                }
    }
    bool nested = false;
    for (const auto &table : around | std::views::reverse)
        nested = IsTemporary(table);
    return nested;
}

// whether a value and all it merges with are only ever read as such a slot or by a store that gives it up, tests and the fields of a
// table on the way aside: `f(a or b)`. Where the locals are recorded, whether none of them holds it at any of its reads.
bool ASTLifter::IsTemporary(const SSARef &value) {
    if (m_frameValuesOf != m_currentFunction) {
        m_frameValues.clear();
        m_frameValuesOf = m_currentFunction;
        for (auto &ranges : m_debugLocalRanges)
            ranges.clear();
        for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
            m_debugLocalRanges[static_cast<uint8_t>(local.reg)].emplace_back(local.startpc, local.endpc);
        for (auto &ranges : m_debugLocalRanges)
            std::ranges::sort(ranges);
    }
    if (const auto known = m_frameValues.find(value); known != m_frameValues.end())
        return known->second;
    const bool recorded = !m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty();
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> seen{value};
    std::vector<SSARef> pending{value};
    const auto held = [&](const LiftedInstruction &reader) {
        const auto &ranges = m_debugLocalRanges[value.regIndex];
        const auto after = std::ranges::upper_bound(ranges, reader.instructionIndex, {}, &std::pair<int32_t, int32_t>::first);
        return after != ranges.begin() && reader.instructionIndex < std::prev(after)->second;
    };
    std::vector<SSARef> rest;
    bool filled = false, other = false;
    while (!pending.empty() && !other) {
        const SSARef at = pending.back();
        pending.pop_back();
        other = SharesCell(at);
        const auto *made = m_currentFunction->GetDefinition({LiftedOperandType::Register, {at.regIndex}, at.version});
        if (made && made->operation == LiftedOperation::PHI)
            for (size_t input = 1; input < made->operands.size(); ++input)
                if (const auto &from = made->operands[input]; from.type == LiftedOperandType::Register)
                    if (const SSARef merged{static_cast<uint8_t>(from.value.reg), from.ssaVersion}; seen.insert(merged).second)
                        pending.push_back(merged);
        const auto readers = m_currentFunction->users.find(at);
        if (readers == m_currentFunction->users.end())
            continue;
        if (const auto next = recorded || m_registersShuffled ? std::nullopt : WrittenOver(at)) {
            if (seen.insert(*next).second) {
                pending.push_back(*next);
                rest.push_back(*next);
            }
            continue;
        }
        const bool builds = !recorded && made && BuildsTable(*made);
        const auto fields = builds ? std::ranges::count_if(readers->second, [&](const auto *reader) { return StoresOwnField(at, *reader); }) : 0;
        const bool readOnce = std::ssize(readers->second) - fields == 1;
        for (const auto *reader : readers->second) {
            if (reader->operation == LiftedOperation::PHI) {
                const SSARef merge{static_cast<uint8_t>(reader->operands[0].value.reg), reader->operands[0].ssaVersion};
                if (const auto *prep = CountsFrom(*reader); prep && !(recorded && held(*prep))) {
                    filled = true;
                    continue;
                }
                if (m_livePhis.contains(reader) && seen.insert(merge).second)
                    pending.push_back(merge);
            } else if (builds && StoresOwnField(at, *reader)) {
                continue;
            } else if (fields > 0 && readOnce && IsTableStore(*reader) && StoresNested(*reader, value.regIndex)) {
                filled = true;
            } else if (
                recorded ? !held(*reader)
                         : FillsFrameOf(*reader, value.regIndex) ||
                               (readers->second.size() == 1 && ((FreedByStore(*reader, value.regIndex) && !ReadOnLaterLine(at, *reader)) ||
                                                                FreedByRebuiltCall(*reader, value.regIndex) || ComputedAbove(*reader, value.regIndex)))
            ) {
                filled = true;
            } else if (reader->operation != LiftedOperation::JUMPIF && reader->operation != LiftedOperation::JUMPIFNOT) {
                other = true;
                break;
            }
        }
    }
    const bool temporary = filled && !other;
    // what is written over a value that turned out a local may still be a temporary
    for (const auto &next : rest)
        if (!temporary)
            seen.erase(next);
    for (const auto &merged : seen)
        m_frameValues[merged] = temporary;
    return temporary;
}

bool ASTLifter::HoldsLoopVariablePastInnerLoop(int32_t reg, int32_t here) {
    const auto &outlived = OlderValuesOf(static_cast<uint8_t>(reg)).outlived;
    if (here < 0 || outlived.empty())
        return false;
    const auto &around = m_loopsOfBlock[here];
    return std::ranges::any_of(around, [&](const uint32_t outer) {
        const auto latch = m_loops[outer].latch;
        const auto *tail = latch < m_currentFunction->basicBlocks.size() ? m_currentFunction->basicBlocks[latch].lpTail : nullptr;
        if (!tail || tail->operation != LiftedOperation::FORGLOOP || tail->operands.size() < 3)
            return false;
        const int32_t first = tail->operands[0].value.reg + 3;
        return reg >= first && reg < first + static_cast<int32_t>(tail->operands[2].value.imm.n & 0xff) &&
               std::ranges::any_of(
                   around,
                   [&](const uint32_t inner) { return std::ranges::contains(outlived, inner) && m_loops[inner].members.size() < m_loops[outer].members.size(); }
               );
    });
}

// whether a closure shares the value by reference with a variable from ahead of the loop around it: a local of the body is
// closed at the end of every pass, unless the loop itself declares it
bool ASTLifter::WritesOuterCell(const SSARef &value, int32_t here) const {
    if (here < 0 || !m_referenceCapturedValues.contains(value))
        return false;
    const auto loop = InnermostLoopOf(here);
    if (!loop)
        return false;
    const auto latch = m_loops[*loop].latch;
    const auto *tail = latch < m_currentFunction->basicBlocks.size() ? m_currentFunction->basicBlocks[latch].lpTail : nullptr;
    if (tail && !tail->operands.empty()) {
        const int32_t base = tail->operands[0].value.reg;
        if (tail->operation == LiftedOperation::FORNLOOP && value.regIndex == base + 2)
            return true;
        if (tail->operation == LiftedOperation::FORGLOOP && tail->operands.size() > 2 && value.regIndex >= base + 3 &&
            value.regIndex < base + 3 + static_cast<int32_t>(tail->operands[2].value.imm.n & 0xff))
            return true;
    }
    return !ClosedEachPass(value.regIndex, *loop);
}

std::optional<uint32_t> ASTLifter::InnermostLoopOf(int32_t block) const {
    const auto &around = m_loopsOfBlock[block];
    return around.empty() ? std::nullopt : std::optional{std::ranges::min(around, {}, [&](const uint32_t id) { return m_loops[id].members.size(); })};
}

// whether a close is on the way from the loop's head back to it; an arm that leaves the loop can be laid out inside it
// whether an unread value written `here` is the first of a variable a loop writes on every pass and a closure shares
bool ASTLifter::OpensOuterCell(const SSARef &value, int32_t here) {
    return std::ranges::any_of(OlderValuesOf(value.regIndex).versions, [&](const int32_t version) {
        const SSARef write{value.regIndex, version};
        const auto *definition = version != value.version && m_referenceCapturedValues.contains(write)
                                     ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {write.regIndex}, version})
                                     : nullptr;
        const int32_t there = definition && definition->operation != LiftedOperation::PHI ? BlockOf(definition) : -1;
        if (there < 0 || !BlockDominates(here, there) || !WritesOuterCell(write, there))
            return false;
        std::vector<int32_t> pending{ReachingVersion(write, there).value_or(-1)};
        boost::unordered_flat_set<int32_t> seen{version};
        while (!pending.empty() && seen.size() < 32) {
            const int32_t at = pending.back();
            pending.pop_back();
            if (at == value.version)
                return true;
            const auto *merge =
                at >= 0 && seen.insert(at).second ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {write.regIndex}, at}) : nullptr;
            if (merge && merge->operation == LiftedOperation::PHI && !m_livePhis.contains(merge))
                for (const auto &input : merge->operands | std::views::drop(1))
                    pending.push_back(input.ssaVersion);
        }
        return false;
    });
}

bool ASTLifter::ClosesInPass(int32_t closeIndex, uint32_t loop) const {
    const auto &stream = m_currentFunction->lpLiftedFunction->instructions;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (closeIndex < std::get<0>(LoopSpanOf(loop)) || closeIndex > PassEndOf(loop))
        return false;
    int32_t block = BlockOf(&stream[closeIndex]);
    // an empty block taken out of the graph closes for the code it jumps to
    for (int hops = 0; block >= 0 && blocks[block].bType == BlockType::Dead && blocks[block].bBypassed && blocks[block].lpTail && hops < 32; ++hops) {
        const auto *tail = blocks[block].lpTail;
        const int32_t next = tail->operation == LiftedOperation::JUMP ? Fission::JumpTargetOf(*tail, tail->instructionIndex) : tail->instructionIndex + 1;
        block = next >= 0 && static_cast<size_t>(next) < stream.size() ? BlockOf(&stream[next]) : -1;
    }
    if (block < 0 || static_cast<size_t>(block) >= m_loopsOfBlock.size())
        return false;
    if (std::ranges::contains(m_loopsOfBlock[block], loop))
        return true;
    // blocks that only lead back are the end of the pass, members or not
    for (int hops = 0; hops < 8 && blocks[block].successors.size() == 1; ++hops) {
        block = static_cast<int32_t>(blocks[block].successors[0]);
        if (static_cast<uint32_t>(block) == m_loops[loop].header)
            return true;
    }
    return false;
}

// whether every pass of the loop ends the cell in `reg`: a local of its body
bool ASTLifter::ClosedEachPass(int32_t reg, uint32_t loop) const {
    const auto &closes = m_currentFunction->lpLiftedFunction->upvalueCloses;
    for (auto close = ClosesFrom(std::get<0>(LoopSpanOf(loop))); close != closes.end(); ++close) {
        if (m_closesSorted && close->first > PassEndOf(loop))
            break;
        if (close->second <= reg && ClosesInPass(close->first, loop))
            return true;
    }
    return false;
}

// whether a value written inside a loop is read once the loop is over: its local is declared ahead of the loop
bool ASTLifter::ReadPastItsLoop(const SSARef &value, int32_t here) {
    const auto readers = m_currentFunction->users.find(value);
    if (here < 0 || LoopsAround(here).empty() || readers == m_currentFunction->users.end())
        return false;
    return std::ranges::any_of(LoopsAround(here), [&](const uint32_t loop) {
        // a read laid out before the back edge sits on a path that leaves from inside the body
        const int32_t last = std::get<1>(LoopSpanOf(loop));
        return std::ranges::any_of(readers->second, [&](const LiftedInstruction *reader) {
            const int32_t there = reader->operation == LiftedOperation::PHI ? -1 : BlockOf(reader);
            return there >= 0 && reader->instructionIndex > last && !std::ranges::contains(LoopsAround(there), loop);
        });
    });
}

// whether the version is a variable's value rather than an expression's
bool ASTLifter::CarriesLocal(const SSARef &value, const LiftedInstruction *definition) {
    if (!definition)
        return false;
    if (definition->operation != LiftedOperation::PHI)
        return !ShouldInline(definition) && !IsTemporary(value);
    // a merge nothing reads carries no local
    if (!m_livePhis.contains(definition) || IsTemporary(value))
        return false;
    // a merge read once, in its own block, by an expression that writes below it was that expression's temporary
    const auto readers = m_currentFunction->users.find(value);
    if (readers == m_currentFunction->users.end() || readers->second.size() != 1)
        return true;
    const auto *reader = *readers->second.begin();
    return reader->operation == LiftedOperation::PHI || reader->operands.empty() || reader->operands[0].type != LiftedOperandType::Register ||
           SSABuilder::GetRegisterAccess(*reader, 0) != AccessType::Write || reader->operands[0].value.reg >= value.regIndex ||
           BlockOf(reader) != DefinitionBlock(definition);
}

bool ASTLifter::OlderLocalEncloses(const SSARef &current, int32_t here) {
    // a parameter's register holds that parameter for the whole function
    if (m_hoistedRegisters.contains(current.regIndex) || current.regIndex < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams)
        return true;
    if (HoldsLoopVariablePastInnerLoop(current.regIndex, here) || WritesOuterCell(current, here))
        return true;
    if (!IsTemporary(current) && ReadPastItsLoop(current, here))
        return true;
    // a value a read merge joins with others is one arm of a variable declared above the merge
    if (const auto read = m_currentFunction->users.find(current);
        read != m_currentFunction->users.end() && std::ranges::any_of(read->second, [&](const LiftedInstruction *user) {
            // a write every path to the merge passes first is where that variable starts, not one of its arms
            return m_livePhis.contains(user) && (here < 0 || DefinitionBlock(user) < 0 || !BlockDominates(here, DefinitionBlock(user)));
        }))
        return true;
    // the paths around this write rejoin what it or a later one stores: the variable is there on both
    if (!m_registersShuffled && here >= 0 && MergeSpansWrite(current.regIndex, here))
        return true;
    // no local holds a temporary's register
    if (IsTemporary(current))
        return false;
    // a cell every pass closes is a local of the pass: only what the pass itself declared encloses it
    if (const auto pass = here >= 0 && m_referenceCapturedValues.contains(current) ? InnermostLoopOf(here) : std::nullopt;
        pass && ClosedEachPass(current.regIndex, *pass)) {
        for (int32_t version = 0; version < current.version; ++version) {
            const auto *older = m_currentFunction->GetDefinition({LiftedOperandType::Register, {current.regIndex}, version});
            const int32_t there = older ? DefinitionBlock(older) : -1;
            const bool entry = older && older->operation == LiftedOperation::PHI && static_cast<uint32_t>(there) == m_loops[*pass].header;
            if (there >= 0 && !entry && std::ranges::contains(m_loopsOfBlock[there], *pass) && BlockDominates(there, here) &&
                CarriesLocal({current.regIndex, version}, older))
                return true;
        }
        return false;
    }
    if (m_olderLocalsOf != m_currentFunction) {
        m_olderLocals.clear();
        m_olderLocalsOf = m_currentFunction;
    }
    // versions whose verdict is settled (a memoized inline decision, or a merge) are kept; the scan resumes past them
    auto &known = m_olderLocals[current.regIndex];
    EnsureDominatorIntervals();
    if (known.coveredEpoch != m_dominatorEpoch) {
        known.covered.clear();
        known.unrooted = std::numeric_limits<int32_t>::max();
        known.coveredCarriers = 0;
        known.coveredEpoch = m_dominatorEpoch;
    }
    const auto &blocks = m_currentFunction->basicBlocks;
    for (; known.coveredCarriers < known.carriers.size(); ++known.coveredCarriers) {
        const auto [version, there] = known.carriers[known.coveredCarriers];
        if (there < 0) {
            known.unrooted = (std::min)(known.unrooted, version);
            continue;
        }
        if (static_cast<size_t>(there) >= blocks.size() || m_dominatorIntervals[there].first < 0)
            continue;
        const auto [from, to] = m_dominatorIntervals[there];
        int32_t cursor = from;
        if (const auto at = known.covered.upper_bound(cursor); at != known.covered.begin() && std::prev(at)->second.first >= cursor)
            cursor = std::prev(at)->second.first + 1;
        while (cursor <= to) {
            const auto next = known.covered.lower_bound(cursor);
            const bool last = next == known.covered.end() || next->first > to;
            if (const int32_t gapEnd = last ? to : next->first - 1; gapEnd >= cursor)
                known.covered.emplace_hint(next, cursor, std::pair{gapEnd, version});
            if (last)
                break;
            cursor = next->second.first + 1;
        }
    }
    int32_t enclosing = known.unrooted;
    if (here >= 0 && static_cast<size_t>(here) < blocks.size() && m_dominatorIntervals[here].first >= 0) {
        const int32_t point = m_dominatorIntervals[here].first;
        if (const auto at = known.covered.upper_bound(point); at != known.covered.begin() && std::prev(at)->second.first >= point)
            enclosing = (std::min)(enclosing, std::prev(at)->second.second);
    }
    if (enclosing < current.version)
        return true;
    if (!known.carriers.empty() && known.carriers.back().first >= current.version)
        return false;
    for (int32_t version = known.settled; version < current.version; ++version) {
        const auto *older = m_currentFunction->GetDefinition({LiftedOperandType::Register, {current.regIndex}, version});
        const bool carries = CarriesLocal({current.regIndex, version}, older);
        const bool settled = !older || older->operation == LiftedOperation::PHI || m_shouldInlineMemo.contains(older);
        const int32_t there = carries ? DefinitionBlock(older) : 0;
        if (settled && version == known.settled) {
            known.settled = version + 1;
            if (carries)
                known.carriers.emplace_back(version, there);
        }
        if (carries && (there < 0 || BlockDominates(there, here)))
            return true;
    }
    return false;
}
void ASTLifter::EnsureDominatorIntervals() {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (m_dominatorIntervals.size() != blocks.size()) {
        ++m_dominatorEpoch;
        if (!m_dominators)
            m_dominators = AnalyzeDenominators(*m_currentFunction);
        m_dominatorIntervals.assign(blocks.size(), {-1, -1});
        int32_t clock = 0;
        std::vector<std::pair<int32_t, size_t>> stack;
        for (const auto &[id, info] : *m_dominators) {
            if ((info.idom >= 0 && info.idom != id) || id < 0 || static_cast<size_t>(id) >= blocks.size() || m_dominatorIntervals[id].first >= 0)
                continue;
            m_dominatorIntervals[id].first = clock++;
            stack.emplace_back(id, 0);
            while (!stack.empty()) {
                auto &[node, next] = stack.back();
                const auto found = m_dominators->find(node);
                if (found != m_dominators->end() && next < found->second.children.size()) {
                    const int32_t child = found->second.children[next++];
                    if (child >= 0 && static_cast<size_t>(child) < blocks.size() && m_dominatorIntervals[child].first < 0) {
                        m_dominatorIntervals[child].first = clock++;
                        stack.emplace_back(child, 0);
                    }
                    continue;
                }
                m_dominatorIntervals[node].second = clock++;
                stack.pop_back();
            }
        }
    }
}
bool ASTLifter::BlockDominates(int32_t dominator, int32_t block) {
    EnsureDominatorIntervals();
    const auto &blocks = m_currentFunction->basicBlocks;
    if (dominator < 0 || block < 0 || static_cast<size_t>(dominator) >= blocks.size() || static_cast<size_t>(block) >= blocks.size())
        return false;
    const auto [outerIn, outerOut] = m_dominatorIntervals[dominator];
    const auto [innerIn, innerOut] = m_dominatorIntervals[block];
    return outerIn >= 0 && innerIn >= 0 && outerIn <= innerIn && innerOut <= outerOut;
}
// the loops whose body `block` is written in: those it is part of, and those whose header it follows from without passing their end
const std::vector<uint32_t> &ASTLifter::LoopsAround(int32_t block) {
    if (m_loopsAround.size() != m_loopsOfBlock.size()) {
        EnsureDominatorIntervals();
        m_loopsAround = m_loopsOfBlock;
        boost::unordered_flat_map<uint32_t, uint32_t> followOf;
        for (const auto &loop : m_currentFunction->loopTable.loops)
            if (loop.follow)
                followOf.emplace(loop.header, *loop.follow);
        std::vector<std::pair<int32_t, int32_t>> outermostFirst;
        for (const auto &[id, info] : *m_dominators)
            if (id >= 0 && static_cast<size_t>(id) < m_loopsAround.size() && info.idom >= 0 && info.idom != id && m_dominatorIntervals[id].first >= 0)
                outermostFirst.emplace_back(m_dominatorIntervals[id].first, id);
        std::ranges::sort(outermostFirst);
        std::vector<int32_t> inside(m_loops.size(), -1);
        for (const auto &[_, id] : outermostFirst) {
            auto &around = m_loopsAround[id];
            for (const uint32_t loop : around)
                inside[loop] = id;
            for (const uint32_t loop : m_loopsAround[m_dominators->at(id).idom]) {
                const auto follow = followOf.find(m_loops[loop].header);
                if (inside[loop] != id && (follow == followOf.end() || follow->second != static_cast<uint32_t>(id)))
                    around.push_back(loop);
            }
        }
    }
    return m_loopsAround[block];
}
int32_t ASTLifter::DefinitionBlock(const LiftedInstruction *definition) {
    if (definition->operation != LiftedOperation::PHI)
        return BlockOf(definition);
    if (m_phiBlocks.empty())
        for (const auto &candidate : m_currentFunction->basicBlocks)
            for (const auto &phi : candidate.phiNodes)
                m_phiBlocks.emplace(&phi, static_cast<int32_t>(candidate.dwBlockId));
    const auto found = m_phiBlocks.find(definition);
    return found == m_phiBlocks.end() ? -1 : found->second;
}
// versions are numbered in dominator-tree order, so the newest older version whose block dominates `here` reaches it:
// a deeper dominator's versions all follow its ancestors', so the first block up the idom chain holding one wins
const LiftedInstruction *ASTLifter::ReachingDefinition(const SSARef &current, int32_t here) {
    const auto version = ReachingVersion(current, here);
    return version ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {current.regIndex}, *version}) : nullptr;
}
std::optional<int32_t> ASTLifter::ReachingVersion(const SSARef &current, int32_t here) {
    if (here < 0 || !BlockDominates(here, here))
        return std::nullopt;
    if (m_idoms.size() != m_currentFunction->basicBlocks.size()) {
        m_idoms.assign(m_currentFunction->basicBlocks.size(), -1);
        for (const auto &[id, info] : *m_dominators)
            if (id >= 0 && static_cast<size_t>(id) < m_idoms.size() && info.idom != id)
                m_idoms[id] = info.idom;
        m_versionsByRegBlock.clear();
        m_emBlockDefines.assign(m_currentFunction->basicBlocks.size(), {});
        for (const auto &[ref, definition] : m_currentFunction->definitionMap)
            if (const int32_t block = definition && ref.version >= 1 ? DefinitionBlock(definition) : -1; block >= 0) {
                m_versionsByRegBlock[(static_cast<uint64_t>(ref.regIndex) << 32) | static_cast<uint32_t>(block)].push_back(ref.version);
                if (static_cast<size_t>(block) < m_emBlockDefines.size())
                    m_emBlockDefines[block].set(ref.regIndex);
            }
        for (auto &[key, versions] : m_versionsByRegBlock)
            std::ranges::sort(versions);
        for (auto &nearest : m_reachNearest)
            nearest.clear();
        m_reachDomOrder.clear();
    }
    const auto size = static_cast<int32_t>(m_idoms.size());
    if (static_cast<size_t>(here) >= m_idoms.size())
        return std::nullopt;
    const auto parentOf = [&](int32_t block) { return m_idoms[block] >= 0 && m_idoms[block] < size ? m_idoms[block] : -1; };
    auto &nearest = m_reachNearest[current.regIndex];
    if (nearest.empty()) {
        if (m_reachDomOrder.empty()) {
            std::vector<std::vector<int32_t>> children(size);
            std::vector<int32_t> pending;
            for (int32_t block = 0; block < size; ++block)
                (parentOf(block) >= 0 ? children[parentOf(block)] : pending).push_back(block);
            m_reachDomOrder.reserve(size);
            while (!pending.empty()) {
                const int32_t block = pending.back();
                pending.pop_back();
                m_reachDomOrder.push_back(block);
                pending.insert(pending.end(), children[block].begin(), children[block].end());
            }
        }
        nearest.assign(size, -1);
        for (const int32_t block : m_reachDomOrder)
            nearest[block] = m_emBlockDefines[block].test(current.regIndex) ? block : parentOf(block) >= 0 ? nearest[parentOf(block)] : -1;
    }
    for (int32_t block = nearest[here]; block >= 0; block = parentOf(block) >= 0 ? nearest[parentOf(block)] : -1) {
        const auto found = m_versionsByRegBlock.find((static_cast<uint64_t>(current.regIndex) << 32) | static_cast<uint32_t>(block));
        if (found == m_versionsByRegBlock.end())
            continue;
        const auto older = std::ranges::lower_bound(found->second, current.version);
        if (older != found->second.begin())
            return *std::prev(older);
    }
    return std::nullopt;
}
// whether a value `reg` holds in `header`, written there ahead of instruction `before`, is read by name from there on: in the test ending
// it or in the arms of that test
bool ASTLifter::NamedInBranch(uint8_t reg, uint32_t header, int32_t before) {
    const auto test = static_cast<int32_t>(header);
    // a step of the test's own expression ends up in it, any other of its block is written ahead of it
    const auto *last = m_currentFunction->basicBlocks[header].lpTail;
    // a field stands in its constructor, where the table is read
    const auto tableReader = [&](const LiftedInstruction &store) -> const LiftedInstruction * {
        const auto &table = StoredTable(store);
        const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(table.value.reg), table.ssaVersion});
        const LiftedInstruction *first = nullptr;
        if (users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (!(IsTableStore(*user) && SameRegisterValue(StoredTable(*user), table)) && !IsFastCall(user->operation) && (!first || user < first))
                    first = user;
        return first;
    };
    // an inlined reader stands where the value it makes is read
    const auto named = [&](const LiftedInstruction *step) {
        for (;;) {
            const bool merge = step->operation == LiftedOperation::PHI;
            const int32_t block = merge ? DefinitionBlock(step) : BlockOf(step);
            if (block != test ? (!merge || m_livePhis.contains(step)) && BlockDominates(test, block)
                              : !merge && (step->instructionIndex >= before || step == last))
                return true;
            if (merge || !(IsTableStore(*step) ? RendersInline(step) : ShouldInline(step)))
                return false;
            // a call's first operand is its callee, not what it gives
            const auto made = m_defsByInstruction.find(step);
            const auto *next = IsTableStore(*step)                                          ? tableReader(*step)
                               : made != m_defsByInstruction.end() && !made->second.empty() ? SoleUser(made->second.front())
                                                                                            : nullptr;
            if (!next || (next->operation != LiftedOperation::PHI && next->instructionIndex <= step->instructionIndex))
                return block == test;
            step = next;
        }
    };
    // steps of the test's own expression can stand in the register over the value the expression names
    for (auto version = ReachingVersion({reg, INT32_MAX}, test); version; version = ReachingVersion({reg, *version}, test)) {
        const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {reg}, *version});
        if (!written)
            return false;
        if (written->operation != LiftedOperation::PHI && written->instructionIndex >= before)
            continue;
        const auto readers = m_currentFunction->users.find({reg, *version});
        // a value a test stands behind was written out ahead of it
        if ((written->operation == LiftedOperation::PHI || DefinitionBlock(written) != test || !ShouldInline(written)) &&
            readers != m_currentFunction->users.end() && std::ranges::any_of(readers->second, named))
            return true;
        if (written->operation == LiftedOperation::PHI || DefinitionBlock(written) != test)
            return false;
    }
    return false;
}
// the value a register enters `join` with was written in an arm of the test ending `header`, and code from the join on reads it
bool ASTLifter::ArmLocalOutlives(uint32_t header, uint32_t join, int32_t reg) {
    const auto at = static_cast<int32_t>(join), test = static_cast<int32_t>(header);
    if (join >= m_currentFunction->basicBlocks.size() || !BlockDominates(test, at))
        return false;
    const auto info = m_dominators->find(at);
    if (info == m_dominators->end() || info->second.idom == test)
        return false;
    const auto version = ReachingVersion({reg, INT32_MAX}, info->second.idom);
    const auto *written = version ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {static_cast<uint8_t>(reg)}, *version}) : nullptr;
    const int32_t home = written ? DefinitionBlock(written) : -1;
    if (home < 0 || home == test || !BlockDominates(test, home))
        return false;
    const auto readers = m_currentFunction->users.find({reg, *version});
    return readers != m_currentFunction->users.end() &&
           std::ranges::any_of(readers->second, [&](const LiftedInstruction *reader) { return BlockDominates(at, DefinitionBlock(reader)); });
}
// whether nothing past `join` reads what the arms of the test in `header` write to `reg`, and no closure shares it
bool ASTLifter::ReadOnlyInArms(uint32_t header, uint32_t join, int32_t reg) {
    constexpr size_t kMostVersions = 64;
    const auto &versions = OlderValuesOf(static_cast<uint8_t>(reg)).versions;
    if (versions.size() > kMostVersions)
        return false;
    const auto within = [&](int32_t block) {
        return BlockDominates(static_cast<int32_t>(header), block) && !BlockDominates(static_cast<int32_t>(join), block);
    };
    return std::ranges::all_of(versions, [&](const int32_t version) {
        const SSARef value{static_cast<uint8_t>(reg), version};
        const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, version});
        const auto readers = m_currentFunction->users.find(value);
        return !written || !within(DefinitionBlock(written)) ||
               (!m_referenceCapturedValues.contains(value) &&
                (readers == m_currentFunction->users.end() || std::ranges::all_of(readers->second, [&](const LiftedInstruction *reader) {
                     return reader->operation == LiftedOperation::PHI ? !m_livePhis.contains(reader) || within(DefinitionBlock(reader))
                                                                      : within(BlockOf(reader));
                 })));
    });
}

bool ASTLifter::BeginsDebugLocal(const LiftedInstruction &inst, int32_t reg) const {
    // what opens in a slot of the operation that takes the value is a parameter of an inlined body
    if (const auto made = m_defsByInstruction.find(&inst); made != m_defsByInstruction.end())
        if (const auto value = std::ranges::find(made->second, reg, &SSARef::regIndex); value != made->second.end())
            if (const auto readers = m_currentFunction->users.find(*value);
                readers != m_currentFunction->users.end() && !readers->second.empty() &&
                std::ranges::all_of(readers->second, [&](const LiftedInstruction *reader) { return FillsFrameOf(*reader, reg); }))
                return false;
    if (m_currentFunction->debugLocalInitializers.contains({inst.instructionIndex, reg}))
        return true;
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    auto next = static_cast<size_t>(inst.instructionIndex) + 1;
    while (next < instructions.size() && instructions[next].operation == LiftedOperation::NOP)
        ++next;
    if (reg < 0 || reg >= 256)
        return false;
    const auto &sameReg = LocalsOf(reg);
    const auto first = std::ranges::upper_bound(sameReg, inst.instructionIndex, {}, &RecordedLocal::start);
    // a move-elided inline parameter aliases a local that stays live across it; the write assigns that local
    return first != sameReg.end() && static_cast<size_t>(first->start) <= next &&
           (first == sameReg.begin() ||
            std::prev(first)->latestEnd <= std::prev(std::ranges::upper_bound(sameReg, static_cast<int32_t>(next), {}, &RecordedLocal::start))->start);
}

// the named locals the debug info keeps in a register, by where they open
const std::vector<ASTLifter::RecordedLocal> &ASTLifter::LocalsOf(int32_t reg) const {
    if (m_localsByRegOf != m_currentFunction) {
        for (auto &list : m_localsByReg)
            list.clear();
        for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
            if (!local.varname.empty())
                m_localsByReg[local.reg].push_back({local.startpc, local.endpc});
        for (auto &list : m_localsByReg) {
            std::ranges::sort(list, {}, &RecordedLocal::start);
            for (size_t at = 1; at < list.size(); ++at)
                list[at].latestEnd = (std::max)(list[at].latestEnd, list[at - 1].latestEnd);
        }
        m_localsByRegOf = m_currentFunction;
    }
    return m_localsByReg[reg];
}

// whether the debug info names a local that keeps what `inst` writes
bool ASTLifter::WritesDebugLocal(const LiftedInstruction *inst) const {
    const auto &function = *m_currentFunction->lpLiftedFunction;
    if (function.lpDeserialized->locvars.empty() || inst->operation == LiftedOperation::PHI || inst->operands[0].type != LiftedOperandType::Register)
        return false;
    const auto &rebuilt = function.recoveredCallAt;
    if (static_cast<size_t>(inst->instructionIndex) < rebuilt.size() && rebuilt[inst->instructionIndex] >= 0)
        return false;
    const auto defs = m_defsByInstruction.find(inst);
    if (defs == m_defsByInstruction.end())
        return false;
    return std::ranges::any_of(defs->second, [&](const SSARef &ref) {
        const auto &locals = LocalsOf(ref.regIndex);
        const auto after = std::ranges::upper_bound(locals, inst->instructionIndex, {}, &RecordedLocal::start);
        return (after != locals.begin() && std::prev(after)->latestEnd > inst->instructionIndex) || BeginsDebugLocal(*inst, ref.regIndex);
    });
}

// where what `reader` reads is evaluated at the latest: its value, or the constructor it fills, can stand in the one place that takes it
int32_t ASTLifter::EvaluatedBy(const LiftedInstruction &reader) const {
    const auto *at = &reader;
    int32_t latest = at->instructionIndex + 1;
    for (int depth = 0; at && depth < 64; ++depth) {
        SSARef made{};
        if (IsTableStore(*at) && StoredTable(*at).type == LiftedOperandType::Register)
            made = {static_cast<uint8_t>(StoredTable(*at).value.reg), StoredTable(*at).ssaVersion};
        else if (const auto defs = m_defsByInstruction.find(at); defs != m_defsByInstruction.end() && defs->second.size() == 1)
            made = defs->second.front();
        else
            break;
        const auto users = m_currentFunction->users.find(made);
        if (users == m_currentFunction->users.end())
            break;
        const LiftedInstruction *taker = nullptr;
        for (const auto *user : users->second) {
            if (IsTableStore(*user) && SameRegisterValue(StoredTable(*user), {LiftedOperandType::Register, {made.regIndex}, made.version})) {
                latest = (std::max)(latest, user->instructionIndex + 1);
                continue;
            }
            if (taker || user->operation == LiftedOperation::PHI)
                return latest;
            taker = user;
        }
        if (!taker || taker->instructionIndex < latest - 1)
            break;
        latest = taker->instructionIndex + 1;
        at = taker;
    }
    return latest;
}

// whether every way from the write `from` to `to` runs past a close of the register's cell in one of their two blocks
bool ASTLifter::ClosedBetween(uint8_t reg, const LiftedInstruction *from, const LiftedInstruction *to) {
    const int32_t there = DefinitionBlock(from), here = BlockOf(to);
    const auto &blocks = m_currentFunction->basicBlocks;
    if (there < 0 || here < 0 || !blocks[here].lpHead || !blocks[there].lpHead)
        return false;
    const auto closed = [&](int32_t since, int32_t until) {
        for (auto close = ClosesFrom(since); close != m_currentFunction->lpLiftedFunction->upvalueCloses.end(); ++close)
            if (close->first >= since && close->first < until && close->second <= reg)
                return true;
            else if (m_closesSorted && close->first >= until)
                break;
        return false;
    };
    const int32_t since = from->operation == LiftedOperation::PHI ? blocks[there].lpHead->instructionIndex : from->instructionIndex;
    return there == here ? closed(since, to->instructionIndex)
                         : closed(since, blocks[there].lpTail->instructionIndex + 1) || closed(blocks[here].lpHead->instructionIndex, to->instructionIndex);
}

// whether the cell an older value of the register shared was closed on the way here, so that the captured value has one of its own
bool ASTLifter::StartsCellAnew(const LiftedInstruction &inst, const SSARef &value) {
    const int32_t here = BlockOf(&inst);
    const auto older = m_referenceCaptureStarts.contains(value) ? ReachingVersion(value, here) : std::nullopt;
    const auto *written = older ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, *older}) : nullptr;
    if (!written || !m_referenceCapturedValues.contains({value.regIndex, *older}))
        return false;
    // the arms of a branch store to what their merge declares
    if (const auto readers = m_currentFunction->users.find(value);
        readers != m_currentFunction->users.end() &&
        std::ranges::any_of(readers->second, [&](const LiftedInstruction *user) { return m_livePhis.contains(user); }))
        return false;
    return ClosedBetween(value.regIndex, written, &inst);
}

// `local x = a or b`, whose range opens behind both values
bool ASTLifter::OpensRecordedMerge(const LiftedInstruction &inst, const SSARef &value) {
    const auto &sameReg = LocalsOf(value.regIndex);
    const auto opened = std::ranges::upper_bound(sameReg, inst.instructionIndex + 1, {}, &RecordedLocal::start);
    if (opened == sameReg.end() || (opened != sameReg.begin() && std::prev(opened)->latestEnd > inst.instructionIndex + 1))
        return false;
    const auto readers = m_currentFunction->users.find(value);
    if (readers == m_currentFunction->users.end() ||
        std::ranges::none_of(readers->second, [&](const LiftedInstruction *reader) { return m_livePhis.contains(reader); }))
        return false;
    const auto &stream = m_currentFunction->lpLiftedFunction->instructions;
    const int32_t at = static_cast<size_t>(opened->start) < stream.size() ? BlockOf(&stream[opened->start]) : -1;
    const auto joined = at < 0 ? std::nullopt : JoinedFrom(value, BlockOf(&inst), inst.instructionIndex);
    if (!joined)
        return false;
    bool merges = false;
    for (const int32_t version : *joined) {
        const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, version});
        if (!written)
            return false;
        if (written->operation == LiftedOperation::PHI)
            merges |= DefinitionBlock(written) == at;
        else if (written->instructionIndex >= opened->start)
            return false;
    }
    return merges;
}

bool ASTLifter::DeclaresLocal(const LiftedInstruction &inst, const LiftedOperand &target) {
    if (m_hoistedRegisters.contains(target.value.reg))
        return false;
    const SSARef value{static_cast<uint8_t>(target.value.reg), target.ssaVersion};
    if (m_declaredAhead.contains(value))
        return false;
    if ((BeginsDebugLocal(inst, target.value.reg) && !JoinsValueFromElsewhere(value, BlockOf(&inst), inst.instructionIndex)) ||
        OpensRecordedMerge(inst, value) || DeclaresLoopLocal(inst, target) || StartsCellAnew(inst, value))
        return true;
    // a closure takes a parameter of an inlined body by value, and that can be a variable other values merge into
    return m_valueCapturedValues.contains(value) && !MergeSpansWrite(value.regIndex, BlockOf(&inst));
}

std::vector<std::pair<int32_t, uint8_t>>::const_iterator ASTLifter::ClosesFrom(int32_t from) const {
    const auto &closes = m_currentFunction->lpLiftedFunction->upvalueCloses;
    if (m_closesCheckedAt != closes.data() || m_closesCheckedSize != closes.size()) {
        m_closesCheckedAt = closes.data();
        m_closesCheckedSize = closes.size();
        m_closesSorted = std::ranges::is_sorted(closes);
    }
    return m_closesSorted ? std::ranges::lower_bound(closes, from, {}, &std::pair<int32_t, uint8_t>::first) : closes.begin();
}

bool ASTLifter::ClosesBeforeReturn(int32_t closeIndex, int32_t captureIndex) const {
    const auto &stream = m_currentFunction->lpLiftedFunction->instructions;
    if (closeIndex < 0 || static_cast<size_t>(closeIndex) >= stream.size())
        return false;
    const int32_t block = BlockOf(&stream[closeIndex]);
    if (block < 0 || m_currentFunction->basicBlocks[block].bTerminator != BlockTerminator::Return)
        return false;
    // a return out of a loop leaves the other iterations' paths running
    const auto &blocks = m_currentFunction->basicBlocks;
    if (std::ranges::any_of(m_loops, [&](const LoopBody &loop) {
            return loop.header < blocks.size() && loop.latch < blocks.size() && blocks[loop.header].lpHead && blocks[loop.latch].lpTail &&
                   blocks[loop.header].lpHead->instructionIndex <= closeIndex && closeIndex <= blocks[loop.latch].lpTail->instructionIndex;
        }))
        return true;
    // only a return the capture reaches, ending the scope the code laid out after it no longer belongs to, ends the cell
    const int32_t from = captureIndex >= 0 ? BlockOf(&stream[captureIndex]) : -1;
    if (from < 0)
        return false;
    // pruned blocks left in the layout are not code the return's scope is followed by
    int32_t after = -1;
    for (const auto *tail = blocks[block].lpTail; tail && static_cast<size_t>(tail->instructionIndex) + 1 < stream.size();) {
        after = BlockOf(&stream[tail->instructionIndex + 1]);
        if (after < 0 || blocks[after].bType != BlockType::Dead || !blocks[after].lpTail)
            break;
        tail = blocks[after].lpTail;
        after = -1;
    }
    // reaching `after` decides it; otherwise whether `block` is reached does
    const bool watched = after >= 0 && after != block;
    if (watched && after == from)
        return true;
    if (m_closesBeforeReturnOf != m_currentFunction) {
        m_closesBeforeReturn.clear();
        m_closesBeforeReturnOf = m_currentFunction;
    }
    const auto key = std::make_pair(block, from);
    if (const auto known = m_closesBeforeReturn.find(key); known != m_closesBeforeReturn.end())
        return known->second;
    const auto remember = [&](bool answer) { return m_closesBeforeReturn.emplace(key, answer).first->second; };
    std::vector<bool> seen(blocks.size(), false);
    std::vector<uint32_t> pending{static_cast<uint32_t>(from)};
    seen[from] = true;
    while (!pending.empty()) {
        const uint32_t current = pending.back();
        pending.pop_back();
        for (const uint32_t next : blocks[current].successors)
            if (next < blocks.size() && !seen[next]) {
                if (watched && static_cast<int32_t>(next) == after)
                    return remember(true);
                seen[next] = true;
                pending.push_back(next);
            }
    }
    return remember(!seen[block]);
}

// where a pass of a loop ending at `last` really ends: a jump back that threading pruned, and the close before it, sit ahead of the exit
int32_t ASTLifter::PrunedJumpBack(int32_t last, int32_t exitHead) const {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    for (int32_t at = (std::min)(exitHead, static_cast<int32_t>(instructions.size())) - 1; at > last; --at)
        if (instructions[static_cast<size_t>(at)].operation == LiftedOperation::JUMP)
            return at;
    return last;
}

int32_t ASTLifter::PassEndOf(uint32_t loopIndex) const {
    const auto &[first, last, exitHead] = LoopSpanOf(loopIndex);
    return last < 0 || exitHead == std::numeric_limits<int32_t>::max() ? last : PrunedJumpBack(last, exitHead);
}

const std::tuple<int32_t, int32_t, int32_t> &ASTLifter::LoopSpanOf(uint32_t loopIndex) const {
    if (m_loopSpansOf != m_currentFunction || m_loopSpans.size() != m_loops.size()) {
        m_loopSpans.assign(m_loops.size(), std::nullopt);
        m_loopSpansOf = m_currentFunction;
    }
    auto &span = m_loopSpans[loopIndex];
    if (!span) {
        const auto &blocks = m_currentFunction->basicBlocks;
        int32_t first = std::numeric_limits<int32_t>::max(), last = -1, exitHead = std::numeric_limits<int32_t>::max();
        for (const uint32_t member : m_loops[loopIndex].members)
            if (member < blocks.size() && blocks[member].lpHead && blocks[member].lpTail) {
                first = std::min(first, blocks[member].lpHead->instructionIndex);
                last = std::max(last, blocks[member].lpTail->instructionIndex);
                for (const uint32_t successor : blocks[member].successors)
                    if (successor < blocks.size() && blocks[successor].lpHead && !std::ranges::contains(m_loopsOfBlock[successor], loopIndex)) {
                        // a block that only jumps back is the end of the pass
                        if (const auto &back = blocks[successor].successors; back.size() == 1 && back[0] == m_loops[loopIndex].header)
                            last = std::max(last, blocks[successor].lpTail->instructionIndex);
                        else
                            exitHead = std::min(exitHead, blocks[successor].lpHead->instructionIndex);
                    }
            }
        span.emplace(first, last, exitHead);
    }
    return *span;
}

bool ASTLifter::DeclaresLoopLocal(const LiftedInstruction &inst, const LiftedOperand &target) {
    if (target.type != LiftedOperandType::Register)
        return false;
    const SSARef ref{static_cast<uint8_t>(target.value.reg), target.ssaVersion};
    if (!m_referenceCaptureStarts.contains(ref))
        return false;
    const int32_t block = BlockOf(&inst);
    if (block < 0 || static_cast<size_t>(block) >= m_loopsOfBlock.size() || m_loopsOfBlock[block].empty())
        return false;
    // a recorded local open in the register takes the store; a `local function` opens on the closure itself
    const bool closure = inst.operation == LiftedOperation::NEWCLOSURE || inst.operation == LiftedOperation::DUPCLOSURE;
    const auto &recorded = LocalsOf(ref.regIndex);
    if (const auto after = std::ranges::upper_bound(recorded, inst.instructionIndex - (closure ? 1 : 0), {}, &RecordedLocal::start);
        after != recorded.begin() && std::prev(after)->latestEnd > inst.instructionIndex)
        return false;

    // The innermost loop holding the definition decides what "after the loop" means.
    const auto &blocks = m_currentFunction->basicBlocks;
    std::optional<std::pair<int32_t, int32_t>> loop;
    uint32_t loopId = 0;
    size_t innermost = std::numeric_limits<size_t>::max();
    for (const uint32_t loopIndex : m_loopsOfBlock[block]) {
        if (loopIndex >= m_loops.size() || m_loops[loopIndex].members.size() >= innermost)
            continue;
        const int32_t first = std::get<0>(LoopSpanOf(loopIndex)), last = PassEndOf(loopIndex);
        if (last < 0)
            continue;
        innermost = m_loops[loopIndex].members.size();
        loop.emplace(first, last);
        loopId = loopIndex;
    }
    if (!loop)
        return false;

    // CLOSEUPVALS is the compiler saying the captured cell's lifetime ends here. Closing it at the
    // end of an iteration means the local is created fresh each time round, whatever register value a
    // header merge carries past that close; a cell that survives the back edge is closed after the loop
    // and needs an enclosing declaration instead.
    const auto users = m_currentFunction->users.find(ref);
    int32_t closeIndex = std::numeric_limits<int32_t>::max();
    for (auto close = ClosesFrom(inst.instructionIndex + 1); close != m_currentFunction->lpLiftedFunction->upvalueCloses.end(); ++close) {
        const auto &[index, lowest] = *close;
        if (index > loop->second && m_closesSorted)
            break;
        if (index > inst.instructionIndex && lowest <= target.value.reg && ClosesInPass(index, loopId)) {
            closeIndex = index;
            break;
        }
    }
    if (closeIndex > loop->second)
        return false;
    // a value the header merges back in for the next lap outlives the iteration, whatever closes the cell
    if (const uint32_t header = m_loops[loopId].header; header < blocks.size())
        for (const auto &phi : blocks[header].phiNodes)
            if (phi.operands[0].value.reg == target.value.reg && m_livePhis.contains(&phi))
                return false;
    // paths that skip this store bring the value from ahead of it to a merge the store reaches too: one variable
    std::vector<SSARef> merged{ref};
    for (size_t at = 0; at < merged.size() && merged.size() < 256; ++at)
        if (const auto readers = m_currentFunction->users.find(merged[at]); readers != m_currentFunction->users.end())
            for (const auto *phi : readers->second) {
                if (phi->operation != LiftedOperation::PHI || !m_livePhis.contains(phi))
                    continue;
                for (const auto &input : phi->operands | std::views::drop(1))
                    if (const auto *older = m_currentFunction->GetDefinition(input); older && older != &inst)
                        if (const int32_t there = DefinitionBlock(older);
                            there == block ? older->instructionIndex < inst.instructionIndex : BlockDominates(there, block))
                            return false;
                if (const SSARef into{ref.regIndex, phi->operands[0].ssaVersion}; !std::ranges::contains(merged, into))
                    merged.push_back(into);
            }

    // A read past the back edge outlives one iteration's binding, so it still needs an enclosing
    // declaration; the hoister supplies that one.
    if (users == m_currentFunction->users.end())
        return false;
    for (const auto *user : users->second) {
        if (user->operation == LiftedOperation::CAPTURE || user->operation == LiftedOperation::PHI)
            continue;
        if (user->instructionIndex < loop->first || user->instructionIndex > loop->second) {
            ExplainKeep(&inst, "a by-reference captured value is read after its loop", user, nullptr);
            return false;
        }
    }
    return true;
}

// whether every other value of the captured cell comes after this one, within its scope: writing it declares the variable
bool ASTLifter::OpensCell(const LiftedInstruction &inst) {
    const SSARef value{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};
    const int32_t here = BlockOf(&inst);
    const auto cell = m_cellOf.find(value);
    return here >= 0 && cell != m_cellOf.end() && !WritesOuterCell(value, here) && std::ranges::all_of(m_capturedCells[cell->second], [&](const SSARef &other) {
               const auto *write = m_currentFunction->GetDefinition({LiftedOperandType::Register, {other.regIndex}, other.version});
               return write == &inst || (write && write->operation != LiftedOperation::PHI && write->instructionIndex > inst.instructionIndex &&
                                         BlockDominates(here, DefinitionBlock(write)));
           });
}

// A later write to a captured variable whose declaration was never emitted (a multret-empty
// value leaves no defining instruction) assigns the binding the hoister will declare for the
// capture. Declaring here would shadow it per scope (a loop body re-runs the declaration) and
// detach the capture and later reads from the value. Gated past the first-definition window so
// an initial store still declares.
bool ASTLifter::AssignsCapturedOrphan(const LiftedInstruction &inst) {
    // Versions 0-1 cover parameters and the initial definition; anything past that is a later write.
    constexpr int kFirstDefinitionVersionMax = 1;
    if (inst.operands.empty() || inst.operands[0].type != LiftedOperandType::Register || inst.operands[0].ssaVersion <= kFirstDefinitionVersionMax)
        return false;
    if (!m_capturedVariables) {
        m_capturedVariables.emplace();
        for (const auto *values : {&m_referenceCapturedValues, &m_valueCapturedValues})
            for (const SSARef &value : *values)
                m_capturedVariables->insert(VariableOf(value));
    }
    return m_capturedVariables->contains(VariableOf({inst.operands[0].value.reg, inst.operands[0].ssaVersion})) && !OpensCell(inst);
}

// Does `load` read the location `store` writes?
static bool LoadsStoreTarget(const LiftedInstruction &load, const LiftedInstruction &store) {
    if (load.operands.size() < 2)
        return false;
    switch (store.operation) {
    case LiftedOperation::SETTABLEKS:
        return load.operation == LiftedOperation::GETTABLEKS && load.operands.size() > 2 && SameRegisterValue(load.operands[1], store.operands[1]) &&
               load.operands[2].value.imm.k == store.operands[2].value.imm.k;
    case LiftedOperation::SETTABLEN:
        return load.operation == LiftedOperation::GETTABLEN && load.operands.size() > 2 && SameRegisterValue(load.operands[1], store.operands[1]) &&
               load.operands[2].value.imm.n == store.operands[2].value.imm.n;
    case LiftedOperation::SETTABLE:
        return load.operation == LiftedOperation::GETTABLE && load.operands.size() > 2 && SameRegisterValue(load.operands[1], store.operands[1]) &&
               SameRegisterValue(load.operands[2], store.operands[2]);
    case LiftedOperation::SETUPVAL:
        return load.operation == LiftedOperation::GETUPVAL && load.operands[1].value.imm.n == store.operands[1].value.imm.n;
    case LiftedOperation::SETGLOBAL:
        return load.operation == LiftedOperation::GETGLOBAL && load.operands[1].value.imm.k == store.operands[1].value.imm.k;
    default:
        return false;
    }
}

// Luau compiles `target op= rhs` as `load R; op R, R, rhs; store R`; the plain `target = target op rhs` loads into another register.
// `..=` compiles like the plain form, which would evaluate a table or key that is no local twice.
// `a.x, b.y = f(), g()` computes every value into a fresh register, in order, before the first store
void ASTLifter::CollectListStores() {
    m_listStores.clear();
    if (m_registersShuffled)
        return;
    const auto &function = *m_currentFunction->lpLiftedFunction;
    const auto &instructions = function.instructions;
    const auto stores = [](const LiftedInstruction &inst) {
        return (inst.operation == LiftedOperation::SETUPVAL || inst.operation == LiftedOperation::SETGLOBAL ||
                (IsTableStore(inst) && inst.operation != LiftedOperation::SETLIST)) &&
               !inst.operands.empty() && inst.operands[0].type == LiftedOperandType::Register;
    };
    const auto lineOf = [&](const LiftedInstruction &inst) { return function.lpDeserialized->LineAt(inst.instructionIndex).value_or(-1); };
    for (size_t at = 0; at < instructions.size(); ++at) {
        if (!stores(instructions[at]))
            continue;
        std::vector<const LiftedInstruction *> run;
        size_t end = at;
        for (; end < instructions.size() && BlockOf(&instructions[end]) == BlockOf(&instructions[at]); ++end)
            if (stores(instructions[end]))
                run.push_back(&instructions[end]);
            else if (instructions[end].operation != LiftedOperation::NOP)
                break;
        at = end - 1;
        // where the operand of a store with a register of its own was made; -1 for any other
        const auto madeAt = [&](const LiftedInstruction &store, const size_t operand = 0) {
            if (store.operands.size() <= operand || store.operands[operand].type != LiftedOperandType::Register)
                return -1;
            const auto &value = store.operands[operand];
            const auto *made = m_currentFunction->GetDefinition(value);
            if (made && made->operation == LiftedOperation::PHI) {
                // a choice is made ahead of where its arms meet
                const int32_t merge = DefinitionBlock(made);
                const auto *head = merge >= 0 ? m_currentFunction->basicBlocks[merge].lpHead : nullptr;
                const bool temporary = std::all_of(made->operands.begin() + 1, made->operands.end(), [&](const LiftedOperand &input) {
                    const auto *arm = m_currentFunction->GetDefinition(input);
                    return arm && arm->operation != LiftedOperation::PHI && !BeginsDebugLocal(*arm, value.value.reg) &&
                           (lineOf(*arm) < 0 || lineOf(*arm) >= lineOf(store));
                });
                return head && temporary && head->instructionIndex <= store.instructionIndex &&
                               SoleUser(SSARef{static_cast<uint8_t>(value.value.reg), value.ssaVersion}) == &store
                           ? head->instructionIndex - 1
                           : -1;
            }
            return made && made->operation != LiftedOperation::MOVE && made->operation != LiftedOperation::NEWCLOSURE &&
                           made->operation != LiftedOperation::DUPCLOSURE && made->instructionIndex < store.instructionIndex &&
                           !BeginsDebugLocal(*made, value.value.reg) && (lineOf(*made) < 0 || lineOf(*made) >= lineOf(store)) &&
                           SoleUser(SSARef{static_cast<uint8_t>(value.value.reg), value.ssaVersion}) == &store
                       ? made->instructionIndex
                       : -1;
        };
        std::vector<int32_t> valueMade;
        for (const auto *store : run)
            valueMade.push_back(madeAt(*store));
        // the next store with a value of its own, from each on
        std::vector<size_t> nextOwn(run.size() + 1, run.size());
        for (size_t index = run.size(); index-- > 0;)
            nextOwn[index] = valueMade[index] >= 0 ? index : nextOwn[index + 1];
        // no list outgrows the registers of a function
        constexpr size_t kLongest = 255;
        for (size_t first = 0; first + 1 < run.size();) {
            // stores of values made after the one before was stored stand alone
            size_t last = first, owned = 0;
            int32_t opened = -1, previous = -1, reg = -1;
            for (size_t next = nextOwn[first]; next < (std::min)(run.size(), first + kLongest); next = nextOwn[next + 1]) {
                const int32_t made = valueMade[next];
                if (made >= run[first]->instructionIndex || made < previous || run[next]->operands[0].value.reg <= reg ||
                    lineOf(*run[next]) != lineOf(*run[first]))
                    break;
                opened = opened < 0 ? made : opened;
                previous = made;
                reg = run[next]->operands[0].value.reg;
                last = next;
                ++owned;
            }
            bool list = owned > 1;
            const bool byLine = !list;
            // stores of what locals hold, on one line and each to a name of its own; an unrolled loop repeats a name, or counts keys and
            // stores one value to each
            const auto named = [&](const LiftedInstruction &store) { return lineOf(store) >= 0 && lineOf(store) == lineOf(*run[first]); };
            const auto keyed = [](const LiftedInstruction &store) {
                return store.operation == LiftedOperation::SETTABLE || store.operation == LiftedOperation::SETTABLEN;
            };
            const auto same = [](const auto &x, const auto &y) { return x.type == y.type && x.ssaVersion == y.ssaVersion && x.Payload() == y.Payload(); };
            const auto repeats = [&](const LiftedInstruction &a, const LiftedInstruction &b) {
                return (a.operation == b.operation && std::ranges::equal(a.operands | std::views::drop(1), b.operands | std::views::drop(1), same)) ||
                       ((keyed(a) || keyed(b)) && same(a.operands[0], b.operands[0]));
            };
            if (!list && named(*run[first])) {
                last = first;
                while (last + 1 < (std::min)(run.size(), first + kLongest) && named(*run[last + 1]) && valueMade[last + 1] < run[first]->instructionIndex &&
                       std::none_of(
                           run.begin() + static_cast<std::ptrdiff_t>(first), run.begin() + static_cast<std::ptrdiff_t>(last + 1),
                           [&](const auto *store) { return repeats(*store, *run[last + 1]); }
                       ))
                    ++last;
                list = last > first;
            }
            if (!list) {
                ++first;
                continue;
            }
            // a local stored last could be a statement of its own, but not on the same line
            const int32_t line = lineOf(*run[first]);
            while (last + 1 < (std::min)(run.size(), first + kLongest) && line >= 0 && lineOf(*run[last + 1]) == line && valueMade[last + 1] < 0)
                ++last;
            for (size_t index = first; index <= last; ++index) {
                const auto &store = *run[index];
                const auto prefix = [&](const size_t operand) {
                    const int32_t made = IsTableStore(store) ? madeAt(store, operand) : -1;
                    return made >= 0 && made < (opened < 0 ? run[first]->instructionIndex : opened);
                };
                auto &entry = m_listStores[store.instructionIndex];
                entry = {
                    run[first]->instructionIndex, static_cast<uint16_t>(index - first), static_cast<uint16_t>(last - first + 1), false, false, false, byLine
                };
                entry.ownValue = valueMade[index] >= 0;
                entry.ownTable = prefix(1);
                entry.ownKey = prefix(2);
            }
            first = last + 1;
        }
    }
}

void ASTLifter::CollectCompoundAssignments() {
    m_compoundAssignments.clear();
    m_compoundInlined.clear();
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto refOf = [](const LiftedOperand &operand) { return SSARef{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}; };
    for (const auto &store : instructions) {
        Fission::CheckDecompileDeadline();
        const size_t targetOperands = store.operation == LiftedOperation::SETTABLE ? 3 : 2;
        if (store.operands.size() < targetOperands || store.operands[0].type != LiftedOperandType::Register || m_listStores.contains(store.instructionIndex))
            continue;
        const auto *op = m_currentFunction->GetDefinition(store.operands[0]);
        const bool joins = op && op->operation == LiftedOperation::CONCAT;
        const char *symbol = joins ? ".." : op ? BinaryOperatorSymbol(op->operation) : nullptr;
        if (!symbol || std::string_view(symbol) == "and" || std::string_view(symbol) == "or" || op->operands.size() < 3 ||
            op->operands[1].type != LiftedOperandType::Register || (!joins && op->operands[1].value.reg != op->operands[0].value.reg))
            continue;
        const auto *load = m_currentFunction->GetDefinition(op->operands[1]);
        if (!load || load->operands[0].value.reg != op->operands[1].value.reg || !LoadsStoreTarget(*load, store))
            continue;
        const int32_t reg = op->operands[0].value.reg;
        if (!m_currentFunction->IsSingleUse(load->operands[0]) || SoleUser(refOf(load->operands[0])) != op ||
            !m_currentFunction->IsSingleUse(op->operands[0]) || SoleUser(refOf(op->operands[0])) != &store || BlockOf(load) != BlockOf(&store) ||
            BeginsDebugLocal(*load, reg) || BeginsDebugLocal(*op, reg))
            continue;
        auto &compound = m_compoundAssignments[&store];
        compound.operation = op;
        compound.inlined = {load, op};

        // a temporary table or key read only by the pair renders once in the target
        std::vector<const LiftedInstruction *> temporaries;
        for (size_t i = 1; i < targetOperands; ++i) {
            if (store.operands[i].type != LiftedOperandType::Register)
                continue;
            const auto *definition = m_currentFunction->GetDefinition(store.operands[i]);
            const auto users = m_currentFunction->users.find(refOf(store.operands[i]));
            if (!definition || definition->operation == LiftedOperation::PHI || users == m_currentFunction->users.end() || users->second.size() != 2 ||
                !std::ranges::contains(users->second, load) || !std::ranges::contains(users->second, &store) || BlockOf(definition) != BlockOf(load) ||
                BeginsDebugLocal(*definition, store.operands[i].value.reg))
                continue;
            if (const auto defs = m_defsByInstruction.find(definition); defs == m_defsByInstruction.end() || defs->second.size() != 1)
                continue;
            temporaries.push_back(definition);
        }
        // whether all an instruction makes goes into a temporary after it: `t[k(1)]` evaluates `k(1)` past `t`
        const auto feedsTemporary = [&](const LiftedInstruction &instruction) {
            const auto made = m_defsByInstruction.find(&instruction);
            return IsFastCall(instruction.operation) ||
                   (made != m_defsByInstruction.end() && !made->second.empty() && std::ranges::all_of(made->second, [&](const SSARef &value) {
                        const auto readers = m_currentFunction->users.find(value);
                        return readers != m_currentFunction->users.end() && !readers->second.empty() &&
                               std::ranges::all_of(readers->second, [&](const auto *reader) {
                                   return reader->operation != LiftedOperation::PHI && reader->instructionIndex > instruction.instructionIndex &&
                                          reader->instructionIndex < load->instructionIndex;
                               });
                    }));
        };
        const auto contiguous = [&](const LiftedInstruction *temporary) {
            for (auto k = static_cast<size_t>(temporary->instructionIndex) + 1; k < static_cast<size_t>(load->instructionIndex); ++k)
                if (instructions[k].operation != LiftedOperation::NOP && !std::ranges::contains(temporaries, &instructions[k]) &&
                    !feedsTemporary(instructions[k]))
                    return false;
            return true;
        };
        for (const auto *temporary : temporaries)
            if (contiguous(temporary) && !ReadLater(temporary->instructionIndex, store))
                compound.inlined.push_back(temporary);
        if (joins && compound.inlined.size() == 2) {
            m_compoundAssignments.erase(&store);
            continue;
        }
        m_compoundInlined.insert(compound.inlined.begin(), compound.inlined.end());
    }
}

void ASTLifter::KeepOrderedCompoundAssignments() {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    for (bool dropped = true; dropped;) {
        Fission::CheckDecompileDeadline();
        dropped = false;
        m_shouldInlineMemo.clear();
        m_valueReads.clear();
        m_inlineBinaryDepth.clear();
        m_olderLocals.clear();
        for (auto it = m_compoundAssignments.begin(); it != m_compoundAssignments.end(); ++it) {
            const auto *store = it->first, *op = it->second.operation, *load = it->second.inlined.front();
            const SSARef loaded{static_cast<uint8_t>(load->operands[0].value.reg), load->operands[0].ssaVersion};
            bool ordered = true;
            for (auto k = static_cast<size_t>(load->instructionIndex) + 1; ordered && k < static_cast<size_t>(store->instructionIndex); ++k)
                ordered = &instructions[k] == op || instructions[k].operation == LiftedOperation::NOP || IsFastCall(instructions[k].operation) ||
                          (k < static_cast<size_t>(op->instructionIndex) && RendersAfter(instructions[k], loaded, op));
            // what runs between the target's temporaries must render inside the later one
            const auto out = std::find_if(it->second.inlined.begin() + 2, it->second.inlined.end(), [&](const LiftedInstruction *temporary) {
                for (auto k = static_cast<size_t>(temporary->instructionIndex) + 1; k < static_cast<size_t>(load->instructionIndex); ++k)
                    if (instructions[k].operation != LiftedOperation::NOP && !IsFastCall(instructions[k].operation) &&
                        std::none_of(it->second.inlined.begin() + 2, it->second.inlined.end(), [&](const LiftedInstruction *later) {
                            return later == &instructions[k] ||
                                   (later->instructionIndex > instructions[k].instructionIndex && InlinedChainInto(instructions[k], later, 64));
                        }))
                        return true;
                return false;
            });
            if (ordered && out == it->second.inlined.end())
                continue;
            if (ordered && (op->operation != LiftedOperation::CONCAT || it->second.inlined.size() > 3)) {
                m_compoundInlined.erase(*out);
                it->second.inlined.erase(out);
                dropped = true;
                break;
            }
            for (const auto *member : it->second.inlined)
                m_compoundInlined.erase(member);
            m_compoundAssignments.erase(it);
            dropped = true;
            break;
        }
    }
    // the right-hand side renders inside the statement too, even where a block forces its definitions out
    for (const auto &entry : m_compoundAssignments)
        for (auto k = static_cast<size_t>(entry.second.inlined.front()->instructionIndex) + 1;
             k < static_cast<size_t>(entry.second.operation->instructionIndex); ++k)
            if (instructions[k].operation != LiftedOperation::NOP)
                m_compoundInlined.insert(&instructions[k]);
    m_shouldInlineMemo.clear();
    m_revisedDecisions = 0;
    m_valueReads.clear();
    m_inlineBinaryDepth.clear();
    m_olderLocals.clear();
    m_tableHolesOf = nullptr;
    m_closesBeforeReturnOf = nullptr;
    m_loopSpansOf = nullptr;
    m_localsByRegOf = nullptr;
    m_phiMergeBlocksOf = nullptr;
    m_phiIndexOf = nullptr;
    m_valueReadersOf = nullptr;
}

namespace {
    // A decision can consult many other decisions before it finishes (a table plan folds every store, an
    // effect scan inspects every instruction up to the use). Reporting the whole set lets the worklist
    // resolve it in one pass; retrying after each single query would rescan the same prefix once per
    // dependency and turn a linear lift into a quadratic one.
    struct InlineDependencyBatch final {
        std::vector<const LiftedInstruction *> instructions;
    };
    // nested worklists resolve a dependency in place; a throw costs far more than a native frame
    constexpr uint32_t kInlineResolveNesting = 24;
} // namespace

// The analysis a decision reads is fixed for the whole function lift, so answers are memoized.
bool ASTLifter::ShouldInline(const LiftedInstruction *inst) {
    if (const auto it = m_shouldInlineMemo.find(inst); it != m_shouldInlineMemo.end())
        return it->second;

    if (m_inlineResolveDepth > 0) {
        // a query that closes a cycle stays conservative, exactly like the old active-set guard; it is
        // not memoized so the node still receives its final answer after its inputs settle
        if (m_shouldInlineActive.contains(inst)) {
            TakeForKept(inst);
            return false;
        }
        if (m_inlineResolveDepth >= kInlineResolveNesting)
            throw InlineDependencyBatch{{inst}};
    }

    const LiftedInstruction *const pending[] = {inst};
    ResolveInlineWorklist(pending);
    const auto resolved = m_shouldInlineMemo.find(inst);
    return resolved != m_shouldInlineMemo.end() ? resolved->second : false;
}

void ASTLifter::TakeForKept(const LiftedInstruction *inst) {
    const auto found = std::ranges::find(m_openDecisions | std::views::reverse, inst, &OpenDecision::instruction);
    if (found == std::ranges::rend(m_openDecisions))
        return;
    found->takenForKept = true;
    const auto at = static_cast<size_t>(&*found - m_openDecisions.data());
    for (size_t inner = at + 1; inner < m_openDecisions.size(); ++inner)
        m_openDecisions[inner].rests = (std::min)(m_openDecisions[inner].rests, at);
}

// whether every decision made since `from` on a value taken for kept comes out the same now that the value is known to be inlined
bool ASTLifter::TentativeDecisionsHold(size_t from) {
    const std::vector<const LiftedInstruction *> made(m_tentativeDecisions.begin() + static_cast<std::ptrdiff_t>(from), m_tentativeDecisions.end());
    std::vector<std::pair<bool, uint8_t>> were;
    for (const auto *inst : made)
        were.emplace_back(m_shouldInlineMemo[inst], m_inlineBinaryDepth[inst]);
    bool holds = true;
    try {
        for (size_t i = 0; i < made.size() && holds; ++i) {
            m_shouldInlineMemo.erase(made[i]);
            holds = ShouldInline(made[i]) == were[i].first;
        }
    } catch (const InlineDependencyBatch &) {
        holds = false;
    }
    m_tentativeDecisions.resize(from);
    m_tentativeDecisions.insert(m_tentativeDecisions.end(), made.begin(), made.end());
    for (size_t i = 0; i < made.size() && !holds; ++i) {
        m_shouldInlineMemo[made[i]] = were[i].first;
        m_inlineBinaryDepth[made[i]] = were[i].second;
    }
    return holds;
}

// Whether `inst` is inlined still once everything decided since `from` on it being kept is decided anew on it being inlined. Leaves all
// of them as they come out then, or as they were.
bool ASTLifter::SettlesInlined(const LiftedInstruction *inst, size_t from) {
    constexpr size_t kMostRevised = 4096;
    const std::vector<const LiftedInstruction *> made(m_tentativeDecisions.begin() + static_cast<std::ptrdiff_t>(from), m_tentativeDecisions.end());
    if ((m_revisedDecisions += made.size() + 1) > kMostRevised)
        return false;
    std::vector<std::pair<bool, uint8_t>> were;
    for (const auto *decided : made) {
        were.emplace_back(m_shouldInlineMemo[decided], m_inlineBinaryDepth[decided]);
        m_shouldInlineMemo.erase(decided);
    }
    std::vector<const LiftedInstruction *> log;
    auto *const outer = std::exchange(m_decisionLog, &log);
    bool settles = false;
    try {
        for (const auto *decided : made)
            ShouldInline(decided);
        settles = ShouldInlineImpl(inst);
    } catch (const InlineDependencyBatch &) {
    }
    m_decisionLog = outer;
    m_tentativeDecisions.resize(from);
    if (settles) {
        m_tentativeDecisions.insert(m_tentativeDecisions.end(), log.begin(), log.end());
        if (outer)
            outer->insert(outer->end(), log.begin(), log.end());
        return true;
    }
    for (const auto *decided : log)
        m_shouldInlineMemo.erase(decided);
    m_tentativeDecisions.insert(m_tentativeDecisions.end(), made.begin(), made.end());
    for (size_t i = 0; i < made.size(); ++i) {
        m_shouldInlineMemo[made[i]] = were[i].first;
        m_inlineBinaryDepth[made[i]] = were[i].second;
    }
    return false;
}

// Resolve several decisions together. A helper that will inspect a range of instructions calls this
// once before its scan; the current frame is suspended as a whole instead of once per instruction.
void ASTLifter::ResolveInlineBatch(const std::vector<const LiftedInstruction *> &instructions) {
    std::vector<const LiftedInstruction *> missing;
    missing.reserve(instructions.size());
    for (const auto *inst : instructions)
        if (!m_shouldInlineMemo.contains(inst) && !m_shouldInlineActive.contains(inst))
            missing.push_back(inst);
    if (missing.empty())
        return;
    if (m_inlineResolveDepth >= kInlineResolveNesting)
        throw InlineDependencyBatch{std::move(missing)};
    ResolveInlineWorklist(missing);
}

void ASTLifter::ResolveInlineWorklist(std::span<const LiftedInstruction *const> pending) {
    struct ResolvingGuard {
        uint32_t &depth;
        ~ResolvingGuard() { --depth; }
    } resolvingGuard{m_inlineResolveDepth};
    ++m_inlineResolveDepth;
    const size_t openBefore = m_openDecisions.size(), tentativeBefore = m_tentativeDecisions.size();

    struct Frame {
        const LiftedInstruction *instruction;
        bool started = false;
    };
    boost::container::small_vector<Frame, 16> worklist;
    worklist.reserve(pending.size());
    for (const auto *inst : pending)
        worklist.push_back({inst, false});
    try {
        while (!worklist.empty()) {
            Frame &frame = worklist.back();
            const LiftedInstruction *current = frame.instruction;
            if (m_shouldInlineMemo.contains(current)) {
                worklist.pop_back();
                continue;
            }
            if (!frame.started) {
                if (m_shouldInlineActive.contains(current)) {
                    // a duplicate of a node already being evaluated lower in the worklist
                    worklist.pop_back();
                    continue;
                }
                m_shouldInlineActive.insert(current);
                m_openDecisions.push_back({current, m_openDecisions.size(), m_tentativeDecisions.size()});
                frame.started = true;
            }

            try {
                bool r = ShouldInlineImpl(current);

                uint8_t binaryDepth = 0;
                if (r && !m_compoundInlined.contains(current) && BinaryOperatorSymbol(current->operation) && current->operands.size() > 1) {
                    binaryDepth = 1;
                    if (current->operands[1].type == LiftedOperandType::Register) {
                        const auto *input = m_currentFunction->GetDefinition(current->operands[1]);
                        if (input && input->instructionIndex < current->instructionIndex && BinaryOperatorSymbol(input->operation)) {
                            const auto prior = m_inlineBinaryDepth.find(input);
                            if (prior == m_inlineBinaryDepth.end()) {
                                // a batch can resolve the outer operation before its inner operand. Resolve the
                                // input first instead of memoizing a depth that its answer could still change;
                                // an active input is a cycle and keeps the conservative result.
                                if (!m_shouldInlineActive.contains(input) && !m_shouldInlineMemo.contains(input)) {
                                    worklist.push_back({input, false});
                                    continue;
                                }
                                r = false;
                            } else {
                                binaryDepth += prior->second;
                            }
                        }
                    }
                    if (binaryDepth >= 128)
                        r = false;
                }

                m_shouldInlineActive.erase(current);
                const OpenDecision made = m_openDecisions.back();
                m_openDecisions.pop_back();
                m_shouldInlineMemo[current] = r;
                m_inlineBinaryDepth[current] = r ? binaryDepth : 0;
                if (m_decisionLog)
                    m_decisionLog->push_back(current);
                if (r && made.takenForKept && !TentativeDecisionsHold(made.tentativeFrom) && !SettlesInlined(current, made.tentativeFrom)) {
                    m_shouldInlineMemo[current] = false;
                    m_inlineBinaryDepth[current] = 0;
                }
                if (made.rests < m_openDecisions.size()) {
                    m_openDecisions.back().rests = (std::min)(m_openDecisions.back().rests, made.rests);
                    m_tentativeDecisions.push_back(current);
                } else {
                    m_tentativeDecisions.resize(made.tentativeFrom);
                }
                worklist.pop_back();
            } catch (const InlineDependencyBatch &batch) {
                // the frame stays active and is retried once its dependencies have answers
                for (const auto *dependency : batch.instructions)
                    worklist.push_back({dependency, false});
            }
        }
    } catch (...) {
        for (const auto &frame : worklist)
            if (frame.started)
                m_shouldInlineActive.erase(frame.instruction);
        m_openDecisions.resize(openBefore);
        m_tentativeDecisions.resize(tentativeBefore);
        throw;
    }
}

bool ASTLifter::ShouldInlineImpl(const LiftedInstruction *inst) {
    if (!inst || inst->operands.size() < 1)
        return false;
    // no variable holds an open list of values
    if ((inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) && inst->operands.size() > 2 &&
        inst->operands[2].value.imm.n == 0)
        return true;
    // a split binding is read where its definition does not dominate; only a declared local or a constant reaches there
    if (inst->operands[0].type == LiftedOperandType::Register && m_splitBindings.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion}) &&
        m_currentFunction->GetDefinition(inst->operands[0]) == inst)
        return inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 && inst->operands[1].type != LiftedOperandType::Register;
    if (inst->operation == LiftedOperation::GETVARARGS && inst->operands.size() > 1 && inst->operands[1].value.imm.n > 2)
        return false;
    // an expression adjusts a call to one result; keeping more means the source bound them all
    if ((inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) && inst->operands.size() > 2 && inst->operands[2].value.imm.n > 2)
        return false;
    // the compiler copies a value out of a register only when that register is a local: `local x = ...; f(x)`.
    // Likewise a temporary sits at or above its consumer's target, so one read from below it is a local.
    // A constant is loaded straight where it is used, so a copied one was a local too (`local s = ""; s ..= x`).
    const auto &rebuiltCalls = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    const bool copiedConstant = inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 &&
                                inst->operands[1].type != LiftedOperandType::Register && inst->operands[1].type != LiftedOperandType::ImmediateNil;
    if ((inst->operation == LiftedOperation::GETVARARGS || copiedConstant) && inst->operands[0].type == LiftedOperandType::Register &&
        !(copiedConstant && m_registersShuffled))
        if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
            user && (user->instructionIndex < 0 || static_cast<size_t>(user->instructionIndex) >= rebuiltCalls.size() || rebuiltCalls[user->instructionIndex] < 0) &&
            (user->operation == LiftedOperation::MOVE ||
                     (!user->operands.empty() && user->operands[0].type == LiftedOperandType::Register &&
                      SSABuilder::GetRegisterAccess(*user, 0) == AccessType::Write && user->operands[0].value.reg > inst->operands[0].value.reg))) {
            if (copiedConstant)
                m_heldRegisterDefs.insert(inst);
            return false;
        }
    if (m_compoundInlined.contains(inst) || m_loopBoundInlined.contains(inst))
        return true;
    // `return 2` loads the constant last of all: one loaded ahead of other work was given to a variable
    if (copiedConstant && !m_registersShuffled && inst->operands[0].type == LiftedOperandType::Register)
        if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
            user && user->operation == LiftedOperation::RETURN && user->operands.size() > 1 && user->operands[1].value.imm.n == 2 &&
            user->instructionIndex > inst->instructionIndex) {
            const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
            if (std::any_of(
                    instructions.begin() + inst->instructionIndex + 1, instructions.begin() + user->instructionIndex,
                    [](const LiftedInstruction &between) { return between.operation != LiftedOperation::NOP; }
                )) {
                m_heldRegisterDefs.insert(inst);
                return false;
            }
        }
    if (MustMaterialize(inst))
        return false;
    if (const auto constructor = InlinesConstructor(inst))
        return *constructor;
    switch (inst->operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
    case LiftedOperation::NAMECALL:
        return InlinesCall(inst);
    case LiftedOperation::MOVE:
        return InlinesCopy(inst);
    default:
        return InlinesValue(inst);
    }
}

bool ASTLifter::SingleUse(const LiftedInstruction *inst) const {
    if (inst->operands[0].type != LiftedOperandType::Register)
        return false;
    const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
    if ((!m_registersShuffled && m_currentFunction->IsSingleUse(inst->operands[0])) || (user && user->operation == LiftedOperation::SETLIST))
        return true;
    // a merge nothing reads is allocator bookkeeping, not a consumer
    const auto users = m_currentFunction->users.find({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
    if (users == m_currentFunction->users.end() || users->second.empty())
        return false;
    if (m_registersShuffled) {
        const LiftedInstruction *only = nullptr;
        bool multiple = false;
        for (const auto *candidate : users->second) {
            if (!candidate || (candidate->operation == LiftedOperation::PHI && !m_livePhis.contains(candidate)))
                continue;
            if (!only)
                only = candidate;
            else if (only != candidate)
                multiple = true;
        }
        if (only && !multiple)
            return true;
    }
    // a for-in header value is read by its prep; the latch only reuses the prep's register
    const LiftedInstruction *prep = nullptr, *latch = nullptr;
    for (const auto *candidate : users->second) {
        if (!candidate || (m_registersShuffled && candidate->operation == LiftedOperation::PHI && !m_livePhis.contains(candidate)))
            continue;
        auto &slot = candidate->operation == LiftedOperation::FORGLOOP ? latch
                     : candidate->operation == LiftedOperation::FORGPREP || candidate->operation == LiftedOperation::FORGPREP_NEXT ||
                             candidate->operation == LiftedOperation::FORGPREP_INEXT
                         ? prep
                         : latch;
        if ((candidate->operation != LiftedOperation::FORGLOOP && &slot == &latch) || (slot && slot != candidate))
            return false;
        slot = candidate;
    }
    return prep && latch && prep->operands[0].value.reg == latch->operands[0].value.reg;
}

bool ASTLifter::UnreadNilDeclaration(const LiftedInstruction *def) const {
    if (!def || def->operation != LiftedOperation::LOAD || def->operands.size() < 2 || def->operands[0].type != LiftedOperandType::Register ||
        def->operands[1].type != LiftedOperandType::ImmediateNil)
        return false;
    // a bare `local x` loads nil nothing reads; merges carrying it that nothing reads either do not count
    const auto users = m_currentFunction->users.find({static_cast<uint8_t>(def->operands[0].value.reg), def->operands[0].ssaVersion});
    return users == m_currentFunction->users.end() || std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
               if (user->operation != LiftedOperation::PHI)
                   return false;
               const auto merged = m_currentFunction->users.find({static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion});
               return merged == m_currentFunction->users.end() ||
                      std::ranges::all_of(merged->second, [](const LiftedInstruction *reader) { return reader->operation == LiftedOperation::PHI; });
           });
}

// Whether `value` is a part of an expression in the register `declaration` gave a local, whose scope has ended by then: an operand from the
// top of the stack, or stored into a table that came into a lower register later on. One that more values are chosen from stands where they meet.
bool ASTLifter::StandsAbove(const SSARef &value, const LiftedInstruction &declaration, int depth) {
    const auto readers = m_currentFunction->users.find(value);
    if (readers == m_currentFunction->users.end())
        return false;
    const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, value.version});
    for (const LiftedInstruction *user : readers->second) {
        if (user->operation == LiftedOperation::CAPTURE)
            return false;
        if (user->operation != LiftedOperation::PHI || !m_livePhis.contains(user))
            continue;
        if (depth > 8 || !written || !BlockDominates(DefinitionBlock(written), DefinitionBlock(user)) ||
            !StandsAbove({static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion}, declaration, depth + 1))
            return false;
    }
    return OperandFromTop(value) || std::ranges::any_of(readers->second, [&](const LiftedInstruction *user) {
               if (user->operation == LiftedOperation::PHI)
                   return m_livePhis.contains(user);
               const LiftedOperand here{LiftedOperandType::Register, {value.regIndex}, value.version};
               if (!IsTableStore(*user) || user->operation == LiftedOperation::SETLIST ||
                   (!SameRegisterValue(user->operands[0], here) &&
                    (user->operation != LiftedOperation::SETTABLE || !SameRegisterValue(user->operands[2], here))))
                   return false;
               const auto &table = StoredTable(*user);
               const auto *made = table.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(table) : nullptr;
               return made && table.value.reg < value.regIndex && made->instructionIndex > declaration.instructionIndex;
           });
}

const LiftedInstruction *ASTLifter::UnreadInitializer(const LiftedInstruction *reaching) {
    if (m_registersShuffled)
        return nullptr;
    const auto unread = [&](const LiftedInstruction &def) {
        const auto users = m_currentFunction->users.find({static_cast<uint8_t>(def.operands[0].value.reg), def.operands[0].ssaVersion});
        return users == m_currentFunction->users.end() || std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                   return user->operation == LiftedOperation::PHI && !m_livePhis.contains(user);
               });
    };
    for (int hops = 0; reaching && reaching->operation == LiftedOperation::PHI && !m_livePhis.contains(reaching) && hops < 8; ++hops) {
        const int32_t merge = DefinitionBlock(reaching);
        const LiftedInstruction *above = nullptr;
        for (const auto &input : reaching->operands | std::views::drop(1))
            if (const auto *def = m_currentFunction->GetDefinition(input); def && DefinitionBlock(def) != merge && BlockDominates(DefinitionBlock(def), merge))
                above = def;
        reaching = above;
    }
    return reaching && reaching->operation == LiftedOperation::LOAD && reaching->operands.size() > 1 &&
                   reaching->operands[1].type != LiftedOperandType::Register && unread(*reaching)
               ? reaching
               : nullptr;
}

// whether a local declared there is still in scope in block `here`, as far as loops go
bool ASTLifter::OutlivesItsLoops(const LiftedInstruction *declaration, int32_t here) {
    const int32_t there = declaration ? DefinitionBlock(declaration) : -1;
    return there < 0 || here < 0 ||
           std::ranges::all_of(m_loopsOfBlock[there], [&](const uint32_t loop) { return std::ranges::contains(LoopsAround(here), loop); });
}

void ASTLifter::IndexRegisterWitnesses() {
    if (m_registerWitnessesOf == m_currentFunction)
        return;
    m_registerWitnessesOf = m_currentFunction;
    m_nilDeclared.reset();
    for (const auto &[ref, definition] : m_currentFunction->definitionMap)
        if (UnreadNilDeclaration(definition))
            m_nilDeclared.set(ref.regIndex);
    for (auto &readers : m_temporaryReaders)
        readers.clear();
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    for (size_t index = 0; index < instructions.size(); ++index) {
        const auto &operands = instructions[index].operands;
        if (operands.empty() || operands[0].type != LiftedOperandType::Register || SSABuilder::GetRegisterAccess(instructions[index], 0) != AccessType::Write)
            continue;
        for (size_t i = 1; i < operands.size(); ++i)
            if (operands[i].type == LiftedOperandType::Register && operands[i].value.reg < operands[0].value.reg)
                if (auto &readers = m_temporaryReaders[operands[i].value.reg]; readers.empty() || readers.back() != static_cast<int32_t>(index))
                    readers.push_back(static_cast<int32_t>(index));
    }
}

bool ASTLifter::MustMaterialize(const LiftedInstruction *inst) {
    if (inst->operands[0].type == LiftedOperandType::Register &&
        m_currentFunction->typedLocalInitializers.contains({inst->instructionIndex, inst->operands[0].value.reg})) {
        m_heldRegisterDefs.insert(inst);
        return true;
    }

    for (size_t i = 1; i < inst->operands.size(); ++i)
        if (IsDiamondBoolLoad(inst->operands[i]))
            return true;

    // `local x` without an initializer compiles to a nil load nothing reads. Materializing it keeps the
    // declaration the debug local opens: inlined into nothing, later writes to the recycled register
    // would resolve to a global instead of that local.
    if (inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 && inst->operands[0].type == LiftedOperandType::Register &&
        inst->operands[1].type == LiftedOperandType::ImmediateNil && BeginsDebugLocal(*inst, inst->operands[0].value.reg)) {
        const auto users = m_currentFunction->users.find({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
        if (users == m_currentFunction->users.end() || users->second.empty()) {
            m_heldRegisterDefs.insert(inst);
            return true;
        }
    }

    if (UnreadNilDeclaration(inst)) {
        m_heldRegisterDefs.insert(inst);
        return true;
    }

    // every temporary is read: a value nobody reads is a local's initializer, and dropping it would drop its evaluation
    if (inst->operation != LiftedOperation::PHI && inst->operation != LiftedOperation::CALL && inst->operation != LiftedOperation::CALLFB &&
        inst->operation != LiftedOperation::NAMECALL && inst->operands[0].type == LiftedOperandType::Register && inst->operands[0].ssaVersion > 0 &&
        SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write)
        if (const auto defs = m_defsByInstruction.find(inst); defs != m_defsByInstruction.end() && defs->second.size() == 1 &&
                                                              m_currentFunction->UseCount(defs->second.front()) == 0) {
            // an unread nil is a bare `local x`: its later stores are statements, not one expression's arms
            if (const auto users = m_currentFunction->users.find(defs->second.front());
                inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::ImmediateNil &&
                (users == m_currentFunction->users.end() || users->second.empty()))
                m_heldRegisterDefs.insert(inst);
            else if (m_keepUnreadLocals)
                m_unreadValueDefs.insert(inst);
            return true;
        }

    if (WritesDebugLocal(inst)) {
        ExplainKeep(inst, "a recorded local holds it");
        return true;
    }

    // loop-cond consumer from another block: inlining would move this call into the loop
    if (m_forcedMaterialization.contains(inst))
        return true;

    const auto *deserialized = m_currentFunction->lpLiftedFunction->lpDeserialized;
    const auto inlinedCode = [&](const LiftedInstruction *instruction) { return MayBeInlined(instruction); };
    // without line info nothing marks inlined code, so the register witnesses below still hold
    const auto knownInlined = [&](const LiftedInstruction *instruction) {
        return deserialized->LineAt(instruction->instructionIndex) && inlinedCode(instruction);
    };

    // a call's first operand reads the callee; the value it leaves there is a later version
    SSARef ownDef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
    if (const auto defs = m_defsByInstruction.find(inst); defs != m_defsByInstruction.end() && defs->second.size() == 1 && defs->second.front().regIndex == ownDef.regIndex)
        ownDef = defs->second.front();

    const bool makesValue = inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::PHI &&
                            (SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write || ownDef.version != inst->operands[0].ssaVersion);
    // a parameter's register holds only that parameter: writing it is `param = ...`, never a temporary
    if (makesValue && ownDef.regIndex < deserialized->numparams && !knownInlined(inst)) {
        ExplainKeep(inst, "it writes a parameter's register");
        return true;
    }

    // a test of a negation or a comparison jumps on its operands: one that reads the boolean reads a local
    const bool madeBoolean = inst->operation == LiftedOperation::NOT ||
                             (inst->operation == LiftedOperation::CONDVALUE && inst->operands.back().type == LiftedOperandType::ImmediateBool &&
                              inst->operands[inst->operands.size() - 2].type == LiftedOperandType::ImmediateBool);
    if (madeBoolean && !m_registersShuffled && deserialized->locvars.empty() && !knownInlined(inst))
        if (const auto *test = SoleUser(ownDef); test && (test->operation == LiftedOperation::JUMPIF || test->operation == LiftedOperation::JUMPIFNOT)) {
            ExplainKeep(inst, "a test reads the boolean it makes");
            m_heldRegisterDefs.insert(inst);
            return true;
        }

    if (inst->operation != LiftedOperation::NEWCLOSURE && inst->operation != LiftedOperation::DUPCLOSURE && makesValue && !knownInlined(inst))
        if (const auto readers = m_currentFunction->users.find(ownDef); readers != m_currentFunction->users.end())
            for (const auto *reader : readers->second)
                if (reader->operation != LiftedOperation::PHI &&
                    !(BuildsTable(*inst) && IsTableStore(*reader) && SameRegisterValue(StoredTable(*reader), inst->operands[0])) &&
                    (BuildsTable(*inst)
                         ? !MayBeInlined(inst) && ReadOnLaterLine(ownDef, *reader)
                         : ReadLater(inst->operation == LiftedOperation::NAMECALL ? inst->instructionIndex + 2 : inst->instructionIndex, *reader))) {
                    ExplainKeep(inst, "a statement on a later line reads it", reader);
                    m_heldRegisterDefs.insert(inst);
                    return true;
                }

    IndexRegisterWitnesses();
    // a write over an unread nil load fills the bare `local` that load declared; a local never takes an open list of values
    const bool openList = (inst->operation == LiftedOperation::GETVARARGS && inst->operands.size() > 1 && inst->operands[1].value.imm.n == 0) ||
                          ((inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) && inst->operands.size() > 2 &&
                           inst->operands[2].value.imm.n == 0);
    if (!openList && m_nilDeclared.test(ownDef.regIndex) && inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::PHI &&
        ownDef.version > 1 && !knownInlined(inst) && SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write)
        if (const auto *previous = ReachingDefinition(ownDef, BlockOf(inst))) {
            bool fills = UnreadNilDeclaration(previous) && !StandsAbove(ownDef, *previous);
            if (!fills && previous->operation == LiftedOperation::PHI &&
                !m_currentFunction->users.contains({ownDef.regIndex, previous->operands[0].ssaVersion}))
                for (size_t i = 1; i < previous->operands.size() && !fills; ++i)
                    if (previous->operands[i].type == LiftedOperandType::Register)
                        if (const auto *input = m_currentFunction->GetDefinition(previous->operands[i]))
                            fills = UnreadNilDeclaration(input) && !StandsAbove(ownDef, *input);
            if (fills) {
                ExplainKeep(inst, "it fills a declaration's nil", previous);
                return true;
            }
        }

    // an operand's temporary sits at or above the register its consumer writes; a value kept below it was a local
    const auto &rebuiltAt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    const auto rebuiltCopy = [&](const LiftedInstruction *user) {
        return static_cast<size_t>(user->instructionIndex) < rebuiltAt.size() && rebuiltAt[user->instructionIndex] >= 0;
    };
    // a parameter the callee reassigns gets a fresh slot from the inliner, so the value placed there was no local of the caller
    const auto bindsWrittenParameter = [&](const LiftedInstruction *copy) {
        const int32_t source = copy->operation == LiftedOperation::MOVE ? RebuiltFrom(copy->instructionIndex) : -1;
        if (source < 0)
            return false;
        const auto callee = m_inlineSources->lifted.find(m_inlineSources->sources[source].function);
        const auto *call = SoleUser({static_cast<uint8_t>(copy->operands[0].value.reg), copy->operands[0].ssaVersion});
        if (callee == m_inlineSources->lifted.end() || !call || (call->operation != LiftedOperation::CALL && call->operation != LiftedOperation::CALLFB))
            return false;
        const int32_t parameter = copy->operands[0].value.reg - call->operands[0].value.reg - 1;
        if (parameter < 0 || parameter >= callee->second->numparams)
            return false;
        return std::ranges::any_of(callee->second->instructions, [&](const LiftedInstruction &instruction) {
            for (size_t index = 0; index < instruction.operands.size(); ++index)
                if (const auto access = SSABuilder::GetRegisterAccess(instruction, index);
                    instruction.operands[index].type == LiftedOperandType::Register && instruction.operands[index].value.reg == parameter &&
                    (access == AccessType::Write || access == AccessType::ReadWrite))
                    return true;
            return std::ranges::contains(SSABuilder::GetImplicitDefinitions(instruction), parameter);
        });
    };
    // a call whose result goes unused has no target to judge its frame setup against
    const auto landsResult = [&](const LiftedInstruction *copy) {
        const auto *call = SoleUser({static_cast<uint8_t>(copy->operands[0].value.reg), copy->operands[0].ssaVersion});
        const auto defs = call ? m_defsByInstruction.find(call) : m_defsByInstruction.end();
        return defs != m_defsByInstruction.end() && std::ranges::any_of(defs->second, [&](const SSARef &result) {
                   const auto users = m_currentFunction->users.find(result);
                   return users != m_currentFunction->users.end() && !users->second.empty();
               });
    };
    if (!m_registersShuffled && inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::PHI && inst->operation != LiftedOperation::MOVE &&
        inst->operands[0].value.reg >= deserialized->numparams && !knownInlined(inst))
        if (const auto *user = SoleUser(ownDef);
            user && user->operation != LiftedOperation::PHI &&
            (user->operation != LiftedOperation::MOVE ||
             (deserialized->locvars.empty() &&
              (rebuiltCopy(user) ? landsResult(user) && !bindsWrittenParameter(user) && !FreedByRebuiltCall(*user, ownDef.regIndex) : !knownInlined(user)))) &&
            !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register && SSABuilder::GetRegisterAccess(*user, 0) == AccessType::Write &&
            user->operands[0].value.reg > inst->operands[0].value.reg && !RebuiltResultFeedsLowerCall(inst, false)) {
            ExplainKeep(inst, "its consumer writes above its register", user);
            m_heldRegisterDefs.insert(inst);
            return true;
        }

    // `p = p * 2 + 9`: the expression read the register's old value into a temporary above it, so the register held a
    // local while the expression ran, and the write back into it assigns that local
    const auto readsOldValueBelowTemporary = [&](const LiftedInstruction *writer, const SSARef &written) -> const LiftedOperand * {
        if (writer->operands.empty() || writer->operands[0].type != LiftedOperandType::Register || writer->operation == LiftedOperation::PHI ||
            writer->operation == LiftedOperation::MOVE || written.regIndex < deserialized->numparams ||
            SSABuilder::GetRegisterAccess(*writer, 0) != AccessType::Write || knownInlined(writer))
            return nullptr;
        const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
        // the walk stays ahead of the write in its block, so without such a reader there it finds nothing
        const auto &readers = m_temporaryReaders[written.regIndex];
        const auto past = std::ranges::lower_bound(readers, writer->instructionIndex);
        if (past == readers.begin() || BlockOf(&instructions[*std::prev(past)]) != BlockOf(writer))
            return nullptr;
        if (m_oldValueSeen.size() < instructions.size())
            m_oldValueSeen.assign(instructions.size(), 0);
        if (++m_oldValueStamp == 0) {
            std::ranges::fill(m_oldValueSeen, 0);
            m_oldValueStamp = 1;
        }
        const auto seen = [&](const LiftedInstruction *instruction) {
            const auto index = static_cast<size_t>(instruction->instructionIndex);
            return index < m_oldValueSeen.size() && &instructions[index] == instruction ? m_oldValueSeen[index] == m_oldValueStamp
                                                                                       : std::ranges::find(m_oldValueChain, instruction) != m_oldValueChain.end();
        };
        const auto mark = [&](const LiftedInstruction *instruction) {
            const auto index = static_cast<size_t>(instruction->instructionIndex);
            if (index < m_oldValueSeen.size() && &instructions[index] == instruction)
                m_oldValueSeen[index] = m_oldValueStamp;
            m_oldValueChain.push_back(instruction);
        };
        auto &chain = m_oldValueChain;
        chain.clear();
        mark(writer);
        for (size_t at = 0; at < chain.size() && chain.size() < 64; ++at) {
            const auto *reader = chain[at];
            for (size_t i = 0; i < reader->operands.size(); ++i) {
                const auto &input = reader->operands[i];
                const auto access = SSABuilder::GetRegisterAccess(*reader, i);
                if (input.type != LiftedOperandType::Register || (access != AccessType::Read && access != AccessType::ReadWrite))
                    continue;
                if (reader != writer && input.value.reg == written.regIndex && input.ssaVersion != written.version &&
                    !reader->operands.empty() && reader->operands[0].type == LiftedOperandType::Register &&
                    SSABuilder::GetRegisterAccess(*reader, 0) == AccessType::Write && reader->operands[0].value.reg > written.regIndex) {
                    ExplainKeep(writer, "its expression read its register's old value below a temporary", reader);
                    return &input;
                }
                const auto *inputDef = m_currentFunction->GetDefinition(input);
                if (inputDef && inputDef != reader && inputDef->operation != LiftedOperation::PHI && inputDef->instructionIndex < writer->instructionIndex &&
                    inputDef->instructionIndex > reader->instructionIndex - 64 && m_currentFunction->IsSingleUse(input) && BlockOf(inputDef) == BlockOf(writer) &&
                    !seen(inputDef))
                    mark(inputDef);
            }
        }
        return nullptr;
    };
    if (!m_registersShuffled && readsOldValueBelowTemporary(inst, ownDef))
        return true;
    // the value that assignment read is the local's own: its initializer, not a temporary to fold into its readers
    if (!m_registersShuffled && inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::PHI &&
        SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write && ownDef.regIndex >= deserialized->numparams && !knownInlined(inst)) {
        // follow the value through the single-use temporaries that carry it to whatever writes its register back
        const int32_t block = BlockOf(inst);
        const auto users = m_currentFunction->users.find(ownDef);
        const auto &temporaryReaders = m_temporaryReaders[ownDef.regIndex];
        const auto firstReader = std::ranges::lower_bound(temporaryReaders, block >= 0 ? m_currentFunction->basicBlocks[block].lpHead->instructionIndex : 0);
        if (users != m_currentFunction->users.end() && firstReader != temporaryReaders.end() &&
            (block < 0 || *firstReader <= m_currentFunction->basicBlocks[block].lpTail->instructionIndex))
            for (const auto *user : users->second) {
                const auto *at = user;
                for (int steps = 0; at && steps < 64 && BlockOf(at) == block; ++steps) {
                    const auto defs = m_defsByInstruction.find(at);
                    if (defs == m_defsByInstruction.end() || defs->second.size() != 1)
                        break;
                    const SSARef defined = defs->second.front();
                    if (defined.regIndex == ownDef.regIndex) {
                        if (const auto *old = readsOldValueBelowTemporary(at, defined); old && old->ssaVersion == ownDef.version) {
                            ExplainKeep(inst, "a later assignment to its register read it as that local's value", at);
                            return true;
                        }
                        break;
                    }
                    at = SoleUser(defined);
                }
            }
    }

    // a freed temporary's register is the next one allocated: when registers above it are written after its use while it
    // never is, something still holds it, and only a local outlives its use
    const bool singleValue = !(inst->operation == LiftedOperation::GETVARARGS && (inst->operands.size() < 2 || inst->operands[1].value.imm.n != 2)) &&
                             inst->operation != LiftedOperation::NAMECALL &&
                             !((inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) &&
                               (inst->operands.size() < 3 || inst->operands[2].value.imm.n != 2));
    // a rebuilt call's frame sits wherever recovery put it, so allocation order says nothing about its setup
    const auto &rebuiltCalls = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    const bool rebuilt = static_cast<size_t>(inst->instructionIndex) < rebuiltCalls.size() && rebuiltCalls[inst->instructionIndex] >= 0;
    if (!m_registersShuffled && singleValue && inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::PHI && deserialized->locvars.empty() &&
        inst->operands[0].value.reg >= deserialized->numparams && !inlinedCode(inst) && !rebuilt &&
        (SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write || ownDef.version != inst->operands[0].ssaVersion))
        if (const auto *user = SoleUser(ownDef);
            user && user->operation != LiftedOperation::PHI && user->operation != LiftedOperation::MOVE && user->operation != LiftedOperation::FORNPREP &&
            user->operation != LiftedOperation::FORGPREP && user->operation != LiftedOperation::FORGPREP_NEXT &&
            user->operation != LiftedOperation::FORGPREP_INEXT && BlockOf(user) == BlockOf(inst) && RegisterHeldAfterUse(inst->operands[0].value.reg, user, inlinedCode) &&
            !OperandsOfNextWrite(inst->operands[0].value.reg, user)) {
            ExplainKeep(inst, "the next allocation after its use lands above its register", user);
            m_heldRegisterDefs.insert(inst);
            return true;
        }
    // only its consumer's operands run between a temporary and that consumer: a value written above it there that lives past
    // the consumer is a statement's, so the register below it held a local
    if (!m_registersShuffled && singleValue && inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::PHI &&
        inst->operands[0].value.reg >= deserialized->numparams && !knownInlined(inst) && !rebuilt &&
        (SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write || ownDef.version != inst->operands[0].ssaVersion))
        if (const auto *user = SoleUser(ownDef); user && user->operation != LiftedOperation::PHI && user->operation != LiftedOperation::MOVE &&
                                                 BlockOf(user) == BlockOf(inst) && user->instructionIndex > inst->instructionIndex &&
                                                 user->instructionIndex - inst->instructionIndex < 64) {
            const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
            // a method call's arguments load after its object and are read by the call, not the namecall
            int32_t horizon = user->instructionIndex;
            if (user->operation == LiftedOperation::NAMECALL)
                for (int32_t at = horizon + 1; at < static_cast<int32_t>(instructions.size()) && at - horizon < 64; ++at)
                    if ((instructions[at].operation == LiftedOperation::CALL || instructions[at].operation == LiftedOperation::CALLFB) &&
                        instructions[at].operands[0].value.reg == user->operands[0].value.reg) {
                        horizon = at;
                        break;
                    }
            for (int32_t at = inst->instructionIndex + 1; at < user->instructionIndex; ++at) {
                const auto *between = &instructions[at];
                if (knownInlined(between))
                    break;
                const auto defs = m_defsByInstruction.find(between);
                if (defs == m_defsByInstruction.end() || defs->second.size() != 1 || defs->second.front().regIndex <= inst->operands[0].value.reg)
                    continue;
                // a store's table is built before the value it stores, so a value stored into a table built after it was a local
                const bool laterTable = (user->operation == LiftedOperation::SETTABLE || user->operation == LiftedOperation::SETTABLEKS ||
                                         user->operation == LiftedOperation::SETTABLEN) &&
                                        user->operands.size() > 1 && user->operands[0].type == LiftedOperandType::Register &&
                                        user->operands[0].value.reg == inst->operands[0].value.reg && user->operands[1].type == LiftedOperandType::Register &&
                                        user->operands[1].value.reg == defs->second.front().regIndex &&
                                        user->operands[1].ssaVersion == defs->second.front().version;
                const auto readers = m_currentFunction->users.find(defs->second.front());
                if (!laterTable && (readers == m_currentFunction->users.end() || readers->second.empty() ||
                    std::ranges::any_of(readers->second, [&](const LiftedInstruction *reader) { return reader->instructionIndex <= horizon; })))
                    continue;
                ExplainKeep(inst, "a statement's value was written above its register before its use", between);
                m_heldRegisterDefs.insert(inst);
                return true;
            }
        }

    // `x = 0` then `x += a` on a later line: one expression's operators share its start line, so a read-modify-write of
    // the same register on a later line is the source's next statement
    if (inst->operands[0].type == LiftedOperandType::Register && !inlinedCode(inst))
        if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
            user && IsArithmetic(user->operation) && user->operands.size() > 1 && user->operands[0].type == LiftedOperandType::Register &&
            user->operands[0].value.reg == inst->operands[0].value.reg && user->operands[1].type == LiftedOperandType::Register &&
            user->operands[1].value.reg == inst->operands[0].value.reg && user->operands[1].ssaVersion == inst->operands[0].ssaVersion) {
            const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
            const auto defLine = function->LineAt(inst->instructionIndex), useLine = function->LineAt(user->instructionIndex);
            if (defLine && useLine && *useLine > *defLine)
                return true;
        }
    // the same update of a standing local, read only by a later statement (`x += a` before `return x`)
    if (IsArithmetic(inst->operation) && inst->operands.size() > 1 && inst->operands[0].type == LiftedOperandType::Register &&
        inst->operands[1].type == LiftedOperandType::Register && inst->operands[1].value.reg == inst->operands[0].value.reg && !inlinedCode(inst))
        if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion}))
            if (const auto *previous = m_currentFunction->GetDefinition(inst->operands[1]); previous && !ShouldInline(previous)) {
                const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
                const auto defLine = function->LineAt(inst->instructionIndex), useLine = function->LineAt(user->instructionIndex);
                if (defLine && useLine && *useLine > *defLine)
                    return true;
            }
    // an operand expression lands in a fresh temporary, so successive in-place updates of one register are successive
    // statements (`s += a[1]; s += a[2]`, an unrolled loop's copies sharing a line)
    if (IsArithmetic(inst->operation) && inst->operands.size() > 1 && inst->operands[0].type == LiftedOperandType::Register &&
        inst->operands[1].type == LiftedOperandType::Register && inst->operands[1].value.reg == inst->operands[0].value.reg && !inlinedCode(inst))
        if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
            user && IsArithmetic(user->operation) && user->operands.size() > 1 && user->operands[0].type == LiftedOperandType::Register &&
            user->operands[0].value.reg == inst->operands[0].value.reg && user->operands[1].type == LiftedOperandType::Register &&
            user->operands[1].value.reg == inst->operands[0].value.reg && user->operands[1].ssaVersion == inst->operands[0].ssaVersion)
            return true;
    // `len = len or 1` on a parameter: expression temporaries are never allocated in a parameter's register
    if (inst->operands.size() > 1 && inst->operands[0].type == LiftedOperandType::Register && inst->operands[1].type == LiftedOperandType::Register &&
        inst->operands[1].value.reg == inst->operands[0].value.reg && inst->operands[1].ssaVersion == 0 &&
        inst->operands[0].value.reg < deserialized->numparams && SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write && !knownInlined(inst))
        return true;

    // `local d = f(); if d > r then ... end`: a freed temporary would be reused by both arms, a local keeps them above it
    if (!m_registersShuffled)
    if (const auto defs = m_defsByInstruction.find(inst);
        inst->operands[0].type == LiftedOperandType::Register &&
        (inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB || inst->operation == LiftedOperation::NAMECALL) &&
        defs != m_defsByInstruction.end() &&
        defs->second.size() == 1 && defs->second.front().regIndex == inst->operands[0].value.reg)
        if (const auto *user = SoleUser(defs->second.front())) {
            const int32_t block = BlockOf(user);
            const auto &blocks = m_currentFunction->basicBlocks;
            if (block >= 0 && blocks[block].lpTail == user && blocks[block].successors.size() == 2 && BlockOf(inst) == block) {
                const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
                const auto lowestWrite = [&](uint32_t successor) {
                    int32_t lowest = 256;
                    if (successor >= blocks.size() || !blocks[successor].lpHead || blocks[successor].predecessors.size() != 1)
                        return lowest;
                    for (const auto *at = blocks[successor].lpHead; at && at <= blocks[successor].lpTail; ++at) {
                        // a rebuilt call stands above the frame, wherever the body it replaces stood
                        if (static_cast<size_t>(at->instructionIndex) < rebuilt.size() && rebuilt[at->instructionIndex] >= 0)
                            return 256;
                        if (!at->operands.empty() && at->operands[0].type == LiftedOperandType::Register &&
                            SSABuilder::GetRegisterAccess(*at, 0) == AccessType::Write)
                            lowest = (std::min)(lowest, static_cast<int32_t>(at->operands[0].value.reg));
                    }
                    return lowest;
                };
                const int32_t reg = inst->operands[0].value.reg;
                const int32_t thenLowest = lowestWrite(blocks[block].successors[0]), elseLowest = lowestWrite(blocks[block].successors[1]);
                if (thenLowest < 256 && elseLowest < 256 && thenLowest > reg && elseLowest > reg)
                    return true;
            }
        }

    // a use inside a loop the def is outside of would run the def on every iteration
    if (inst->operation != LiftedOperation::LOAD && inst->operands[0].type == LiftedOperandType::Register &&
        SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write)
        if (const auto users = m_currentFunction->users.find({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
            users != m_currentFunction->users.end())
            for (const auto *user : users->second) {
                if (user->operation == LiftedOperation::FORNPREP || user->operation == LiftedOperation::FORNLOOP ||
                    user->operation == LiftedOperation::FORGPREP || user->operation == LiftedOperation::FORGPREP_NEXT ||
                    user->operation == LiftedOperation::FORGPREP_INEXT || user->operation == LiftedOperation::FORGLOOP)
                    continue;
                const int32_t defBlock = BlockOf(inst), useBlock = BlockOf(user);
                if (defBlock < 0 || useBlock < 0)
                    continue;
                // a copy of a local the loop never writes reads the same value on every iteration, one of a call's result makes the call
                const auto invariantCopy = [&](const uint32_t loop) {
                    const LiftedInstruction *copy = inst;
                    for (int hops = 0; hops < 32; ++hops) {
                        if (copy->operation != LiftedOperation::MOVE || copy->operands.size() < 2 || copy->operands[1].type != LiftedOperandType::Register)
                            return copy->operation == LiftedOperation::LOAD;
                        if (m_loops[loop].writes.test(copy->operands[1].value.reg))
                            return false;
                        const auto *source = m_currentFunction->GetDefinition(copy->operands[1]);
                        if (!source || source->operation == LiftedOperation::PHI || !ShouldInline(source))
                            return true;
                        copy = source;
                    }
                    return false;
                };
                // both loop lists are ascending, so one merge finds the use's loops the def is outside of
                const auto &defLoops = m_loopsOfBlock[defBlock];
                auto defIt = defLoops.begin();
                const bool repeats = std::ranges::any_of(m_loopsOfBlock[useBlock], [&](uint32_t index) {
                    while (defIt != defLoops.end() && *defIt < index)
                        ++defIt;
                    return (defIt == defLoops.end() || *defIt != index) && !invariantCopy(index);
                });
                if (!repeats)
                    continue;
                ExplainKeep(inst, "its use repeats with a loop the definition is outside of", user);
                return true;
            }

    // a multi-value call's consumer follows it directly and must receive every value
    const bool multiValueCall = (inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) && inst->operands.size() > 2 &&
                                inst->operands[2].value.imm.n == 0;
    if (!multiValueCall && ReadLocationChanged(inst)) {
        ExplainKeep(inst, "the location it reads may be written before a use");
        return true;
    }

    if (CanOperationRaise(inst->operation) && IsConstructorElement(inst) && inst->operands[0].type == LiftedOperandType::Register) {
        if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion})) {
            if (BlockOf(inst) != BlockOf(user)) {
                ExplainKeep(inst, "constructor consumer is in another CFG block", user);
                return true;
            }

            const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
            // only an operand rendered by its register's name can see a later write to that register
            const auto namedOperand = [&](const LiftedOperand &operand) {
                const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
                return operand.type == LiftedOperandType::Register &&
                       !(definition && definition->instructionIndex < inst->instructionIndex && ShouldInline(definition));
            };
            for (int32_t k = m_nextDefinitionInstruction[inst->instructionIndex + 1]; k < user->instructionIndex; k = m_nextDefinitionInstruction[k + 1])
                if (const auto defs = m_defsByInstruction.find(&instructions[k]); defs != m_defsByInstruction.end())
                    for (size_t i = 1; i < inst->operands.size(); ++i)
                        if (namedOperand(inst->operands[i]) &&
                            std::ranges::any_of(defs->second, [&](const SSARef &defined) { return defined.regIndex == inst->operands[i].value.reg; })) {
                            ExplainKeep(inst, "constructor operand register is overwritten before population", user, &instructions[k]);
                            return true;
                        }

            if (user->operation == LiftedOperation::SETLIST)
                for (const auto &element : SetListElements(*user)) {
                    const auto *def = m_currentFunction->GetDefinition(element);
                    if (def && def->instructionIndex > inst->instructionIndex && def->instructionIndex < user->instructionIndex && !ShouldInline(def)) {
                        ExplainKeep(inst, "later constructor element must stay materialized", user, def);
                        return true;
                    }
                }
        }
    }

    // a captured local stays declared: the closure's upvalue binds to its name, and a by-reference capture shares its writes
    if (inst->operands[0].type == LiftedOperandType::Register) {
        const SSARef defRef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
        // a value only feeding the cell before any closure holds it (`local c = a or b:Wait()`) is an operand, not a write to the cell
        const auto first = m_firstReferenceCapture.find(defRef.regIndex);
        const int32_t block = BlockOf(inst);
        const auto readers = m_currentFunction->users.find(defRef);
        const bool operandOnly = readers != m_currentFunction->users.end() &&
                                 (readers->second.size() == 1 || std::ranges::all_of(readers->second, [](const LiftedInstruction *reader) {
                                      return reader->operation == LiftedOperation::PHI || reader->operation == LiftedOperation::JUMPIF ||
                                             reader->operation == LiftedOperation::JUMPIFNOT;
                                  }));
        const bool beforeCell = operandOnly && first != m_firstReferenceCapture.end() && inst->instructionIndex < first->second && block >= 0 &&
                                m_loopsOfBlock[static_cast<size_t>(block)].empty() && !m_referenceCaptureStarts.contains(defRef) &&
                                !PastCapture(defRef.regIndex, block);
        if (m_referenceCapturedValues.contains(defRef) && !beforeCell)
            return true;
        if (auto it = m_currentFunction->users.find(defRef); it != m_currentFunction->users.end()) {
            const auto capturedByUser = [&] {
                return std::ranges::any_of(it->second, [](const auto *user) {
                    return user && user->operation == LiftedOperation::CAPTURE && user->operands.size() >= 1 && user->operands[0].value.imm.n <= 1;
                });
            };
            if (it->second.size() <= 16) {
                if (capturedByUser())
                    return true;
            } else {
                auto &captured = m_capturedByUser[defRef];
                if (captured.first != it->second.size() + 1)
                    captured = {it->second.size() + 1, capturedByUser()};
                if (captured.second)
                    return true;
            }
        }
    }

    switch (inst->operation) {
    case LiftedOperation::RETURN:
    case LiftedOperation::SETGLOBAL:
    case LiftedOperation::SETUPVAL:
    case LiftedOperation::SETTABLE:
    case LiftedOperation::SETTABLEKS:
    case LiftedOperation::SETTABLEN:
    case LiftedOperation::SETLIST:
    case LiftedOperation::NEWCLASSMEMBER:
    case LiftedOperation::NEWCLASS:
        return true;
    default:
        break;
    }

    return inst->operands[0].type == LiftedOperandType::Register && inst->operation != LiftedOperation::MOVE &&
           m_phiConsumers.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion});
}

std::optional<bool> ASTLifter::InlinesConstructor(const LiftedInstruction *inst) {
    // a constructor nothing else reads is still built once; inlined into its own stores it would render twice
    if ((inst->operation == LiftedOperation::NEWTABLE || inst->operation == LiftedOperation::DUPTABLE) &&
        inst->operands[0].type == LiftedOperandType::Register) {
        const SSARef defRef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
        const auto users = m_currentFunction->users.find(defRef);
        if (users != m_currentFunction->users.end() && !users->second.empty() && std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                const size_t table = user->operation == LiftedOperation::SETLIST ? 0 : 1;
                return (user->operation == LiftedOperation::SETLIST || user->operation == LiftedOperation::SETTABLE ||
                        user->operation == LiftedOperation::SETTABLEKS || user->operation == LiftedOperation::SETTABLEN) &&
                       user->operands.size() > table && user->operands[table].value.reg == defRef.regIndex &&
                       user->operands[table].ssaVersion == defRef.version;
            }))
            return false;

        // a table whose field stores all fold into its constructor renders at its one reader
        const auto ownStore = [&](const LiftedInstruction *user) {
            const size_t table = user->operation == LiftedOperation::SETLIST ? 0 : 1;
            return (user->operation == LiftedOperation::SETLIST || user->operation == LiftedOperation::SETTABLE ||
                    user->operation == LiftedOperation::SETTABLEKS || user->operation == LiftedOperation::SETTABLEN) &&
                   user->operands.size() > table && user->operands[table].value.reg == defRef.regIndex && user->operands[table].ssaVersion == defRef.version;
        };
        if (users != m_currentFunction->users.end() &&
            std::ranges::any_of(users->second, [&](const LiftedInstruction *user) { return ownStore(user) && user->operation != LiftedOperation::SETLIST; })) {
            boost::unordered_flat_set<const LiftedInstruction *> readers;
            bool readTwice = false;
            for (const auto *user : users->second)
                if (!ownStore(user) && !IsFastCall(user->operation) && user->operation != LiftedOperation::FORGLOOP && !readers.insert(user).second &&
                    user->operation != LiftedOperation::SETLIST)
                    readTwice = true;
            if (readTwice) {
                ExplainKeep(inst, "constructor is read more than once by its reader");
                return false;
            }
            if (readers.size() != 1 || (BlockOf(*readers.begin()) != BlockOf(inst) && !OpensGenericFor(**readers.begin()))) {
                ExplainKeep(inst, "constructor has no single reader in its block");
                return false;
            }
            // a temporary sits at or above the register its consumer writes; a constructor kept below it was a local
            const auto &lifted = *m_currentFunction->lpLiftedFunction;
            const auto copiedOut = [&](const LiftedInstruction *reader) {
                const auto at = static_cast<size_t>(reader->instructionIndex);
                return reader->operation == LiftedOperation::MOVE && lifted.lpDeserialized->locvars.empty() &&
                       (at >= lifted.inlineOrigin.size() || lifted.inlineOrigin[at] < 0) && (at >= lifted.recoveredCallAt.size() || lifted.recoveredCallAt[at] < 0);
            };
            if (!m_registersShuffled)
            if (const auto *reader = *readers.begin(); reader->operation != LiftedOperation::PHI && (reader->operation != LiftedOperation::MOVE || copiedOut(reader)) &&
                                                       !reader->operands.empty() && reader->operands[0].type == LiftedOperandType::Register &&
                                                       SSABuilder::GetRegisterAccess(*reader, 0) == AccessType::Write &&
                                                       reader->operands[0].value.reg > defRef.regIndex) {
                ExplainKeep(inst, "its reader writes above its register", reader);
                m_heldRegisterDefs.insert(inst);
                return false;
            }
            // a phi-defined list item needs the materialized local
            for (const auto *user : users->second)
                if (user->operation == LiftedOperation::SETLIST && ownStore(user) &&
                    std::ranges::any_of(SetListElements(*user), [&](const LiftedOperand &element) {
                        const auto *definition = m_currentFunction->GetDefinition(element);
                        return definition && definition->operation == LiftedOperation::PHI;
                    })) {
                    ExplainKeep(inst, "constructor list item is a merged value", user);
                    return false;
                }
            const auto plan = PlanTableLiteral(*inst, true);
            // one lookup per population store instead of a scan over the plan's stores
            std::unordered_set<int32_t> planned;
            if (plan)
                for (const auto &store : plan->stores)
                    planned.insert(store.index);
            for (const auto *user : users->second)
                if (ownStore(user) && !planned.contains(user->instructionIndex)) {
                    ExplainKeep(inst, "a population store does not fold into the constructor", user);
                    return false;
                }
            // AND/OR read both registers eagerly; the folded elements would only run when the right side is needed
            if (const auto *reader = *readers.begin(); (reader->operation == LiftedOperation::AND || reader->operation == LiftedOperation::OR) &&
                                                       reader->operands.size() > 2 && reader->operands[2].value.reg == defRef.regIndex &&
                                                       reader->operands[2].ssaVersion == defRef.version) {
                ExplainKeep(inst, "populated constructor would become the lazy side of a short-circuit");
                return false;
            }
            return !InliningReordersEffect(inst, *readers.begin());
        }
    }

    if (inst->operation == LiftedOperation::NEWTABLE) {
        SSARef defRef{inst->operands[0].value.reg, inst->operands[0].ssaVersion};
        if (m_currentFunction->useCounts.contains(defRef)) {
            const auto &users = m_currentFunction->users[defRef];
            // a temporary sits at or above the register its consumer writes; a list kept below it was a local, unless a rebuilt call placed it
            const auto &rebuiltCalls = m_currentFunction->lpLiftedFunction->recoveredCallAt;
            if (!m_registersShuffled)
            if (const auto reader = std::ranges::find_if(users, [&](const LiftedInstruction *user) {
                    return user && user->operation != LiftedOperation::PHI && user->operation != LiftedOperation::SETLIST && !IsFastCall(user->operation) &&
                           (user->instructionIndex < 0 || static_cast<size_t>(user->instructionIndex) >= rebuiltCalls.size() ||
                            rebuiltCalls[user->instructionIndex] < 0) &&
                           !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register &&
                           SSABuilder::GetRegisterAccess(*user, 0) == AccessType::Write && user->operands[0].value.reg > defRef.regIndex;
                });
                reader != users.end()) {
                ExplainKeep(inst, "its reader writes above its register", *reader);
                m_heldRegisterDefs.insert(inst);
                return false;
            }
            for (const auto *user : users) {
                if (!user || user->operation != LiftedOperation::SETLIST || user->operands.size() < 2 ||
                    user->operands[0].value.reg != inst->operands[0].value.reg || user->operands[0].ssaVersion != inst->operands[0].ssaVersion)
                    continue;
                for (const auto &element : SetListElements(*user)) {
                    const LiftedInstruction *elementDef = m_currentFunction->GetDefinition(element);
                    for (int guard = 0; guard < 64 && elementDef && elementDef->operation == LiftedOperation::MOVE; ++guard)
                        elementDef = m_currentFunction->GetDefinition(elementDef->operands[1]);
                    if (elementDef && elementDef->operation == LiftedOperation::PHI)
                        return false;
                    if (elementDef && (elementDef->operation == LiftedOperation::NEWCLOSURE || elementDef->operation == LiftedOperation::DUPCLOSURE))
                        return false;
                }
            }
            // a SETLIST taking this table as an element records it twice; count distinct user instructions
            const LiftedInstruction *realUser = nullptr;
            for (const auto *user : users) {
                if ((user->operation == LiftedOperation::SETTABLE || user->operation == LiftedOperation::SETTABLEKS ||
                     user->operation == LiftedOperation::SETTABLEN) &&
                    user->operands[1].value.reg == inst->operands[0].value.reg)
                    return false;

                // a generic for steps what its prep already took
                if ((user->operation == LiftedOperation::SETLIST && user->operands[0].value.reg == inst->operands[0].value.reg) ||
                    IsFastCall(user->operation) || user->operation == LiftedOperation::FORGLOOP)
                    continue;

                // a copy aliases the table under another name, unless it only places a rebuilt call's argument
                const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
                if (user->operation == LiftedOperation::MOVE &&
                    (user->instructionIndex < 0 || static_cast<size_t>(user->instructionIndex) >= rebuilt.size() || rebuilt[user->instructionIndex] < 0))
                    return false;
                if (realUser && (realUser != user || user->operation != LiftedOperation::SETLIST))
                    return false;
                realUser = user;
            }
            if (!realUser)
                return false;
            return !InliningReordersEffect(inst, realUser);
        }
    }
    return std::nullopt;
}

// whether an `if` that is no part of a chain or a loop's own test decides on a call taking a function: `local ok = f(function() ... end)`
bool ASTLifter::TestsClosureCall(const LiftedInstruction &call, const LiftedInstruction &test) const {
    const int32_t block = BlockOf(&test);
    if ((test.operation != LiftedOperation::JUMPIF && test.operation != LiftedOperation::JUMPIFNOT) || block < 0 || BlockOf(&call) != block)
        return false;
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &here = blocks[block];
    if (here.bType != BlockType::IfHeader || (here.predecessors.size() == 1 && blocks[here.predecessors[0]].bType == BlockType::IfHeader) ||
        std::ranges::any_of(here.successors, [&](uint32_t next) { return m_loopsOfBlock[next].size() < m_loopsOfBlock[block].size(); }))
        return false;
    return std::ranges::any_of(CallArguments(call), [&](const LiftedOperand &argument) {
        const auto *made = m_currentFunction->GetDefinition(argument);
        return made && (made->operation == LiftedOperation::NEWCLOSURE || made->operation == LiftedOperation::DUPCLOSURE) &&
               SoleUser({static_cast<uint8_t>(argument.value.reg), argument.ssaVersion});
    });
}

bool ASTLifter::InlinesCall(const LiftedInstruction *inst) {
    if ((inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) && inst->operands[2].value.imm.n == 0)
        return true;

    if (inst->operation == LiftedOperation::NAMECALL) {
        const int regA = inst->operands[0].value.reg;
        if (const auto defsIt = m_defsByInstruction.find(inst); defsIt != m_defsByInstruction.end())
            for (const auto &ref : defsIt->second) {
                if (ref.regIndex != regA)
                    continue;
                const auto &users = m_currentFunction->users[{static_cast<uint8_t>(regA), ref.version}];
                return users.size() == 1 && EvaluatesInlinedCall(users[0]->operation, false) && !InliningReordersEffect(inst, users[0]);
            }
        return false;
    }

    int usedDefs = 0;
    SSARef usedRef;
    if (const auto defsIt = m_defsByInstruction.find(inst); defsIt != m_defsByInstruction.end())
        for (const auto &ref : defsIt->second) {
            if (m_currentFunction->UseCount(ref) > 0) {
                usedDefs++;
                usedRef = ref;
            }
        }

    if (usedDefs > 1) {
        ExplainKeep(inst, "multiple call results have consumers");
        return false;
    }
    if (usedDefs == 0)
        return false;
    if (usedRef.regIndex != inst->operands[0].value.reg) {
        ExplainKeep(inst, "only a later call result has consumers");
        return false;
    }

    // a SETLIST records its base register twice; count distinct live user readings
    const auto &rawUsers = m_currentFunction->users[usedRef];
    const auto *user = SoleUser(usedRef);
    size_t liveUses = 0;
    for (const auto *candidate : rawUsers)
        if (candidate && !(m_registersShuffled && candidate->operation == LiftedOperation::PHI && !m_livePhis.contains(candidate)))
            ++liveUses;
    if (user && liveUses > 1 && user->operation != LiftedOperation::SETLIST) {
        ExplainKeep(inst, "call result is read more than once by its consumer", user);
        return false;
    }
    if (user) {
        // `x = f()` into an existing local lands in a temporary and moves down into the local's register
        if (BeginsDebugLocal(*inst, usedRef.regIndex) && IsTableStore(*user) && user->operands.size() > 1 && StoredTable(*user).value.reg == usedRef.regIndex &&
            StoredTable(*user).ssaVersion == usedRef.version)
            return false;
        if (TestsClosureCall(*inst, *user)) {
            ExplainKeep(inst, "a call written over several lines stands ahead of the test", user);
            return false;
        }
        // `f(x).a.b` is evaluated in one register from the call on: a result looked into from another was a local
        if (!m_registersShuffled && user->operation == LiftedOperation::GETTABLEKS && user->operands[0].value.reg < usedRef.regIndex &&
            LookupOver({static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion})) {
            ExplainKeep(inst, "it is looked into from its own register", user);
            return false;
        }
        const bool assignsLocal = !m_registersShuffled && user->operation == LiftedOperation::MOVE && user->operands.size() > 1 &&
                                  user->operands[1].type == LiftedOperandType::Register && user->operands[0].value.reg < user->operands[1].value.reg;
        if (EvaluatesInlinedCall(user->operation, true) || assignsLocal || RebuiltResultFeedsLowerCall(inst, false))
            return !InliningReordersEffect(inst, user);
        // `f() or k`, `f() + k`: a register and/or evaluates its right operand eagerly, so only the left one defers. A
        // consumer on a later line usually reads a local (`local x = f()` then `x + 1`), so the line must match.
        const bool constantOperand = user->operation == LiftedOperation::ADDK || user->operation == LiftedOperation::SUBK ||
                                     user->operation == LiftedOperation::MULK || user->operation == LiftedOperation::DIVK ||
                                     user->operation == LiftedOperation::IDIVK || user->operation == LiftedOperation::MODK ||
                                     user->operation == LiftedOperation::POWK || user->operation == LiftedOperation::SUBRK ||
                                     user->operation == LiftedOperation::DIVRK || user->operation == LiftedOperation::ANDK || user->operation == LiftedOperation::ORK;
        const bool logicalLeft = (user->operation == LiftedOperation::AND || user->operation == LiftedOperation::OR) && user->operands.size() > 2 &&
                                 user->operands[1].type == LiftedOperandType::Register && user->operands[1].value.reg == usedRef.regIndex &&
                                 user->operands[1].ssaVersion == usedRef.version;
        if (constantOperand || logicalLeft) {
            const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
            const auto defLine = function->LineAt(inst->instructionIndex), useLine = function->LineAt(user->instructionIndex);
            // a rebuilt call has a line of the helper's
            if (!defLine || !useLine || *defLine == *useLine || RebuiltResultFeedsLowerCall(inst, true))
                return !InliningReordersEffect(inst, user);
        }
        ExplainKeep(inst, "call consumer is not an inlineable operation", user);
    } else {
        ExplainKeep(inst, "call result has multiple distinct consumers");
    }
    return false;
}

// A value passed to a rebuilt call that lands below the value's register: the inlined body read it from above its own
// target, so it was a temporary of that expression. `adjacent` also requires nothing but that call's frame setup between.
bool ASTLifter::RebuiltResultFeedsLowerCall(const LiftedInstruction *copy, bool adjacent) const {
    const auto &calls = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    const auto rebuilt = [&](const LiftedInstruction *instruction) {
        return instruction && static_cast<size_t>(instruction->instructionIndex) < calls.size() && calls[instruction->instructionIndex] >= 0;
    };
    const auto soleUserOf = [&](const LiftedInstruction *instruction) -> const LiftedInstruction * {
        const auto defs = m_defsByInstruction.find(instruction);
        return defs != m_defsByInstruction.end() && defs->second.size() == 1 ? SoleUser(defs->second.front()) : nullptr;
    };
    if (adjacent && !rebuilt(copy))
        return false;
    const auto *argument = soleUserOf(copy);
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    // consumed straight away by work that writes lower, the result was that expression's temporary
    const bool consumedByCall = argument && (argument->operation == LiftedOperation::CALL || argument->operation == LiftedOperation::CALLFB);
    if (adjacent && argument && !rebuilt(argument) && argument->operation != LiftedOperation::MOVE && argument->instructionIndex > copy->instructionIndex &&
        !argument->operands.empty() && argument->operands[0].type == LiftedOperandType::Register &&
        (consumedByCall || SSABuilder::GetRegisterAccess(*argument, 0) == AccessType::Write) && argument->operands[0].value.reg < copy->operands[0].value.reg) {
        // a call's later arguments load above the copy, each into its own slot
        return std::all_of(instructions.begin() + copy->instructionIndex + 1, instructions.begin() + argument->instructionIndex, [&](const LiftedInstruction &between) {
            if (between.operation == LiftedOperation::NOP)
                return true;
            if (!consumedByCall || between.operands.empty() || between.operands[0].type != LiftedOperandType::Register ||
                between.operands[0].value.reg <= copy->operands[0].value.reg || SSABuilder::GetRegisterAccess(between, 0) != AccessType::Write)
                return false;
            for (const LiftedInstruction *current = &between; current;) {
                const auto *reader = soleUserOf(current);
                if (reader == argument)
                    return m_defsByInstruction.at(current).front().regIndex > copy->operands[0].value.reg;
                current = reader && reader->instructionIndex > current->instructionIndex && reader->instructionIndex < argument->instructionIndex ? reader : nullptr;
            }
            return false;
        });
    }
    if (!rebuilt(argument) || argument->operation != LiftedOperation::MOVE || argument->instructionIndex <= copy->instructionIndex)
        return false;
    // only what sets up the consuming call may run in between: its frame, and arguments made above the copy
    const int32_t frame = calls[argument->instructionIndex];
    const auto setsUp = [&](const LiftedInstruction &between) {
        for (const LiftedInstruction *current = &between; calls[current->instructionIndex] != frame;) {
            const auto *reader = soleUserOf(current);
            if (!reader || reader->instructionIndex <= current->instructionIndex ||
                m_defsByInstruction.at(current).front().regIndex <= copy->operands[0].value.reg)
                return false;
            current = reader;
        }
        return true;
    };
    for (int32_t at = copy->instructionIndex + 1; adjacent && at < argument->instructionIndex; ++at)
        if (instructions[at].operation != LiftedOperation::NOP && !setsUp(instructions[at]))
            return false;
    const auto *call = soleUserOf(argument);
    if (!rebuilt(call) || (call->operation != LiftedOperation::CALL && call->operation != LiftedOperation::CALLFB))
        return false;
    int32_t target = call->operands[0].value.reg;
    if (const auto defs = m_defsByInstruction.find(call); defs != m_defsByInstruction.end())
        for (const auto &result : defs->second)
            if (const auto *landing = SoleUser(result); rebuilt(landing) && landing->operation == LiftedOperation::MOVE)
                target = (std::min)(target, static_cast<int32_t>(landing->operands[0].value.reg));
    return target < copy->operands[0].value.reg;
}

bool ASTLifter::InlinesCopy(const LiftedInstruction *inst) {
    const bool consumedByPhi = inst->operands[0].type == LiftedOperandType::Register &&
                               m_phiConsumers.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion});
    // A shuffled allocator routes a parameter or literal through scratch registers that are overwritten
    // before the consumer; SSA versions keep the value valid, so the chain itself inlines to the source.
    // Multi-use relays are safe too since parameters and literals render without effects.
    if (m_registersShuffled && !consumedByPhi && inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::Register) {
        const LiftedInstruction *first = inst, *origin = nullptr;
        for (int hops = 0; hops < 32; ++hops) {
            origin = m_currentFunction->GetDefinition(first->operands[1]);
            if (!origin || origin->operation != LiftedOperation::MOVE || origin->operands.size() < 2 || origin->operands[1].type != LiftedOperandType::Register)
                break;
            // one that stays a local is read by its own name
            if (const auto decided = m_shouldInlineMemo.find(origin); decided != m_shouldInlineMemo.end() && !decided->second)
                break;
            first = origin;
        }
        const auto &source = first->operands[1];
        const bool literal = origin && origin->operation == LiftedOperation::LOAD && origin->operands.size() > 1 &&
                             origin->operands[1].type != LiftedOperandType::Register;
        if (literal && ShouldInline(origin))
            return true;
        if (literal || (source.ssaVersion == 0 && IsParameterRegister(source.value.reg))) {
            const auto name = m_currentFunction->GetVarName(source.value.reg, source.ssaVersion);
            const auto takesName = [&](const SSARef &ref) {
                return ref.regIndex == source.value.reg && ref.version != source.ssaVersion && m_currentFunction->GetVarName(ref.regIndex, ref.version) == name;
            };
            const auto renames = [&](const LiftedInstruction &at) {
                const auto defs = m_defsByInstruction.find(&at);
                return defs != m_defsByInstruction.end() && std::ranges::any_of(defs->second, takesName) && !ShouldInline(&at);
            };
            const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
            return users == m_currentFunction->users.end() || std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                       return user->operation == LiftedOperation::PHI || user->operation == LiftedOperation::FORGLOOP || !ChangedOnPath(first, user, renames);
                   });
        }
    }
    if (!SingleUse(inst) || consumedByPhi)
        return false;
    // AND/OR read both registers eagerly: a call copied into the right side of `a or b` would only run when needed
    if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
        user && (user->operation == LiftedOperation::AND || user->operation == LiftedOperation::OR) && user->operands.size() > 2 &&
        user->operands[2].value.reg == inst->operands[0].value.reg && user->operands[2].ssaVersion == inst->operands[0].ssaVersion &&
        inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::Register)
        if (const auto *copied = m_currentFunction->GetDefinition(inst->operands[1]); copied && ShouldInline(copied) && TreeRunsCode(copied, true))
            return false;
    if (RebuiltResultFeedsLowerCall(inst, true))
        return true;
    // registers are allocated as a stack, so a copy into a lower register writes a live local: `x = value`
    if (!m_registersShuffled && inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::Register &&
        inst->operands[0].value.reg < inst->operands[1].value.reg) {
        // a rebuilt call's result landing where its inlined body left it, then read from above, held that register as a local
        if (const auto &calls = m_currentFunction->lpLiftedFunction->recoveredCallAt;
            static_cast<size_t>(inst->instructionIndex) < calls.size() && calls[inst->instructionIndex] >= 0)
            if (const auto *user = SoleUser({static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion})) {
                if (FillsFrameOf(*user, inst->operands[0].value.reg))
                    return true;
                if (user->operation == LiftedOperation::MOVE && user->operands[0].value.reg > inst->operands[0].value.reg) {
                    // a register at or above a pending list store's slots is that constructor's temporary, never a local
                    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
                    const int32_t reg = inst->operands[0].value.reg;
                    for (size_t k = static_cast<size_t>(user->instructionIndex) + 1; k < instructions.size() && BlockOf(&instructions[k]) == BlockOf(inst); ++k) {
                        const auto &list = instructions[k];
                        if (list.operation != LiftedOperation::SETLIST || list.operands.size() < 3 || list.operands[1].type != LiftedOperandType::Register)
                            continue;
                        const auto *table = m_currentFunction->GetDefinition(list.operands[0]);
                        if (table && table->instructionIndex < inst->instructionIndex && list.operands[1].value.reg <= reg)
                            return true;
                    }
                    m_heldRegisterDefs.insert(inst);
                } else if (const auto *call = m_currentFunction->GetDefinition(inst->operands[1]);
                           user->operation != LiftedOperation::MOVE && call && calls[call->instructionIndex] == calls[inst->instructionIndex] &&
                           user->instructionIndex > inst->instructionIndex) {
                    // landing in the register its inlined body wrote, consumed right away: the call's own temporary; the reader's
                    // later slots may load above it first
                    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
                    const auto feedsUser = [&](const LiftedInstruction &between) {
                        if (between.operation == LiftedOperation::NOP)
                            return true;
                        if (between.operands.empty() || between.operands[0].type != LiftedOperandType::Register ||
                            between.operands[0].value.reg <= inst->operands[0].value.reg || SSABuilder::GetRegisterAccess(between, 0) == AccessType::Read)
                            return false;
                        for (const LiftedInstruction *current = &between; current;) {
                            const auto defs = m_defsByInstruction.find(current);
                            if (defs == m_defsByInstruction.end() || defs->second.size() != 1 || defs->second.front().regIndex <= inst->operands[0].value.reg)
                                return false;
                            const auto *reader = SoleUser(defs->second.front());
                            if (reader == user)
                                return true;
                            current = reader && reader->instructionIndex > current->instructionIndex && reader->instructionIndex < user->instructionIndex ? reader : nullptr;
                        }
                        return false;
                    };
                    if (std::all_of(instructions.begin() + inst->instructionIndex + 1, instructions.begin() + user->instructionIndex, feedsUser))
                        return true;
                }
            }
        return false;
    }

    const SSARef defRef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
    const auto usersIt = m_currentFunction->users.find(defRef);
    if (inst->operands.size() < 2 || inst->operands[1].type != LiftedOperandType::Register || usersIt == m_currentFunction->users.end())
        return true;

    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const int sourceReg = inst->operands[1].value.reg;
    const auto materialized = [&](const LiftedInstruction *copy) {
        const auto decided = m_shouldInlineMemo.find(copy);
        return decided != m_shouldInlineMemo.end() && !decided->second;
    };
    const auto overwrites = [&](const LiftedInstruction &at) {
        const auto defs = m_defsByInstruction.find(&at);
        return defs != m_defsByInstruction.end() && std::ranges::any_of(defs->second, [&](const SSARef &ref) { return ref.regIndex == sourceReg; });
    };
    const LiftedInstruction *checked = nullptr;
    for (const LiftedInstruction *user : usersIt->second) {
        // a loop's latch only reuses the register its prep read
        if (user == checked || user->operation == LiftedOperation::FORGLOOP || (user->operation == LiftedOperation::PHI && !m_livePhis.contains(user)))
            continue;
        checked = user;
        // a copy of this copy renders where its own reader does, unless it is already known to stay a local
        const LiftedInstruction *reader = user;
        for (int hops = 0; hops < 64 && reader->operation == LiftedOperation::MOVE && reader != inst && !materialized(reader); ++hops) {
            const auto next = m_currentFunction->users.find({static_cast<uint8_t>(reader->operands[0].value.reg), reader->operands[0].ssaVersion});
            if (next == m_currentFunction->users.end() || next->second.size() != 1 || next->second.front()->operation == LiftedOperation::PHI)
                break;
            reader = next->second.front();
        }
        const bool straight = BlockOf(reader) == BlockOf(inst) ? reader->instructionIndex > inst->instructionIndex : RunsStraightInto(inst, reader);
        if (!straight) {
            if (ChangedOnPath(inst, reader, overwrites))
                return false;
            continue;
        }
        for (int32_t k = m_nextDefinitionInstruction[inst->instructionIndex + 1]; k < reader->instructionIndex; k = m_nextDefinitionInstruction[k + 1])
            if (overwrites(instructions[k]))
                return false;
    }
    return true;
}

const LiftedInstruction *ASTLifter::OnlyUser(const SSARef &ref) const {
    const auto *user = SoleUser(ref);
    if (!user || m_currentFunction->users.at(ref).size() == 1)
        return user;
    if (user->operation != LiftedOperation::SETLIST)
        return nullptr;
    return std::ranges::any_of(SetListElements(*user), [&](const LiftedOperand &element) { return IsDiamondBoolLoad(element); }) ? user : nullptr;
}

bool ASTLifter::InlinesValue(const LiftedInstruction *inst) {
    const bool singleUse = SingleUse(inst);
    // Keep raising operations at their original position so error order matches bytecode evaluation.
    bool raises = inst->operation == LiftedOperation::NOT ||
                  (CanOperationRaise(inst->operation) && SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write);
    if (inst->operation == LiftedOperation::AND || inst->operation == LiftedOperation::ANDK || inst->operation == LiftedOperation::OR ||
        inst->operation == LiftedOperation::ORK)
        for (size_t i = 1; !raises && i < inst->operands.size(); ++i) {
            const auto *input = inst->operands[i].type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(inst->operands[i]) : nullptr;
            raises = input && ShouldInline(input) && TreeRunsCode(input, true);
        }
    if (raises && inst->operands[0].type == LiftedOperandType::Register && singleUse) {
        const SSARef ref{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
        const auto *user = OnlyUser(ref);
        if (const auto *setList = SoleUser(ref); !user && setList && setList->operation == LiftedOperation::SETLIST)
            user = setList;
        if (!user) {
            ExplainKeep(inst, "raising expression has no unique terminal consumer");
            return false;
        }
        if (InliningReordersEffect(inst, user))
            return false;
    }

    // AND/OR read both registers eagerly; as the right side of `a or b` the value would only run when needed
    if (singleUse && inst->operands[0].type == LiftedOperandType::Register && (raises || (inst->operation == LiftedOperation::GETIMPORT && RunsCode(*inst)))) {
        const SSARef ref{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion};
        const auto *user = OnlyUser(ref);
        if (user && (user->operation == LiftedOperation::AND || user->operation == LiftedOperation::OR) && user->operands.size() > 2 &&
            user->operands[2].value.reg == ref.regIndex && user->operands[2].ssaVersion == ref.version)
            return false;
    }

    const auto rewritesOwnRegister = [&] {
        if (inst->operation != LiftedOperation::LOAD || inst->operands[0].type != LiftedOperandType::Register)
            return false;
        const auto users = m_currentFunction->users.find({inst->operands[0].value.reg, inst->operands[0].ssaVersion});
        return users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                   return !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register &&
                          user->operands[0].value.reg == inst->operands[0].value.reg && SSABuilder::GetRegisterAccess(*user, 0) == AccessType::Write;
               });
    };
    if ((!raises || singleUse) && m_currentFunction->IsSimpleOrConstant(inst->operands[0]) &&
        !(inst->operands[0].type == LiftedOperandType::Register &&
          m_phiConsumers.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion})) &&
        inst->operands[0].ssaVersion != 1 /* the first version declares the local */ && !rewritesOwnRegister())
        return true;

    // a constant may be read at every use unless a reader rewrites its register (`x = x + 1` needs the declaration)
    if (inst->operation == LiftedOperation::LOAD && inst->operands.size() >= 2 && inst->operands[0].type == LiftedOperandType::Register &&
        !m_phiConsumers.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion})) {
        const auto vt = inst->operands[1].type;
        const bool isPureConst = vt == LiftedOperandType::ImmediateConstant || vt == LiftedOperandType::ImmediateInteger ||
                                 vt == LiftedOperandType::ImmediateBool || vt == LiftedOperandType::ImmediateNil;
        if (isPureConst) {
            const uint8_t reg = inst->operands[0].value.reg;
            const auto users = m_currentFunction->users.find({reg, inst->operands[0].ssaVersion});
            const bool selfReassigned =
                users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                    return !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register && user->operands[0].value.reg == reg;
                });
            // a reader followed by an assignment that merges reads a variable: `result = f(result)`; an expression temp
            // written below its operands never merges
            const bool readThenAssigned = m_assignedRegisters.contains(reg) && users != m_currentFunction->users.end() &&
                                          std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                                              const int block = BlockOf(user);
                                              if (block < 0)
                                                  return false;
                                              // the register's next write decides
                                              for (const auto *next = user + 1; next <= m_currentFunction->basicBlocks[block].lpTail; ++next)
                                                  if (!next->operands.empty() && next->operands[0].type == LiftedOperandType::Register &&
                                                      next->operands[0].value.reg == reg && SSABuilder::GetRegisterAccess(*next, 0) == AccessType::Write)
                                                      return AssignedLocal(*next) == reg &&
                                                             m_phiConsumers.contains({static_cast<uint8_t>(reg), next->operands[0].ssaVersion});
                                              return false;
                                          });
            const bool declaresUnreadLocal = (users == m_currentFunction->users.end() || users->second.empty()) && BeginsDebugLocal(*inst, reg);
            if (!selfReassigned && !readThenAssigned && !declaresUnreadLocal)
                return true;
        }
    }

    if (singleUse) {
        if (inst->operands[0].type == LiftedOperandType::Register &&
            m_phiConsumers.contains({inst->operands[0].value.reg, inst->operands[0].ssaVersion}))
            return false;
        if (inst->operation == LiftedOperation::NEWCLOSURE || inst->operation == LiftedOperation::DUPCLOSURE)
            return false;
        const SSARef ref{inst->operands[0].value.reg, inst->operands[0].ssaVersion};
        const auto *user = OnlyUser(ref);
        // a raising value already passed InliningReordersEffect above
        if (user && !raises && InputRebound(inst, user, -1, false))
            return false;
        return true;
    }
    return false;
}

// True if `e` keeps its evaluation at its own position instead of inlining into a use, so moving
// another def across it reorders effects or throws.
bool ASTLifter::StaysAsStatement(const LiftedInstruction *e) {
    switch (e->operation) {
    case LiftedOperation::SETGLOBAL:
    case LiftedOperation::SETUPVAL:
    case LiftedOperation::SETUDATAKS:
        return true;
    case LiftedOperation::SETTABLE:
    case LiftedOperation::SETTABLEKS:
    case LiftedOperation::SETTABLEN:
    case LiftedOperation::SETLIST:
        // a store into a fresh constructor folds into its `{ ... }` literal
        return !StoreTargetsFreshTable(e);
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
        return !ShouldInline(e);
    case LiftedOperation::NAMECALL:
    case LiftedOperation::NAMECALLUDATA: {
        // NAMECALL executes with its following CALL.
        const auto &insts = m_currentFunction->lpLiftedFunction->instructions;
        for (int32_t j = e->instructionIndex + 1; j < static_cast<int32_t>(insts.size()); ++j) {
            const auto op = insts[j].operation;
            if (op == LiftedOperation::NOP)
                continue;
            if (op == LiftedOperation::CALL || op == LiftedOperation::CALLFB)
                return !ShouldInline(&insts[j]);
            break;
        }
        return false;
    }
    case LiftedOperation::NEWTABLE:
    case LiftedOperation::DUPTABLE:
        // building a spilled constructor can raise at its own position
        return !ShouldInline(e);
    default:
        // `not f()` and `f() or 1` run the call printed inside them
        return !ShouldInline(e) && TreeRunsCode(e);
    }
}

void ASTLifter::DeferIntoCondition(
    const LiftedInstruction &def, const SSARef &value, const LiftedInstruction *reader,
    std::vector<std::pair<LiftedOperand, const LiftedInstruction *>> &pending
) {
    // a write to a by-reference captured local is an assignment to the shared cell, not a value to fold into the test
    if (def.operands.empty() || def.operands[0].type != LiftedOperandType::Register || m_referenceCapturedValues.contains(value))
        return;
    // an expression keeps one result, so several were bound to locals
    const size_t count = def.operation == LiftedOperation::GETVARARGS ? 1 : 2;
    if ((count == 1 || def.operation == LiftedOperation::CALL || def.operation == LiftedOperation::CALLFB) && def.operands.size() > count &&
        def.operands[count].value.imm.n > 2)
        return;
    // a function the test calls by a copy has a name; one that is the test itself has none
    if ((def.operation == LiftedOperation::NEWCLOSURE || def.operation == LiftedOperation::DUPCLOSURE) && !ShouldInline(&def) &&
        reader != m_currentFunction->basicBlocks[BlockOf(reader)].lpTail)
        return;
    const auto users = m_currentFunction->users.find(value);
    // a constructor that inlines renders with its population stores at its one reader
    const bool constructor = (def.operation == LiftedOperation::NEWTABLE || def.operation == LiftedOperation::DUPTABLE) && ShouldInline(&def);
    if (users == m_currentFunction->users.end() || ValueReader(value) != reader ||
        (!constructor && !std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == reader || IsFastCall(user->operation); })))
        return;
    if (std::ranges::count_if(
            reader->operands,
            [&](const LiftedOperand &operand) {
                return operand.type == LiftedOperandType::Register && operand.value.reg == value.regIndex && operand.ssaVersion == value.version;
            }
        ) > 1 ||
        InliningReordersEffect(&def, reader) || ReadLocationChanged(&def) || !m_deferToConditionInline.insert(&def).second)
        return;

    for (size_t operandIndex = 1; operandIndex < def.operands.size(); ++operandIndex)
        pending.emplace_back(def.operands[operandIndex], &def);
    if (constructor)
        for (const auto *store : users->second) {
            if (store == reader || IsFastCall(store->operation))
                continue;
            if (store->operation == LiftedOperation::SETLIST) {
                for (const auto &element : SetListElements(*store))
                    pending.emplace_back(element, store);
                continue;
            }
            pending.emplace_back(store->operands[0], store);
            if (store->operation == LiftedOperation::SETTABLE && store->operands.size() > 2)
                pending.emplace_back(store->operands[2], store);
        }

    if ((def.operation != LiftedOperation::CALL && def.operation != LiftedOperation::CALLFB) || def.operands.empty() ||
        !m_currentFunction->implicitUses.contains(&def))
        return;
    pending.emplace_back(def.operands[0], &def);
    for (const auto &argument : CallArguments(def))
        pending.emplace_back(argument, &def);
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto index = def.instructionIndex;
    if (index >= 2 && instructions[index - 2].operation == LiftedOperation::NAMECALL && instructions[index - 2].operands.size() > 1 &&
        instructions[index - 2].operands[0].value.reg == def.operands[0].value.reg && BlockOf(&instructions[index - 2]) == BlockOf(&def) &&
        !InliningReordersEffect(&instructions[index - 2], &def)) {
        m_deferToConditionInline.insert(&instructions[index - 2]);
        pending.emplace_back(instructions[index - 2].operands[1], &instructions[index - 2]);
    }
}

const ASTLifter::PhiIndex &ASTLifter::Phis() {
    if (m_phiIndexOf == m_currentFunction)
        return m_phiIndex;
    m_phiIndex = {};
    for (const auto &block : m_currentFunction->basicBlocks)
        for (const auto &phi : block.phiNodes) {
            m_phiIndex.blockOf.emplace(&phi, block.dwBlockId);
            if (phi.operands.empty())
                continue;
            m_phiIndex.byOutput[phi.operands[0].value.reg].emplace_back(block.dwBlockId, &phi);
            for (size_t k = 1; k < phi.operands.size(); ++k) {
                auto &readers = m_phiIndex.byInput[{phi.operands[k].value.reg, phi.operands[k].ssaVersion}];
                if (readers.empty() || readers.back() != &phi)
                    readers.push_back(&phi);
            }
        }
    m_phiIndexOf = m_currentFunction;
    return m_phiIndex;
}

bool ASTLifter::MergeSpansWrite(uint8_t reg, int32_t here) {
    if (m_mergeSpansOf != m_currentFunction) {
        m_mergeSpans.clear();
        m_mergeSpansOf = m_currentFunction;
    }
    EnsureDominatorIntervals();
    constexpr std::pair none{INT32_MAX, INT32_MIN};
    const auto widen = [](std::pair<int32_t, int32_t> &to, const std::pair<int32_t, int32_t> &by) {
        to = {(std::min)(to.first, by.first), (std::max)(to.second, by.second)};
    };
    const auto [found, fresh] = m_mergeSpans.try_emplace(reg);
    auto &spans = found->second;
    if (fresh) {
        std::vector<std::pair<int32_t, int32_t>> joins;
        const auto placeOf = [&](int32_t block) {
            return block >= 0 && static_cast<size_t>(block) < m_dominatorIntervals.size() ? m_dominatorIntervals[block].first : -1;
        };
        if (const auto merges = Phis().byOutput.find(reg); merges != Phis().byOutput.end())
            for (const auto &[_, phi] : merges->second) {
                if (!m_livePhis.contains(phi))
                    continue;
                // version 0 is the value a parameter enters with, and nothing in any other register
                std::vector<int32_t> values;
                for (size_t k = 1; k < phi->operands.size(); ++k)
                    if (const auto &input = phi->operands[k]; input.type == LiftedOperandType::Register && (input.ssaVersion != 0 || IsParameterRegister(reg)))
                        values.push_back(input.ssaVersion);
                std::ranges::sort(values);
                values.erase(std::ranges::unique(values).begin(), values.end());
                if (values.size() < 2)
                    continue;
                for (const int32_t version : values)
                    if (const auto *definition = m_currentFunction->GetDefinition({LiftedOperandType::Register, {reg}, version}))
                        joins.emplace_back(placeOf(DefinitionBlock(definition)), placeOf(DefinitionBlock(phi)));
            }
        std::ranges::sort(joins);
        const size_t size = std::bit_ceil((std::max)(joins.size(), size_t{1}));
        spans.joined.assign(2 * size, none);
        for (size_t at = 0; at < joins.size(); ++at) {
            spans.made.push_back(joins[at].first);
            spans.joined[size + at] = {joins[at].second, joins[at].second};
        }
        for (size_t node = size - 1; node > 0; --node) {
            spans.joined[node] = spans.joined[2 * node];
            widen(spans.joined[node], spans.joined[2 * node + 1]);
        }
    }
    if (here < 0 || static_cast<size_t>(here) >= m_dominatorIntervals.size())
        return false;
    const auto [enter, leave] = m_dominatorIntervals[here];
    const size_t size = spans.joined.size() / 2;
    auto joined = none;
    for (size_t low = size + (std::ranges::lower_bound(spans.made, enter) - spans.made.begin()),
                high = size + (std::ranges::upper_bound(spans.made, leave) - spans.made.begin());
         low < high; low /= 2, high /= 2) {
        if (low % 2)
            widen(joined, spans.joined[low++]);
        if (high % 2)
            widen(joined, spans.joined[--high]);
    }
    return joined.first <= joined.second && (joined.first <= enter || joined.second > leave);
}

bool ASTLifter::DominatesMerges(const LiftedInstruction &def, const LiftedOperand &value) {
    const int32_t home = BlockOf(&def);
    if (home < 0)
        return false;
    if (!m_phiConsumers.contains({static_cast<uint8_t>(value.value.reg), value.ssaVersion}))
        return true;
    if (!m_dominators)
        m_dominators = AnalyzeDenominators(*m_currentFunction);
    const auto &dominators = *m_dominators;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (m_phiMergeBlocksOf != m_currentFunction) {
        m_phiMergeBlocks.clear();
        for (size_t id = 0; id < blocks.size(); ++id)
            for (const auto &phi : blocks[id].phiNodes)
                for (auto input = phi.operands.begin() + (phi.operands.empty() ? 0 : 1); input != phi.operands.end(); ++input)
                    if (input->type == LiftedOperandType::Register) {
                        auto &merges = m_phiMergeBlocks[{input->value.reg, input->ssaVersion}];
                        if (merges.empty() || merges.back() != static_cast<int32_t>(id))
                            merges.push_back(static_cast<int32_t>(id));
                    }
        m_phiMergeBlocksOf = m_currentFunction;
    }
    const auto merging = m_phiMergeBlocks.find({static_cast<uint8_t>(value.value.reg), value.ssaVersion});
    if (merging == m_phiMergeBlocks.end())
        return true;
    for (const int32_t id : merging->second) {
        int32_t cursor = id;
        while (cursor != -1 && cursor != home) {
            const auto it = dominators.find(cursor);
            cursor = it == dominators.end() ? -1 : it->second.idom;
        }
        if (cursor != home)
            return false;
    }
    return true;
}

bool ASTLifter::RendersInline(const LiftedInstruction *inst) {
    if (IsFastCall(inst->operation))
        return true;
    if (IsTableStore(*inst) && StoreTargetsFreshTable(inst)) {
        const auto *table = m_currentFunction->GetDefinition(StoredTable(*inst));
        return table && ShouldInline(table);
    }
    return ShouldInline(inst);
}

// True if the value `e` produces only feeds table-constructor building, so it renders inside a `{ ... }` literal.
bool ASTLifter::IsConstructorElement(const LiftedInstruction *e) {
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const auto evaluate = [&](const LiftedInstruction *current) {
        if (current->operands.empty() || current->operands[0].type != LiftedOperandType::Register)
            return false;
        if (current->operation == LiftedOperation::NAMECALL || current->operation == LiftedOperation::NAMECALLUDATA) {
            for (int32_t i = current->instructionIndex + 1; i < static_cast<int32_t>(instructions.size()); ++i) {
                if (instructions[i].operation == LiftedOperation::NOP)
                    continue;
                const auto next = m_constructorElementMemo.find(&instructions[i]);
                return (instructions[i].operation == LiftedOperation::CALL || instructions[i].operation == LiftedOperation::CALLFB) &&
                       next != m_constructorElementMemo.end() && next->second;
            }
            return false;
        }

        const std::array fallback{SSARef{current->operands[0].value.reg, current->operands[0].ssaVersion}};
        std::span<const SSARef> refs(fallback);
        if (const auto defs = m_defsByInstruction.find(current); defs != m_defsByInstruction.end())
            refs = defs->second;

        bool found = false;
        for (const auto &ref : refs) {
            const auto users = m_currentFunction->users.find(ref);
            if (users == m_currentFunction->users.end() || users->second.empty())
                continue;
            found = true;
            for (const auto *user : users->second) {
                if (user->operation == LiftedOperation::SETLIST) {
                    const auto *tableDef = user->operands.empty() ? nullptr : m_currentFunction->GetDefinition(user->operands[0]);
                    if (tableDef && tableDef->instructionIndex < current->instructionIndex)
                        continue;
                    return false;
                }
                if (user->instructionIndex > current->instructionIndex &&
                    (user->operation == LiftedOperation::CALL || user->operation == LiftedOperation::CALLFB || m_defsByInstruction.contains(user))) {
                    const auto next = m_constructorElementMemo.find(user);
                    if (next != m_constructorElementMemo.end() && next->second)
                        continue;
                }
                if ((user->operation == LiftedOperation::SETTABLE || user->operation == LiftedOperation::SETTABLEKS ||
                     user->operation == LiftedOperation::SETTABLEN) &&
                    StoreTargetsFreshTable(user)) {
                    const auto *tableDef = user->operands.size() > 1 ? m_currentFunction->GetDefinition(user->operands[1]) : nullptr;
                    if (tableDef && tableDef->instructionIndex < current->instructionIndex)
                        continue;
                }
                return false;
            }
        }
        return found;
    };

    // only calls and definitions are asked about for a later instruction's answer, so only they are settled up front
    if (m_constructorElementMemo.empty()) {
        m_constructorElementMemo.reserve(instructions.size());
        for (auto it = instructions.rbegin(); it != instructions.rend(); ++it)
            if (it->operation == LiftedOperation::CALL || it->operation == LiftedOperation::CALLFB || m_defsByInstruction.contains(&*it))
                m_constructorElementMemo.emplace(&*it, evaluate(&*it));
    }
    if (const auto *known = m_constructorElementMemo.find(e))
        return known->second;
    const bool result = evaluate(e);
    m_constructorElementMemo.emplace(e, result);
    return result;
}

// True if a store fills a fresh NEWTABLE/DUPTABLE constructor rather than mutating an existing table.
bool ASTLifter::StoreTargetsFreshTable(const LiftedInstruction *e) {
    const size_t tableOp = (e->operation == LiftedOperation::SETLIST) ? 0 : 1;
    if (e->operands.size() <= tableOp || e->operands[tableOp].type != LiftedOperandType::Register)
        return false;
    const auto *def = m_currentFunction->GetDefinition(e->operands[tableOp]);
    return def && (def->operation == LiftedOperation::NEWTABLE || def->operation == LiftedOperation::DUPTABLE) && !UnrolledStore(e, def);
}

// An unrolled loop body leaves its copies' integer-key stores on one line below the table and the loop header.
bool ASTLifter::UnrolledStore(const LiftedInstruction *store, const LiftedInstruction *table) {
    if (store->operation != LiftedOperation::SETTABLEN)
        return false;
    const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
    auto [entry, inserted] = m_unrolledStoreLines.try_emplace(table);
    if (inserted) {
        const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(table->operands[0].value.reg), table->operands[0].ssaVersion});
        const auto tableLine = function->LineAt(table->instructionIndex);
        boost::unordered_flat_set<int32_t> seen;
        if (users != m_currentFunction->users.end() && tableLine)
            for (const auto *user : users->second)
                if (user->operation == LiftedOperation::SETTABLEN)
                    if (const auto line = function->LineAt(user->instructionIndex); line && *line > *tableLine + 1 && !seen.insert(*line).second)
                        entry->second.insert(*line);
    }
    const auto line = function->LineAt(store->instructionIndex);
    return line && entry->second.contains(*line);
}

const ASTLifter::ValueReads &ASTLifter::CollectReads(const LiftedInstruction *def) {
    const auto [entry, inserted] = m_valueReads.try_emplace(def);
    if (!inserted)
        return entry->second;
    auto &reads = entry->second;
    auto &pending = m_valueReadPending;
    auto &seen = m_valueReadSeen;
    pending.clear();
    seen.clear();
    pending.emplace_back(def, false);
    seen.insert(def);
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    // ponytail: per-definition bounds; a builder chain of ~150 calls still fits, and what sits in constructors counts apart
    constexpr size_t kMaxReads = 512, kMaxMemberReads = 65536;
    size_t members = 0;
    while (!pending.empty() && reads.registers.size() - members < kMaxReads && members < kMaxMemberReads) {
        const auto [reader, inConstructor] = pending.back();
        pending.pop_back();
        if (reader->operation == LiftedOperation::GETGLOBAL && reader->operands.size() > 1)
            reads.globals.insert(reader->operands[1].value.imm.n);
        else if (reader->operation == LiftedOperation::GETUPVAL && reader->operands.size() > 1)
            reads.upvalues.insert(reader->operands[1].value.imm.n);
        // a call reads its arguments R(A+1).. as implicit uses, not operands
        auto &inputs = m_valueReadInputs;
        inputs.clear();
        for (size_t i = 0; i < reader->operands.size(); ++i) {
            const auto access = SSABuilder::GetRegisterAccess(*reader, i);
            if (reader->operands[i].type == LiftedOperandType::Register && (access == AccessType::Read || access == AccessType::ReadWrite))
                inputs.push_back({reader->operands[i], reader->instructionIndex});
        }
        if (IsCall(*reader) && !reader->operands.empty())
            if (const auto implicit = m_currentFunction->implicitUses.find(reader); implicit != m_currentFunction->implicitUses.end())
                for (size_t k = 0; k < implicit->second.size(); ++k) {
                    LiftedOperand argument{};
                    argument.type = LiftedOperandType::Register;
                    argument.value.reg = static_cast<uint8_t>(reader->operands[0].value.reg + 1 + k);
                    argument.ssaVersion = implicit->second[k];
                    inputs.push_back({argument, reader->instructionIndex});
                }
        // CONCAT reads the whole range B..C; the registers between its operands are implicit uses
        if (reader->operation == LiftedOperation::CONCAT && reader->operands.size() > 1)
            if (const auto implicit = m_currentFunction->implicitUses.find(reader); implicit != m_currentFunction->implicitUses.end())
                for (size_t k = 1; k + 1 < implicit->second.size(); ++k) {
                    LiftedOperand piece{};
                    piece.type = LiftedOperandType::Register;
                    piece.value.reg = static_cast<uint8_t>(reader->operands[1].value.reg + k);
                    piece.ssaVersion = implicit->second[k];
                    inputs.push_back({piece, reader->instructionIndex});
                }
        // a constructor's members render inside it
        if (BuildsTable(*reader) && reader->operands[0].type == LiftedOperandType::Register)
            if (const auto users = m_currentFunction->users.find(SSARef{reader->operands[0].value.reg, reader->operands[0].ssaVersion});
                users != m_currentFunction->users.end()) {
                const LiftedInstruction *filled = nullptr;
                for (const LiftedInstruction *store : users->second) {
                    if (store == filled || !IsTableStore(*store) || store->operands.size() < 2 || !SameRegisterValue(StoredTable(*store), reader->operands[0]))
                        continue;
                    filled = store;
                    if (store->operation == LiftedOperation::SETLIST) {
                        for (const auto &element : SetListElements(*store))
                            inputs.push_back({element, store->instructionIndex});
                        continue;
                    }
                    if (store->operands[0].type == LiftedOperandType::Register)
                        inputs.push_back({store->operands[0], store->instructionIndex});
                    if (store->operation == LiftedOperation::SETTABLE && store->operands.size() > 2 && store->operands[2].type == LiftedOperandType::Register)
                        inputs.push_back({store->operands[2], store->instructionIndex});
                }
            }
        for (const auto &[input, at] : inputs) {
            const auto *inputDef = m_currentFunction->GetDefinition(input);
            // an input already decided as materialized renders as its local's name, so its own reads stay put
            const auto decided = inputDef ? m_shouldInlineMemo.find(inputDef) : m_shouldInlineMemo.end();
            const bool member = inConstructor || at != reader->instructionIndex;
            // a constant stored straight into a constructor names nothing
            if (at != reader->instructionIndex && inputDef && inputDef->operation == LiftedOperation::LOAD && inputDef->operands.size() > 1 &&
                inputDef->operands[1].type != LiftedOperandType::Register && (decided == m_shouldInlineMemo.end() || decided->second))
                continue;
            reads.registers.push_back({input, at});
            members += member;
            if (reader == def)
                reads.directRegisters = reads.registers.size();
            if (m_referenceCapturedValues.contains({input.value.reg, input.ssaVersion})) {
                const auto first = m_firstReferenceCapture.find(static_cast<uint8_t>(input.value.reg));
                const int32_t block = BlockOf(at == reader->instructionIndex ? reader : &instructions[static_cast<size_t>(at)]);
                // a read ahead of the cell only stays put if every use of the value also precedes the closure that can rewrite it
                const auto usedPastCapture = [&] {
                    const auto defs = m_defsByInstruction.find(def);
                    if (defs == m_defsByInstruction.end())
                        return false;
                    return std::ranges::any_of(defs->second, [&](const SSARef &result) {
                        const auto users = m_currentFunction->users.find(result);
                        return users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                                   const int32_t userBlock = BlockOf(user);
                                   return user->operation == LiftedOperation::PHI || user->instructionIndex >= first->second || userBlock < 0 ||
                                          !m_loopsOfBlock[static_cast<size_t>(userBlock)].empty() || PastCapture(first->first, userBlock);
                               });
                    });
                };
                if (first == m_firstReferenceCapture.end() || at >= first->second || block < 0 || !m_loopsOfBlock[static_cast<size_t>(block)].empty() ||
                    PastCapture(first->first, block) || usedPastCapture()) {
                    reads.capturedLocal = true;
                    reads.sharedCell = reads.sharedCell || SharesCell({input.value.reg, input.ssaVersion});
                }
            }
            if (!inputDef || inputDef->operation == LiftedOperation::PHI || inputDef->instructionIndex >= (std::max)(def->instructionIndex, at))
                continue;
            // a store renders inside the constructor it fills, not around it
            if (at == reader->instructionIndex && IsTableStore(*reader) && BuildsTable(*inputDef) && reader->operands.size() > 1 &&
                SameRegisterValue(StoredTable(*reader), input))
                continue;
            // the shape of an undecided input stands in for "inlined here"; asking ShouldInline would recurse back into this check
            const bool inlines = decided != m_shouldInlineMemo.end()
                                     ? decided->second
                                     : m_currentFunction->IsSingleUse(input) || inputDef->operation == LiftedOperation::GETUPVAL ||
                                           (BuildsTable(*inputDef) && ValueReader({input.value.reg, input.ssaVersion})) ||
                                           (m_registersShuffled && inputDef->operation == LiftedOperation::MOVE);
            if (inlines && seen.insert(inputDef).second)
                pending.emplace_back(inputDef, member);
        }
    }
    reads.incomplete = !pending.empty();
    return reads;
}

// A table element read is a snapshot: `local top = items[1]` must stay `top` even after
// `items[1] = ...`. Register versions say nothing about table contents, so a store to the same
// table at the same key is the barrier that keeps the read from being inlined past it.
bool ASTLifter::ElementReadStored(const LiftedInstruction *def, const LiftedInstruction *use, int32_t skipIndex) {
    if (!def || !use || def->operands.size() < 2 || def->operands[1].type != LiftedOperandType::Register)
        return false;
    if (def->operation != LiftedOperation::GETTABLE && def->operation != LiftedOperation::GETTABLEKS && def->operation != LiftedOperation::GETTABLEN)
        return false;
    // The table's identity is its base binding (register + version); a field load resolves to its base.
    const auto tableRoot = [&](const LiftedOperand &operand, auto &&self, int depth) -> std::pair<int32_t, int32_t> {
        if (operand.type != LiftedOperandType::Register || depth > 6)
            return operand.type == LiftedOperandType::Register ? std::pair<int32_t, int32_t>{operand.value.reg, operand.ssaVersion}
                                                               : std::pair<int32_t, int32_t>{-1, -1};
        const auto *definition = m_currentFunction->GetDefinition(operand);
        if (definition &&
            (definition->operation == LiftedOperation::GETTABLE || definition->operation == LiftedOperation::GETTABLEKS ||
             definition->operation == LiftedOperation::GETTABLEN) &&
            definition->operands.size() > 1)
            return self(definition->operands[1], self, depth + 1);
        return definition ? std::pair<int32_t, int32_t>{operand.value.reg, operand.ssaVersion} : std::pair<int32_t, int32_t>{operand.value.reg, -1};
    };
    if (!m_currentFunction->GetDefinition(def->operands[1]))
        return false;
    const auto readRoot = tableRoot(def->operands[1], tableRoot, 0);

    // The key each access uses: the same register binding, or the same literal index/constant.
    const auto sameKey = [&](const LiftedInstruction &store) {
        switch (def->operation) {
        case LiftedOperation::GETTABLEN:
            return store.operation == LiftedOperation::SETTABLEN && store.operands.size() > 2 && def->operands.size() > 2 &&
                   store.operands[2].value.imm.n == def->operands[2].value.imm.n;
        case LiftedOperation::GETTABLEKS:
            return store.operation == LiftedOperation::SETTABLEKS && store.operands.size() > 2 && def->operands.size() > 2 &&
                   store.operands[2].value.imm.k == def->operands[2].value.imm.k;
        default:
            if (store.operation != LiftedOperation::SETTABLE || store.operands.size() < 3 || def->operands.size() < 3)
                return false;
            const auto &a = def->operands[2];
            const auto &b = store.operands[2];
            if (a.type != LiftedOperandType::Register || b.type != LiftedOperandType::Register)
                return a.type == b.type && a.ssaVersion == b.ssaVersion;
            return (a.value.reg == b.value.reg && a.ssaVersion == b.ssaVersion) ||
                   (!m_currentFunction->GetVarName(a.value.reg, a.ssaVersion).empty() &&
                    m_currentFunction->GetVarName(a.value.reg, a.ssaVersion) == m_currentFunction->GetVarName(b.value.reg, b.ssaVersion));
        }
    };

    const int32_t home = BlockOf(def);
    if (home < 0)
        return false;
    return ChangedOnPath(def, use, [&](const LiftedInstruction &inst) {
        if (inst.instructionIndex == skipIndex)
            return false;
        switch (inst.operation) {
        case LiftedOperation::SETTABLE:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETTABLEN:
            break;
        default:
            return false;
        }
        if (inst.operands.size() < 2 || inst.operands[1].type != LiftedOperandType::Register)
            return false;
        return tableRoot(inst.operands[1], tableRoot, 0) == readRoot && sameKey(inst);
    });
}

bool ASTLifter::InputRebound(const LiftedInstruction *def, const LiftedInstruction *use, int32_t skipIndex, bool sameRegister) {
    const auto &reads = CollectReads(def);
    if (reads.incomplete)
        return true;
    if (reads.registers.empty())
        return false;
    if (ElementReadStored(def, use, skipIndex)) {
        ExplainKeep(def, "an element read is stored over before its use", use, nullptr);
        return true;
    }
    const LiftedInstruction *barrier = nullptr;
    const bool rebound = ChangedOnPath(def, use, [&](const LiftedInstruction &inst) {
        if (inst.instructionIndex == skipIndex)
            return false;
        const auto outputs = m_defsByInstruction.find(&inst);
        if (outputs == m_defsByInstruction.end() || ShouldInline(&inst))
            return false;
        for (size_t n = 0; n < reads.registers.size(); ++n) {
            // what runs before a constructor's member is read leaves it the value it then holds
            if (inst.instructionIndex > def->instructionIndex && inst.instructionIndex < reads.registers[n].at)
                continue;
            const auto &input = reads.registers[n].operand;
            // An operand that inlines renders as its own expression, so its register's binding never
            // appears in the output and a same-named write elsewhere cannot be read through it. Without
            // this, sibling arguments of one call (each reusing the same scratch registers) look like
            // they overwrite each other's inputs and the whole argument run is forced to stay declared.
            // A merged (phi) value is excluded: it may still be declared and read by name even when its
            // if-expression form is what renders, so it keeps the ordinary rebinding check.
            if (const auto *inputDef = m_currentFunction->GetDefinition(input);
                inputDef && inputDef != def && inputDef->operation != LiftedOperation::PHI && ShouldInline(inputDef))
                continue;
            const auto inputName = m_currentFunction->GetVarName(input.value.reg, input.ssaVersion);
            const auto &reader = m_currentFunction->lpLiftedFunction->instructions[static_cast<size_t>(reads.registers[n].at)];
            const bool readAtUse = n >= reads.directRegisters && !IsTableStore(reader) && ShouldInline(&reader);
            for (const auto &output : outputs->second) {
                LiftedOperand written{};
                written.type = LiftedOperandType::Register;
                written.value.reg = output.regIndex;
                written.ssaVersion = output.version;
                // a reused register keeps its name, so a same-named assignment rebinds an operand read at the use;
                // inputs of operands that stay statements only matter through a phi-merged binding
                if (!sameRegister && n >= reads.directRegisters && !readAtUse && !m_phiConsumers.contains({written.value.reg, written.ssaVersion}))
                    continue;
                if ((sameRegister && output.regIndex == input.value.reg) || m_currentFunction->GetVarName(output.regIndex, output.version) == inputName) {
                    barrier = &inst;
                    return true;
                }
            }
        }
        return false;
    });
    if (rebound)
        ExplainKeep(def, "an input binding is overwritten before its use", use, barrier);
    return rebound;
}

bool ASTLifter::ReachAvoiding(std::vector<uint32_t> pending, bool forward, int32_t avoid, boost::unordered_flat_set<uint32_t> &seen) const {
    constexpr size_t kMaxBlocks = 512;
    const auto &blocks = m_currentFunction->basicBlocks;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        if (static_cast<int32_t>(id) == avoid || id >= blocks.size() || !seen.insert(id).second)
            continue;
        if (seen.size() > kMaxBlocks)
            return false;
        for (const uint32_t next : forward ? blocks[id].successors : blocks[id].predecessors)
            pending.push_back(next);
    }
    return true;
}

void ASTLifter::ComputeLoopBodies() {
    const auto &blocks = m_currentFunction->basicBlocks;
    m_closesBeforeReturnOf = nullptr;
    m_loopSpansOf = nullptr;
    m_loopsOfBlock.assign(blocks.size(), {});
    m_loopsAround.clear();
    m_writtenLoops.clear();
    // latches grouped by header in first-seen order, so one header's floods run back to back and share visited marks
    boost::unordered_flat_map<uint32_t, size_t> byHeader;
    std::vector<std::vector<uint32_t>> latchesByLoop;
    for (const auto &latch : blocks) {
        Fission::CheckDecompileDeadline();
        if (latch.bType == BlockType::LoopLatch)
            m_hasLoopLatch = true;
        if (latch.bType != BlockType::LoopLatch || !latch.loopHeader || *latch.loopHeader >= blocks.size())
            continue;
        const uint32_t header = *latch.loopHeader;
        const auto [it, fresh] = byHeader.try_emplace(header, m_loops.size());
        if (fresh) {
            m_loops.push_back({{}, {}, header, latch.dwBlockId});
            latchesByLoop.emplace_back();
        }
        latchesByLoop[it->second].push_back(latch.dwBlockId);
    }
    // seenBy[id] == loop index + 1 once that loop's flood reached the block
    std::vector<uint32_t> seenBy(m_loops.empty() ? 0 : blocks.size(), 0);
    for (size_t loopIndex = 0; loopIndex < m_loops.size(); ++loopIndex) {
        Fission::CheckDecompileDeadline();
        auto &loop = m_loops[loopIndex];
        const auto mark = static_cast<uint32_t>(loopIndex + 1);
        seenBy[loop.header] = mark;
        loop.members.push_back(loop.header);
        std::vector<uint32_t> pending;
        for (const uint32_t latch : latchesByLoop[loopIndex]) {
            pending.push_back(latch);
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (id >= blocks.size() || seenBy[id] == mark)
                    continue;
                seenBy[id] = mark;
                loop.members.push_back(id);
                for (const uint32_t previous : blocks[id].predecessors)
                    pending.push_back(previous);
            }
        }
    }
    // nested loops share members, so each block's writes are gathered once
    std::vector<std::bitset<256>> blockWrites;
    if (!m_loops.empty()) {
        blockWrites.resize(blocks.size());
        for (size_t id = 0; id < blocks.size(); ++id)
            for (const auto *instruction = blocks[id].lpHead; instruction && instruction <= blocks[id].lpTail; ++instruction)
                if (const auto defs = m_defsByInstruction.find(instruction); defs != m_defsByInstruction.end())
                    for (const auto &ref : defs->second)
                        blockWrites[id].set(ref.regIndex);
    }
    for (size_t index = 0; index < m_loops.size(); ++index) {
        Fission::CheckDecompileDeadline();
        auto &loop = m_loops[index];
        for (const uint32_t id : loop.members) {
            m_loopsOfBlock[id].push_back(static_cast<uint32_t>(index));
            loop.writes |= blockWrites[id];
        }
    }
}

bool ASTLifter::ChangedOnPath(const LiftedInstruction *def, const LiftedInstruction *use, const std::function<bool(const LiftedInstruction &)> &changes) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const int32_t defId = BlockOf(def), useId = BlockOf(use);
    if (defId < 0 || useId < 0)
        return true;
    const auto scan = [&](const LiftedInstruction *from, const LiftedInstruction *to) {
        for (const auto *inst = from; inst < to; ++inst)
            if (changes(*inst))
                return true;
        return false;
    };
    if (defId == useId && use > def)
        return scan(def + 1, use);
    if (scan(def + 1, blocks[defId].lpTail + 1))
        return true;

    EffectPath computed;
    const EffectPath *path;
    const auto key = std::make_pair(defId, useId);
    if (const auto cached = m_effectPaths.find(key); cached != m_effectPaths.end()) {
        path = &cached->second;
    } else {
        boost::unordered_flat_set<uint32_t> after, before;
        computed.complete = ReachAvoiding(blocks[defId].successors, true, defId, after) && ReachAvoiding({static_cast<uint32_t>(useId)}, false, defId, before);
        if (computed.complete) {
            for (const uint32_t id : after)
                if (id != static_cast<uint32_t>(useId) && before.contains(id))
                    computed.blocks.push_back(id);
            computed.loopsAroundUse = std::ranges::any_of(blocks[useId].successors, [&](uint32_t next) { return before.contains(next); });
        }
        constexpr size_t kMaxCachedPaths = 8192;
        path = m_effectPaths.size() < kMaxCachedPaths ? &m_effectPaths.emplace(key, std::move(computed)).first->second : &computed;
    }
    if (!path->complete)
        return true;
    for (const uint32_t id : path->blocks)
        if (blocks[id].lpHead && scan(blocks[id].lpHead, blocks[id].lpTail + 1))
            return true;
    const auto &useBlock = blocks[useId];
    if (scan(useBlock.lpHead, use))
        return true;
    // a loop around the use runs the rest of its block before the next read
    return path->loopsAroundUse && scan(use + 1, useBlock.lpTail + 1);
}

// a CONDVALUE's compared operands sit ahead of its opcode and two arms; they evaluate before either arm, in either order
static bool ComparedByCondValue(const LiftedInstruction &use, const SSARef &value) {
    for (size_t i = 1; i + 3 < use.operands.size(); ++i)
        if (use.operands[i].type == LiftedOperandType::Register && use.operands[i].value.reg == value.regIndex && use.operands[i].ssaVersion == value.version)
            return true;
    return false;
}

// `==` and `~=` keep their operands as they stand, which `__eq` takes in order; the other comparisons can be turned round
static bool ComparesInOrder(const LiftedInstruction &use) {
    const auto operation = use.operation == LiftedOperation::CONDVALUE && use.operands.size() > 3
                               ? static_cast<LiftedOperation>(use.operands[use.operands.size() - 3].value.imm.n)
                               : use.operation;
    return operation == LiftedOperation::JUMPIFEQ || operation == LiftedOperation::JUMPIFNOTEQ;
}

// Evaluation rank of `value` among the inputs of `use`; unknown where rendering may reorder operands.
static std::optional<int> InputRank(const LiftedInstruction &use, const SSARef &value) {
    switch (use.operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
    case LiftedOperation::RETURN:
    case LiftedOperation::SETLIST:
    case LiftedOperation::CONCAT:
        return value.regIndex;
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTLT:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFNOTLE:
        return std::nullopt;
    case LiftedOperation::CONDVALUE:
        if (ComparedByCondValue(use, value) && !ComparesInOrder(use))
            return 0;
        break;
    default:
        break;
    }
    const bool store =
        use.operation == LiftedOperation::SETTABLE || use.operation == LiftedOperation::SETTABLEKS || use.operation == LiftedOperation::SETTABLEN;
    std::optional<int> rank;
    for (size_t i = 0; i < use.operands.size(); ++i) {
        const auto access = SSABuilder::GetRegisterAccess(use, i);
        if (use.operands[i].type == LiftedOperandType::Register && use.operands[i].value.reg == value.regIndex && use.operands[i].ssaVersion == value.version &&
            (access == AccessType::Read || access == AccessType::ReadWrite))
            rank = (std::max)(rank.value_or(0), store && i == 0 ? static_cast<int>(use.operands.size()) : static_cast<int>(i));
    }
    return rank;
}

const LiftedInstruction *ASTLifter::ValueReader(const SSARef &ref) const {
    if (m_valueReadersOf != m_currentFunction) {
        m_valueReaders.clear();
        m_valueReadersOf = m_currentFunction;
    }
    if (const auto known = m_valueReaders.find(ref); known != m_valueReaders.end())
        return known->second;
    const auto users = m_currentFunction->users.find(ref);
    if (users == m_currentFunction->users.end())
        return m_valueReaders.emplace(ref, nullptr).first->second;
    const LiftedInstruction *reader = nullptr;
    for (const auto *user : users->second) {
        if ((IsTableStore(*user) && user->operands.size() > 1 && StoredTable(*user).value.reg == ref.regIndex &&
             StoredTable(*user).ssaVersion == ref.version) ||
            IsFastCall(user->operation) || user == reader)
            continue;
        if (reader) {
            reader = nullptr;
            break;
        }
        reader = user;
    }
    return m_valueReaders.emplace(ref, reader).first->second;
}

std::vector<std::pair<const LiftedInstruction *, SSARef>> ASTLifter::ReadersUp(const LiftedInstruction &inst) const {
    std::vector<std::pair<const LiftedInstruction *, SSARef>> readers;
    const LiftedInstruction *current = &inst;
    for (int depth = 0; depth < 64; ++depth) {
        const LiftedInstruction *next = nullptr;
        SSARef value{
            static_cast<uint8_t>(current->operands.empty() ? 0 : current->operands[0].value.reg),
            current->operands.empty() ? 0 : current->operands[0].ssaVersion
        };
        if (LooksUpMethod(*current)) {
            next = NextInstruction(m_currentFunction->lpLiftedFunction->instructions, *current);
            if (!next || !IsCall(*next))
                break;
        } else {
            if (current->operation != LiftedOperation::PHI) {
                const auto defs = m_defsByInstruction.find(current);
                if (defs == m_defsByInstruction.end() || defs->second.size() != 1)
                    break;
                value = defs->second.front();
            }
            next = ValueReader(value);
        }
        if (!next)
            break;
        readers.emplace_back(next, value);
        current = next;
    }
    return readers;
}

std::optional<ASTLifter::Meeting> ASTLifter::MeetingOf(const LiftedInstruction &first, const LiftedInstruction &second) const {
    const auto ofFirst = ReadersUp(first), ofSecond = ReadersUp(second);
    const auto goesInto = [](const auto &readers, const LiftedInstruction &inst) {
        return std::ranges::any_of(readers, [&](const auto &reader) { return reader.first == &inst; });
    };
    if (goesInto(ofFirst, second))
        return Meeting{&second, true};
    if (goesInto(ofSecond, first))
        return Meeting{&first, false};
    for (const auto &[reader, value] : ofFirst)
        for (const auto &[other, otherValue] : ofSecond)
            if (reader == other) {
                const auto rank = InputRank(*reader, value), otherRank = InputRank(*reader, otherValue);
                if (!rank || !otherRank || *rank == *otherRank)
                    return std::nullopt;
                return Meeting{reader, *rank < *otherRank};
            }
    return std::nullopt;
}

std::optional<SSARef> ASTLifter::InlinedChainInto(const LiftedInstruction &inst, const LiftedInstruction *target, int depthLimit) {
    const LiftedInstruction *current = &inst;
    for (int depth = 0; depth < depthLimit && BlockOf(current) == BlockOf(target); ++depth) {
        // a method setup belongs to the call that follows it
        if (LooksUpMethod(*current)) {
            current = NextInstruction(m_currentFunction->lpLiftedFunction->instructions, *current);
            if (!current || !IsCall(*current))
                return std::nullopt;
            continue;
        }
        const auto defs = m_defsByInstruction.find(current);
        if (defs == m_defsByInstruction.end() || defs->second.size() != 1 || !ShouldInline(current))
            return std::nullopt;
        const auto *next = ValueReader(defs->second.front());
        if (next == target)
            return defs->second.front();
        if (!next || next->instructionIndex <= current->instructionIndex)
            return std::nullopt;
        if (IsTableStore(*next) && next->operands.size() > 1) {
            const auto *table = m_currentFunction->GetDefinition(StoredTable(*next));
            if (table == target)
                return defs->second.front();
            if (!table || !BuildsTable(*table) || table == current)
                return std::nullopt;
            next = table;
        }
        current = next;
    }
    return std::nullopt;
}

std::pair<SSARef, const LiftedInstruction *> ASTLifter::RebuiltCallSlot(const SSARef &value, const LiftedInstruction *user, bool landing) const {
    const auto &rebuilt = m_currentFunction->lpLiftedFunction->recoveredCallAt;
    if (user->operation != LiftedOperation::MOVE || static_cast<size_t>(user->instructionIndex) >= rebuilt.size() || rebuilt[user->instructionIndex] < 0)
        return {value, user};
    const SSARef slot{static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion};
    const auto *call = SoleUser(slot);
    if (!call)
        return {value, user};
    // the rebuilt call's result landing below its frame, read straight on by its consumer
    if (const auto *definition = m_currentFunction->GetDefinition(user->operands[1]);
        landing && definition && (definition->operation == LiftedOperation::CALL || definition->operation == LiftedOperation::CALLFB) &&
        static_cast<size_t>(definition->instructionIndex) < rebuilt.size() && rebuilt[definition->instructionIndex] == rebuilt[user->instructionIndex] &&
        user->operands[0].value.reg < user->operands[1].value.reg)
        return {slot, call};
    if ((call->operation != LiftedOperation::CALL && call->operation != LiftedOperation::CALLFB) ||
        static_cast<size_t>(call->instructionIndex) >= rebuilt.size() || rebuilt[call->instructionIndex] != rebuilt[user->instructionIndex])
        return {value, user};
    return {slot, call};
}

bool ASTLifter::RendersAfter(const LiftedInstruction &inst, const SSARef &value, const LiftedInstruction *use, int depthLimit) {
    const auto entry = InlinedChainInto(inst, use, depthLimit);
    if (!entry)
        return false;
    // a comparison of two inlined operands renders them in definition order where it can
    switch (use->operation) {
    case LiftedOperation::CONDVALUE:
        if (!ComparedByCondValue(*use, value))
            return false;
        if (!ComparedByCondValue(*use, *entry) || ComparesInOrder(*use))
            break;
        [[fallthrough]];
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTLT:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFNOTLE: {
        const auto valueDef = m_currentFunction->definitionMap.find(value), entryDef = m_currentFunction->definitionMap.find(*entry);
        return valueDef != m_currentFunction->definitionMap.end() && entryDef != m_currentFunction->definitionMap.end() &&
               valueDef->second->instructionIndex < entryDef->second->instructionIndex;
    }
    default:
        break;
    }
    const auto first = InputRank(*use, value), second = InputRank(*use, *entry);
    return first && second && *first < *second;
}

bool ASTLifter::FillsLoopHeader(const LiftedInstruction &inst, const LiftedInstruction &prep) {
    const int32_t base = prep.operands[0].value.reg;
    const LiftedInstruction *current = &inst;
    for (int depth = 0; depth < 64 && ShouldInline(current); ++depth) {
        const auto defs = m_defsByInstruction.find(current);
        if (defs == m_defsByInstruction.end() || defs->second.size() != 1)
            return false;
        const SSARef value = defs->second.front();
        if (value.regIndex >= base && value.regIndex < base + 3)
            if (const auto users = m_currentFunction->users.find(value); users != m_currentFunction->users.end() && std::ranges::contains(users->second, &prep))
                return true;
        const auto *reader = ValueReader(value);
        if (!reader || reader->instructionIndex <= current->instructionIndex)
            return false;
        current = reader;
    }
    return false;
}

bool ASTLifter::EvaluatesAfter(const LiftedInstruction &inst, const LiftedInstruction *def, const SSARef &value, const LiftedInstruction *reader) {
    constexpr int kChainLimit = 256;
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    const bool opensLoop = reader->operation == LiftedOperation::FORNPREP || OpensGenericFor(*reader);
    const auto *builtin = IsCall(*reader) ? FastcallGuard(instructions, reader->instructionIndex) : nullptr;
    if (def->operation == LiftedOperation::MOVE) {
        // a call, list, return, concatenation or loop header copies a local in order; a builtin of a fixed arity reads it in place
        const bool copied = opensLoop || reader->operation == LiftedOperation::SETLIST || reader->operation == LiftedOperation::RETURN ||
                            reader->operation == LiftedOperation::CONCAT ||
                            (IsCall(*reader) &&
                             (!builtin || builtin->operation == LiftedOperation::FASTCALL || builtin->instructionIndex < def->instructionIndex));
        const LiftedInstruction *copy = def;
        for (int hops = 0; !copied && copy && hops < 64; ++hops) {
            if (copy->operation != LiftedOperation::MOVE || copy->operands.size() < 2 || copy->operands[1].type != LiftedOperandType::Register)
                break;
            const auto &source = copy->operands[1];
            if (SharesCell({source.value.reg, source.ssaVersion}))
                return false;
            copy = m_currentFunction->GetDefinition(source);
            if (const auto decided = copy ? m_shouldInlineMemo.find(copy) : m_shouldInlineMemo.end();
                decided != m_shouldInlineMemo.end() && !decided->second)
                break;
        }
    }
    if (RendersAfter(inst, value, reader, kChainLimit))
        return true;
    if (BuildsTable(*def) && ((IsTableStore(inst) && inst.operands.size() > 1 && SameRegisterValue(StoredTable(inst), def->operands[0])) ||
                              InlinedChainInto(inst, def, kChainLimit)))
        return true;
    if (opensLoop)
        return FillsLoopHeader(inst, *reader);
    if (LooksUpMethod(*reader)) {
        const auto *call = NextInstruction(instructions, *reader);
        return call && IsCall(*call) && InlinedChainInto(inst, call, kChainLimit);
    }
    if (!IsCall(*reader))
        return false;
    if (LooksUpMethod(inst))
        return NextInstruction(instructions, inst) == reader;
    if (!builtin || inst.instructionIndex < builtin->instructionIndex)
        return false;
    const auto callee = InlinedChainInto(inst, reader, kChainLimit);
    return callee && callee->regIndex == reader->operands[0].value.reg;
}

bool ASTLifter::PastCapture(uint8_t reg, int32_t block) {
    const auto &blocks = m_currentFunction->basicBlocks;
    auto &reached = m_pastCapture[reg];
    if (reached.empty()) {
        reached.assign(blocks.size(), 0);
        std::vector<int32_t> pending;
        for (const int32_t capture : m_referenceCaptures[reg])
            pending.push_back(BlockOf(&m_currentFunction->lpLiftedFunction->instructions[static_cast<size_t>(capture)]));
        while (!pending.empty()) {
            const int32_t at = pending.back();
            pending.pop_back();
            if (at >= 0)
                for (const uint32_t next : blocks[static_cast<size_t>(at)].successors)
                    if (next < blocks.size() && !std::exchange(reached[next], uint8_t{1}))
                        pending.push_back(static_cast<int32_t>(next));
        }
    }
    return block >= 0 && static_cast<size_t>(block) < reached.size() && reached[static_cast<size_t>(block)];
}

bool ASTLifter::SharesCell(const SSARef &value) {
    if (!m_sharedCells)
        m_sharedCells = Fission::SharedCells(m_currentFunction->lpLiftedFunction->instructions);
    return m_sharedCells->test(value.regIndex) && m_referenceCapturedValues.contains(value);
}

// Kept in the map's own reference, so every lifter the map is handed on to finds the facts the first one worked out.
struct ChunkFactsHolder {
    std::shared_ptr<const InlineSourceMap> map;
    std::optional<Fission::ChunkFacts> facts{};
    void operator()(const InlineSourceMap *) const noexcept {}
};

void ASTLifter::SetInlineSources(std::shared_ptr<const InlineSourceMap> sources) {
    if (sources && !std::get_deleter<ChunkFactsHolder>(sources)) {
        const InlineSourceMap *map = sources.get();
        sources = std::shared_ptr<const InlineSourceMap>(map, ChunkFactsHolder{std::move(sources)});
    }
    m_inlineSources = std::move(sources);
    m_optimized = Chunk() && Chunk()->Optimized();
}

const Fission::ChunkFacts *ASTLifter::Chunk() const {
    auto *holder = std::get_deleter<ChunkFactsHolder>(m_inlineSources);
    if (!holder)
        return nullptr;
    if (!holder->facts)
        holder->facts.emplace(*holder->map);
    return &*holder->facts;
}

bool ASTLifter::RunsCode(const LiftedInstruction &inst) {
    const auto *chunk = Chunk();
    if (!Fission::RunsUserCode(inst.operation, chunk && chunk->PlainEnvironment()))
        return false;
    if (inst.operation == LiftedOperation::GETIMPORT)
        return !chunk || chunk->ImportRunsCode(*m_currentFunction->lpLiftedFunction->lpDeserialized, inst);
    if (!IsTableStore(inst) || inst.operands.size() < 2 || StoredTable(inst).type != LiftedOperandType::Register)
        return true;
    // a table nothing else has read yet has no metatable
    const auto &target = StoredTable(inst);
    const auto *table = m_currentFunction->GetDefinition(target);
    if (!table || !BuildsTable(*table) || BlockOf(table) != BlockOf(&inst))
        return true;
    const auto [escape, fresh] = m_tableEscapes.try_emplace(table, std::numeric_limits<int32_t>::max());
    if (fresh)
        if (const auto users = m_currentFunction->users.find(SSARef{target.value.reg, target.ssaVersion}); users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (user->operation != LiftedOperation::PHI &&
                    !(IsTableStore(*user) && user->operands.size() > 1 && SameRegisterValue(StoredTable(*user), target)))
                    escape->second = (std::min)(escape->second, user->instructionIndex);
    return escape->second < inst.instructionIndex;
}

bool ASTLifter::TreeRunsCode(const LiftedInstruction *node, bool allocates, int depth) {
    if (!node)
        return false;
    if (depth >= 64)
        return true;
    const auto runs = [&](const LiftedOperand &operand) {
        const auto *input = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
        return input && ShouldInline(input) && TreeRunsCode(input, allocates, depth + 1);
    };
    if (node->operation == LiftedOperation::SETLIST)
        return std::ranges::any_of(SetListElements(*node), runs);
    if (IsTableStore(*node))
        return KeyMayRaise(*node) || runs(node->operands[0]) ||
               (node->operation == LiftedOperation::SETTABLE && node->operands.size() > 2 && runs(node->operands[2]));
    if (CanOperationRaise(node->operation) || (allocates && node->operation == LiftedOperation::NEWTABLE))
        return true;
    switch (node->operation) {
    case LiftedOperation::MOVE:
    case LiftedOperation::NOT:
    case LiftedOperation::AND:
    case LiftedOperation::ANDK:
    case LiftedOperation::OR:
    case LiftedOperation::ORK:
        return std::any_of(node->operands.begin() + 1, node->operands.end(), runs);
    case LiftedOperation::NEWTABLE:
    case LiftedOperation::DUPTABLE: {
        const auto users = m_currentFunction->users.find(SSARef{node->operands[0].value.reg, node->operands[0].ssaVersion});
        return users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *store) {
                   return IsTableStore(*store) && store->operands.size() > 1 && SameRegisterValue(StoredTable(*store), node->operands[0]) &&
                          TreeRunsCode(store, allocates, depth + 1);
               });
    }
    default:
        return false;
    }
}

bool ASTLifter::RunsStraightInto(const LiftedInstruction *def, const LiftedInstruction *prep) const {
    // the CFG may link the latch back to the prep's block, but the prep itself runs once per entry
    const int32_t defBlock = BlockOf(def), prepBlock = BlockOf(prep);
    if (!OpensGenericFor(*prep) || prep <= def || defBlock < 0 || prepBlock < 0)
        return false;
    if (prepBlock != defBlock &&
        !std::ranges::contains(m_currentFunction->basicBlocks[static_cast<size_t>(prepBlock)].predecessors, static_cast<uint32_t>(defBlock)))
        return false;
    return std::all_of(def + 1, prep, [&](const LiftedInstruction &at) { return BlockOf(&at) == defBlock || BlockOf(&at) == prepBlock; });
}

bool ASTLifter::ReadLocationChanged(const LiftedInstruction *def) {
    if (def->operands.size() < 2 || def->operands[0].type != LiftedOperandType::Register ||
        (def->operation == LiftedOperation::LOAD && def->operands[1].type != LiftedOperandType::Register))
        return false;
    const auto &reads = CollectReads(def);
    if (reads.incomplete)
        return true;
    const bool elementRead =
        def->operation == LiftedOperation::GETTABLE || def->operation == LiftedOperation::GETTABLEKS || def->operation == LiftedOperation::GETTABLEN;
    if (!elementRead && !reads.capturedLocal && reads.globals.empty() && reads.upvalues.empty())
        return false;
    const auto defs = m_defsByInstruction.find(def);
    if (defs == m_defsByInstruction.end())
        return true;
    const auto result = std::ranges::find_if(defs->second, [&](const SSARef &ref) { return ref.regIndex == def->operands[0].value.reg; });
    if (result == defs->second.end())
        return true;
    // CALL operand 0 carries the callee's input version, not the result's version.
    const SSARef value = *result;
    const auto *chunk = Chunk();
    const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
    const bool written = reads.sharedCell || !reads.globals.empty() ||
                         std::ranges::any_of(reads.upvalues, [&](int32_t index) { return !chunk || chunk->UpvalueWritten(function, index); });
    if (BuildsTable(*def) && !written)
        return false;
    // a value that does work of its own is kept in order with other work by InliningReordersEffect
    const bool exposed = written && !CanOperationRaise(def->operation);
    const auto writes = [&](const LiftedInstruction &inst, const LiftedInstruction *user) {
        if (IsCall(inst) || (exposed && RunsCode(inst))) {
            const auto [read, reader] = RebuiltCallSlot(value, user);
            return !EvaluatesAfter(inst, def, read, reader);
        }
        if (inst.operands.size() < 2)
            return false;
        return (inst.operation == LiftedOperation::SETGLOBAL && reads.globals.contains(inst.operands[1].value.imm.n)) ||
               (inst.operation == LiftedOperation::SETUPVAL && reads.upvalues.contains(inst.operands[1].value.imm.n));
    };
    const auto users = m_currentFunction->users.find(value);
    if (users == m_currentFunction->users.end())
        return false;
    return std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
        // the loop header evaluates its generator once, at the prep; the latch only reuses the register
        if (user->operation == LiftedOperation::FORGLOOP)
            return false;
        // the prep follows its header straight-line; a path search would wander around the loop it opens
        if (RunsStraightInto(def, user) && std::none_of(def + 1, user, [&](const LiftedInstruction &at) { return writes(at, user); }))
            return false;
        return (elementRead && ElementReadStored(def, user, -1)) || ChangedOnPath(def, user, [&](const LiftedInstruction &inst) { return writes(inst, user); });
    });
}

// True if inlining `def` into its single use would move its throw or effect past an instruction that stays
// at its own position. The use call's own NAMECALL setup belongs to the same call expression.
bool ASTLifter::InliningReordersEffect(const LiftedInstruction *def, const LiftedInstruction *use) {
    if (!def || !use)
        return false;
    const LiftedInstruction *directUse = use;
    // the value of `def` as `use` reads it, once copied along
    std::optional<SSARef> reaching;
    while (use->operation == LiftedOperation::MOVE && ShouldInline(use)) {
        const SSARef moved{static_cast<uint8_t>(use->operands[0].value.reg), use->operands[0].ssaVersion};
        const auto users = m_currentFunction->users.find(moved);
        if (users == m_currentFunction->users.end() || users->second.size() != 1 || users->second.front()->instructionIndex <= use->instructionIndex)
            break;
        reaching = moved;
        use = users->second.front();
    }
    // the arms of a conditional value render lazily: work moved into one stops running on the other path
    if (use->operation == LiftedOperation::CONDVALUE && use->operands.size() >= 3) {
        const auto inArm = [&](const SSARef &value) {
            return std::ranges::any_of(std::span(use->operands).last(2), [&](const LiftedOperand &arm) {
                return arm.type == LiftedOperandType::Register && arm.value.reg == value.regIndex && arm.ssaVersion == value.version;
            });
        };
        if (reaching) {
            if (inArm(*reaching))
                return true;
        } else if (const auto defs = m_defsByInstruction.find(def); defs != m_defsByInstruction.end() && std::ranges::any_of(defs->second, inArm))
            return true;
    }
    // a return may read locals where they stand: one ahead of `def` in the list must still see what `def` writes
    if (use->operation == LiftedOperation::RETURN && !def->operands.empty() && def->operands[0].type == LiftedOperandType::Register)
        if (const auto returned = m_currentFunction->implicitUses.find(use); returned != m_currentFunction->implicitUses.end()) {
            const int32_t base = use->operands[0].value.reg, landed = reaching ? reaching->regIndex : def->operands[0].value.reg;
            for (int32_t at = 0; at < landed - base && static_cast<size_t>(at) < returned->second.size(); ++at)
                if (SharesCell({static_cast<uint8_t>(base + at), returned->second[at]}) && TreeRunsCode(def)) {
                    ExplainKeep(def, "a local returned ahead of it is read after it", use, use);
                    return true;
                }
        }
    const int32_t defIdx = def->instructionIndex;
    const int32_t useIdx = use->instructionIndex;
    if (useIdx <= defIdx + 1)
        return false;
    const auto &insts = m_currentFunction->lpLiftedFunction->instructions;
    // a sibling argument's copy into this same call's frame cannot raise, and renders in its argument slot
    const auto frameCopy = [&](int32_t k) {
        if (insts[k].operation != LiftedOperation::MOVE || (use->operation != LiftedOperation::CALL && use->operation != LiftedOperation::CALLFB) ||
            insts[k].operands.empty() || insts[k].operands[0].type != LiftedOperandType::Register)
            return false;
        const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(insts[k].operands[0].value.reg), insts[k].operands[0].ssaVersion});
        return users != m_currentFunction->users.end() && users->second.size() == 1 && users->second.front() == use;
    };
    // The scan below consults a decision for every candidate in the window. Resolve that whole set in
    // one batch so the scan starts from the definition once, rather than restarting for each candidate.
    {
        std::vector<const LiftedInstruction *> inlineDependencies;
        inlineDependencies.reserve(static_cast<size_t>(useIdx - defIdx));
        const auto addDefinition = [&](const LiftedOperand &operand) {
            if (operand.type != LiftedOperandType::Register)
                return;
            // a value defined ahead of `def` is decided by its own scan, which may consult `def`
            if (const auto *definition = m_currentFunction->GetDefinition(operand); definition && definition->instructionIndex > defIdx)
                inlineDependencies.push_back(definition);
        };
        for (int32_t k = defIdx + 1; k < useIdx && static_cast<size_t>(k) < insts.size(); ++k) {
            if (frameCopy(k))
                continue;
            inlineDependencies.push_back(&insts[k]);
            for (const auto &operand : insts[k].operands)
                addDefinition(operand);
        }
        ResolveInlineBatch(inlineDependencies);
    }
    const LiftedInstruction *calleeDef = nullptr;
    if ((use->operation == LiftedOperation::CALL || use->operation == LiftedOperation::CALLFB) && !use->operands.empty()) {
        calleeDef = m_currentFunction->GetDefinition(use->operands[0]);
        while (calleeDef && calleeDef->operation == LiftedOperation::MOVE && ShouldInline(calleeDef))
            calleeDef = m_currentFunction->GetDefinition(calleeDef->operands[1]);
    }
    const bool defIsCallCallee = calleeDef == def;
    // loaded straight into the call's base register, the lookup is this call's own `f` in `f(args)`: only arguments follow it
    const bool calleeOfThisCall = defIsCallCallee && use == directUse && !def->operands.empty() && def->operands[0].type == LiftedOperandType::Register &&
                                  def->operands[0].value.reg == use->operands[0].value.reg && def->operands[0].ssaVersion == use->operands[0].ssaVersion;
    // a constructor element renders inside its `{ ... }`; that keeps it after `def` only when `def` feeds a constructor too
    const bool useBuildsConstructor =
        def->operation == LiftedOperation::NEWTABLE || def->operation == LiftedOperation::DUPTABLE || use->operation == LiftedOperation::SETLIST ||
        ((use->operation == LiftedOperation::SETTABLE || use->operation == LiftedOperation::SETTABLEKS || use->operation == LiftedOperation::SETTABLEN) &&
         StoreTargetsFreshTable(use)) ||
        IsConstructorElement(use);

    int32_t useOwnNameCall = -1;
    if (useIdx < static_cast<int32_t>(insts.size()) &&
        (insts[useIdx].operation == LiftedOperation::CALL || insts[useIdx].operation == LiftedOperation::CALLFB)) {
        for (int32_t j = useIdx - 1; j > defIdx; --j) {
            const auto jop = insts[j].operation;
            if (jop == LiftedOperation::CALL || jop == LiftedOperation::CALLFB)
                break;
            if (jop == LiftedOperation::NAMECALL || jop == LiftedOperation::NAMECALLUDATA) {
                useOwnNameCall = j;
                break;
            }
        }
    }

    if (InputRebound(def, use, useOwnNameCall))
        return true;

    // a method receiver renders before the arguments of its call, which the compiler evaluates before the method lookup
    const LiftedInstruction *methodCall = LooksUpMethod(*use) ? NextInstruction(insts, *use) : nullptr;
    if (methodCall && !IsCall(*methodCall))
        methodCall = nullptr;

    // a fastcall loads its callee after the arguments whatever the source order
    const auto fastCallCallee = [&](int32_t k) {
        if (&insts[k] != calleeDef)
            return false;
        for (int32_t j = k - 1; j > defIdx; --j) {
            if (IsFastCall(insts[j].operation) || insts[j].operation == LiftedOperation::FASTPCALL)
                return true;
            if (insts[j].operation == LiftedOperation::CALL || insts[j].operation == LiftedOperation::CALLFB)
                return false;
        }
        return false;
    };
    // work stored into the table's own fields renders inside its `{ ... }`
    const bool defIsTable = BuildsTable(*def);
    // the store that puts what `current` computes into an inlined constructor opened ahead of `def`
    const auto populates = [&](const LiftedInstruction *current) -> const LiftedInstruction * {
        for (int depth = 0; current && depth < 16; ++depth) {
            if (LooksUpMethod(*current)) {
                current = NextInstruction(insts, *current);
                continue;
            }
            if (IsTableStore(*current)) {
                const auto *table =
                    current->operands.size() > 1 && StoreTargetsFreshTable(current) ? m_currentFunction->GetDefinition(StoredTable(*current)) : nullptr;
                return table && table->instructionIndex < defIdx && ShouldInline(table) ? current : nullptr;
            }
            const auto defs = m_defsByInstruction.find(current);
            const auto *reader = defs == m_defsByInstruction.end() || defs->second.empty() ? nullptr : ValueReader(defs->second.front());
            current = reader && reader->instructionIndex > current->instructionIndex ? reader : nullptr;
        }
        return nullptr;
    };
    // a constructor evaluates its members store by store
    const auto elementAfterDef = [&](const LiftedInstruction &inst) {
        if (!useBuildsConstructor || !IsConstructorElement(&inst))
            return false;
        const auto *own = populates(use), *other = populates(&inst);
        return own && other && own->instructionIndex < other->instructionIndex && SameRegisterValue(StoredTable(*own), StoredTable(*other));
    };

    const auto ownStore = [&](const LiftedInstruction &inst) {
        return defIsTable && IsTableStore(inst) && inst.operands.size() > 1 && def->operands[0].type == LiftedOperandType::Register &&
               StoredTable(inst).value.reg == def->operands[0].value.reg && StoredTable(inst).ssaVersion == def->operands[0].ssaVersion;
    };

    // a constructor evaluates its items contiguously up to its last population store; when it renders as one expression
    // its items go with it, so the scan steps over them
    const auto constructorEnd = [&](int32_t k) {
        const auto &table = insts[k];
        int32_t end = k;
        if ((table.operation != LiftedOperation::NEWTABLE && table.operation != LiftedOperation::DUPTABLE) || table.operands.empty() ||
            table.operands[0].type != LiftedOperandType::Register)
            return end;
        const SSARef ref{static_cast<uint8_t>(table.operands[0].value.reg), table.operands[0].ssaVersion};
        if (const auto users = m_currentFunction->users.find(ref); users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (IsTableStore(*user) && user->operands.size() > 1 && StoredTable(*user).value.reg == ref.regIndex &&
                    StoredTable(*user).ssaVersion == ref.version)
                    end = (std::max)(end, user->instructionIndex);
        return end;
    };

    // CALL operand 0 carries the callee's input version, not the result's version
    std::optional<SSARef> defValue;
    if (def->operands[0].type == LiftedOperandType::Register) {
        defValue = SSARef{static_cast<uint8_t>(def->operands[0].value.reg), def->operands[0].ssaVersion};
        if (const auto defs = m_defsByInstruction.find(def); defs != m_defsByInstruction.end())
            if (const auto result = std::ranges::find(defs->second, defValue->regIndex, &SSARef::regIndex); result != defs->second.end())
                defValue = *result;
    }

    // where `def`'s value lands, followed through the copies that carry it into the frame of the call reading it
    std::optional<std::pair<SSARef, const LiftedInstruction *>> landing;
    if (defValue) {
        landing = RebuiltCallSlot(*defValue, directUse, true);
        while (landing->second && landing->second->operation == LiftedOperation::MOVE && ShouldInline(landing->second)) {
            const SSARef moved{static_cast<uint8_t>(landing->second->operands[0].value.reg), landing->second->operands[0].ssaVersion};
            const auto *reader = SoleUser(moved);
            if (!reader || reader->instructionIndex <= landing->second->instructionIndex)
                break;
            landing = std::pair{moved, reader};
        }
    }

    // the register of the frame of `use` a copy lands in, straight or through further copies
    const auto frameSlot = [&](int32_t k) -> std::optional<uint8_t> {
        if (frameCopy(k))
            return static_cast<uint8_t>(insts[k].operands[0].value.reg);
        const LiftedInstruction *copy = &insts[k];
        for (int hops = 0; hops < 8 && IsCall(*use) && copy->operation == LiftedOperation::MOVE && ShouldInline(copy); ++hops) {
            const auto slot = static_cast<uint8_t>(copy->operands[0].value.reg);
            const auto *reader = SoleUser({slot, copy->operands[0].ssaVersion});
            if (hops > 0 && reader == use)
                return slot;
            if (!reader || reader->instructionIndex <= copy->instructionIndex)
                break;
            copy = reader;
        }
        return std::nullopt;
    };
    std::optional<bool> runsCode;
    const auto defRunsCode = [&] {
        if (!runsCode)
            runsCode = TreeRunsCode(def);
        return *runsCode;
    };
    bool fastCalled = false;
    for (int32_t k = defIdx + 1; k < useIdx && static_cast<size_t>(k) < insts.size(); ++k) {
        fastCalled = fastCalled || IsFastCall(insts[k].operation);
        // a FASTCALL reads what the call it stands for reads
        if (k == useOwnNameCall || IsFastCall(insts[k].operation) || fastCallCallee(k) || ownStore(insts[k]))
            continue;
        // what stands in a shared cell is read where the copy is, but for a later argument and for what the call a FASTCALL stands for takes again
        const auto copied = frameSlot(k);
        if (copied && (fastCalled || (landing && landing->second == use && landing->first.regIndex < *copied) ||
                       !m_referenceCapturedValues.contains(SSARef{static_cast<uint8_t>(insts[k].operands[1].value.reg), insts[k].operands[1].ssaVersion})))
            continue;
        if (methodCall && InlinedChainInto(insts[k], methodCall)) {
            k = constructorEnd(k);
            continue;
        }
        if (defIsTable && InlinedChainInto(insts[k], def)) {
            k = constructorEnd(k);
            continue;
        }
        if (defIsCallCallee && !calleeOfThisCall && (insts[k].operation == LiftedOperation::CALL || insts[k].operation == LiftedOperation::CALLFB)) {
            ExplainKeep(def, "callee must be evaluated before argument calls", use, &insts[k]);
            return true;
        }
        switch (insts[k].operation) {
        case LiftedOperation::JUMP:
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPXEQK:
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGLOOP:
            ExplainKeep(def, "control-flow boundary", use, &insts[k]);
            return true;
        case LiftedOperation::SETTABLE:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETTABLEN:
        case LiftedOperation::SETLIST:
            if (StoreTargetsFreshTable(&insts[k])) {
                const auto *tableDef = m_currentFunction->GetDefinition(insts[k].operands[insts[k].operation == LiftedOperation::SETLIST ? 0 : 1]);
                if (tableDef && tableDef->instructionIndex < defIdx) {
                    ExplainKeep(def, "store into a table built before the definition", use, &insts[k]);
                    return true;
                }
            }
            break;
        default:
            break;
        }
        // a closure (or metamethod) `def` runs reads a by-reference captured local through its cell
        if (const auto written = m_defsByInstruction.find(&insts[k]);
            written != m_defsByInstruction.end() &&
            std::ranges::any_of(written->second, [&](const SSARef &ref) { return m_referenceCapturedValues.contains(ref); }) && defRunsCode()) {
            ExplainKeep(def, "intervening write to a captured local", use, &insts[k]);
            return true;
        }
        if (landing && RendersAfter(insts[k], landing->first, landing->second)) {
            k = constructorEnd(k);
            continue;
        }
        // a read of a location `def` may write, left at its own site, must still see that write
        const auto readsMutableLocation = [&](const LiftedInstruction &read) {
            // it takes the cell, not what is in it
            if (read.operation == LiftedOperation::CAPTURE)
                return false;
            if (read.operation == LiftedOperation::GETUPVAL)
                // the use's own callee renders ahead of its arguments
                return !((use->operation == LiftedOperation::CALL || use->operation == LiftedOperation::CALLFB) && !use->operands.empty() &&
                         SameRegisterValue(use->operands[0], read.operands[0]));
            return read.operands.size() > 1 && std::ranges::any_of(read.operands.begin() + 1, read.operands.end(), [&](const LiftedOperand &operand) {
                       return operand.type == LiftedOperandType::Register &&
                              m_referenceCapturedValues.contains(SSARef{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion});
                   });
        };
        if (!IsCall(insts[k]) && readsMutableLocation(insts[k]) && defRunsCode()) {
            ExplainKeep(def, "intervening read of a location the definition may write", use, &insts[k]);
            return true;
        }
        if (copied)
            continue;
        if (IsCall(insts[k])) {
            ExplainKeep(def, "intervening call would execute first", use, &insts[k]);
            return true;
        }
        // A sibling argument's raising operation that also renders at this same use evaluates after
        // `def` inside the emitted argument list (arguments keep bytecode order), so moving `def` past
        // it reorders nothing. This is what lets a whole call's argument run inline: each arithmetic
        // chain otherwise blocks the one before it. The callee is excluded: in `f(a, b)` the callee is
        // evaluated before every argument, so a value that ran before the lookup cannot move past it.
        const auto calleeOfUse = [&]() -> const LiftedInstruction * {
            if (use->operation != LiftedOperation::CALL && use->operation != LiftedOperation::CALLFB)
                return nullptr;
            if (use->operands.empty() || use->operands[0].type != LiftedOperandType::Register)
                return nullptr;
            const LiftedInstruction *callee = m_currentFunction->GetDefinition(use->operands[0]);
            while (callee && callee->operation == LiftedOperation::MOVE && ShouldInline(callee))
                callee = m_currentFunction->GetDefinition(callee->operands[1]);
            return callee;
        };
        // The walk here crosses a whole call argument run (the register-pressure case builds ten 19-term
        // sums), which is longer than the short-chain cap the ordering checks use.
        const auto sameUseEntry =
            ShouldInline(&insts[k]) && &insts[k] != calleeOfUse() ? InlinedChainInto(insts[k], use, 256) : std::optional<SSARef>{};
        // an operand ahead of `def` in the use (`a * 31 + f()` built after the call) evaluates before it once rendered
        const auto defRank = sameUseEntry && defValue ? InputRank(*use, use == directUse ? *defValue : reaching.value_or(*defValue)) : std::nullopt;
        const auto entryRank = defRank ? InputRank(*use, *sameUseEntry) : std::nullopt;
        const bool rendersAtSameUse = sameUseEntry && !(defRank && entryRank && *entryRank < *defRank);
        // a store into another constructor only evaluates its key; one into anything else stays a statement
        const bool works = IsTableStore(insts[k]) ? KeyMayRaise(insts[k]) : CanOperationRaise(insts[k].operation);
        if (!rendersAtSameUse && works && !elementAfterDef(insts[k])) {
            ExplainKeep(def, "intervening evaluation can raise", use, &insts[k]);
            return true;
        }
        if (StaysAsStatement(&insts[k])) {
            ExplainKeep(def, "intervening statement stays at its original site", use, &insts[k]);
            return true;
        }
    }
    return false;
}

// A store into a fresh table still raises on a nil or NaN key, so the lifter keeps it.
bool ASTLifter::KeyMayRaise(const LiftedInstruction &store) const {
    if (store.operation != LiftedOperation::SETTABLE || store.operands.size() < 3 || store.operands[2].type != LiftedOperandType::Register)
        return false;
    const auto *key = m_currentFunction->GetDefinition(store.operands[2]);
    if (!key || key->operation != LiftedOperation::LOAD || key->operands.size() < 2)
        return true;
    const auto &value = key->operands[1];
    switch (value.type) {
    case LiftedOperandType::ImmediateInteger:
    case LiftedOperandType::ImmediateBool:
        return false;
    case LiftedOperandType::ImmediateConstant: {
        const auto &constant = ConstantAt(value.value.imm.k);
        if (constant.kType == LUA_TNUMBER)
            return Fission::IsNaNDouble(std::get<double>(constant.constantData));
        return constant.kType == LUA_TNIL;
    }
    default:
        return true;
    }
}

bool ASTLifter::CanOperationRaise(LiftedOperation op) { return Fission::MayRaise(op); }
