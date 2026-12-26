//
// Created by Dottik on 30/11/2025.
//

#include "ControlFlowAnalyzer.hpp"

#include "Analysis/LoopForest.hpp"
#include "Analysis/ProgramEquivalence.hpp"
#include "DenominatorAnalysis.hpp"
#include "Deserializer.hpp"
#include "SSABuilder.hpp"
#include "FloatingPointClassify.hpp"
#include "SafetyGuard.hpp"

#include <array>
#include <bitset>
#include <boost/container/flat_map.hpp>
#include <boost/container/small_vector.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cmath>
#include <deque>
#include <functional>
#include <libassert/assert.hpp>
#include <numeric>
#include <ranges>
#include <set>
#include <span>

using Fission::JumpTargetOf;
using Fission::PointJumpAt;
using Fission::ProvenEdit;
using Fission::SameInstruction;
using Fission::SharedCells;

bool ControlFlowAnalyzer::IsTerminator(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::JUMP:
    case LiftedOperation::LOADNJUMP:
        return true;
    case LiftedOperation::JUMPIF:
    case LiftedOperation::JUMPIFNOT:
    case LiftedOperation::JUMPIFEQ:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTEQ:
    case LiftedOperation::JUMPIFNOTLE:
    case LiftedOperation::JUMPIFNOTLT:
    case LiftedOperation::JUMPXEQK:
    case LiftedOperation::CMPPROTO:
        return true;

    case LiftedOperation::FORNLOOP:
    case LiftedOperation::FORGLOOP:
        return true;

    case LiftedOperation::RETURN:
        return true;

        // FORNLOOP and FORGLOOP targets must remain leaders or tail checks discard their blocks.
    case LiftedOperation::FORGPREP_INEXT:
    case LiftedOperation::FORGPREP_NEXT:
    case LiftedOperation::FORGPREP:
    case LiftedOperation::FORNPREP:
        return false;

    default:
        return false;
    }
}

std::optional<std::pair<size_t, int32_t>> ControlFlowAnalyzer::JumpOperand(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::JUMP:
        return std::pair<size_t, int32_t>{0, 0};
    case LiftedOperation::LOADNJUMP:
        return std::pair<size_t, int32_t>{2, 0};
    case LiftedOperation::FORNPREP:
    case LiftedOperation::FORNLOOP:
    case LiftedOperation::FORGLOOP:
    case LiftedOperation::JUMPXEQK:
    case LiftedOperation::CMPPROTO:
        return std::pair<size_t, int32_t>{1, 0};
    case LiftedOperation::FORGPREP:
    case LiftedOperation::FORGPREP_INEXT:
    case LiftedOperation::FORGPREP_NEXT:
    case LiftedOperation::JUMPIF:
    case LiftedOperation::JUMPIFNOT:
    case LiftedOperation::JUMPIFEQ:
    case LiftedOperation::JUMPIFNOTEQ:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFNOTLE:
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTLT:
        return std::pair<size_t, int32_t>{1, 1};
    default:
        return std::nullopt;
    }
}

int32_t ControlFlowAnalyzer::GetJumpOffset(const LiftedInstruction *lpInstruction) {
    if (lpInstruction->operation == LiftedOperation::NOP)
        return 1;
    ASSERT(!lpInstruction->operands.empty(), "no operands available, cannot calculate jump offset.");
    const auto jump = JumpOperand(lpInstruction->operation);
    return jump ? lpInstruction->operands[jump->first].value.imm.n + jump->second : 0;
}

int32_t ControlFlowAnalyzer::GetBlockIdAtInstruction(const LiftedInstruction *lpTargetInstruction, const std::map<LiftedInstruction *, int32_t> &leaderMap) {
    auto it = leaderMap.find(const_cast<LiftedInstruction *>(lpTargetInstruction));
    // A target between instructions or on an AUX word is malformed bytecode.
    if (it == leaderMap.end())
        throw Fission::DecompilerError("malformed bytecode: jump target is not a basic-block leader");
    return it->second;
}

// Which instructions some way from the first gets to, whatever the tests on it say.
static std::vector<bool> ReachedCode(const LiftedInstruction *code, int32_t size) {
    std::vector<bool> run(static_cast<size_t>(size), false);
    for (std::vector<int32_t> pending{0}; !pending.empty();) {
        int32_t at = pending.back();
        pending.pop_back();
        while (at >= 0 && at < size && !run[at]) {
            run[at] = true;
            const auto &instruction = code[at];
            if (instruction.operation == LiftedOperation::RETURN)
                break;
            if (instruction.operation == LiftedOperation::NOP || !ControlFlowAnalyzer::JumpOperand(instruction.operation) || instruction.operands.empty()) {
                ++at;
                continue;
            }
            const int32_t target = Fission::JumpTargetOf(instruction, at);
            if (instruction.operation == LiftedOperation::JUMP || instruction.operation == LiftedOperation::LOADNJUMP) {
                at = target;
                continue;
            }
            pending.push_back(target);
            ++at;
        }
    }
    return run;
}

void ControlFlowAnalyzer::LinkBasicBlocks(std::vector<BasicBlock> &blocks) {
    // lookup map (Leader Instruction -> Block ID)
    // speeds up finding the block id for leaders, else this shit will be so slow we'll cry on big scripts.
    std::map<LiftedInstruction *, int32_t> leaderToBlockId;
    for (const auto &block : blocks) {
        leaderToBlockId[block.lpHead] = block.dwBlockId;
    }

    std::vector<LiftedInstruction *> preps;
    for (const auto &block : blocks)
        if (Fission::LoopForest::Prepares(block.lpTail->operation))
            preps.push_back(block.lpTail);
    // one nothing runs opens no loop
    std::vector<bool> run;
    if (!preps.empty()) {
        run = ReachedCode(blocks.front().lpHead, static_cast<int32_t>(blocks.back().lpTail - blocks.front().lpHead) + 1);
        std::erase_if(preps, [&](const LiftedInstruction *prep) { return !run[prep - blocks.front().lpHead]; });
    }
    // where code entered at `at` first does something
    const auto through = [&](LiftedInstruction *at) {
        for (size_t hops = 0; hops <= blocks.size() && at >= blocks.front().lpHead && at <= blocks.back().lpTail; ++hops) {
            while (at < blocks.back().lpTail && at->operation == LiftedOperation::NOP)
                ++at;
            if (at->operation != LiftedOperation::JUMP)
                break;
            at += GetJumpOffset(at);
        }
        return at;
    };
    // the prep of the loop a FORNLOOP or FORGLOOP ends a pass of, which its jump names only in compiler layout
    const auto prepOf = [&](LiftedInstruction *latch) -> LiftedInstruction * {
        const auto opens = [&](const LiftedInstruction *prep) {
            return Fission::LoopForest::Prepares(prep->operation) &&
                   (prep->operation == LiftedOperation::FORNPREP) == (latch->operation == LiftedOperation::FORNLOOP);
        };
        const auto own = [&](const LiftedInstruction *prep) { return opens(prep) && prep->operands[0].value.reg == latch->operands[0].value.reg; };
        // the back-edge resumes one word past its operand, so NOPs between the prep and there run only on entry
        auto *const named = latch + GetJumpOffset(latch);
        auto *before = named;
        while (before > blocks.front().lpHead && before->operation == LiftedOperation::NOP)
            --before;
        // where the code was moved, a prep nothing runs can stand there
        if (own(before) && (run[before - blocks.front().lpHead] || !run[latch - blocks.front().lpHead]))
            return before;
        const auto *body = through(named + 1);
        const auto *after = through(latch + 1);
        // of several, the one right ahead
        const auto pick = [&](const auto &belongs) {
            LiftedInstruction *found = nullptr;
            for (auto *prep : preps)
                if ((!found || (found < prep && prep < latch)) && own(prep) && belongs(prep))
                    found = prep;
            return found;
        };
        if (auto *prep = pick([&](LiftedInstruction *at) { return through(at + 1) == body; }))
            return prep;
        // a prep is only ever taken for the one of a numeric loop by the body they share, unless no pass comes back
        if (latch->operation == LiftedOperation::FORNLOOP && GetJumpOffset(latch) != 0)
            return opens(named) ? named : nullptr;
        if (auto *prep = pick([&](LiftedInstruction *at) { return at + GetJumpOffset(at) == latch; }))
            return prep;
        if (auto *prep = pick([&](LiftedInstruction *at) { return through(at + GetJumpOffset(at)) == after; }))
            return prep;
        return opens(named) ? named : nullptr;
    };

    for (size_t i = 0; i < blocks.size(); i++) {
        BasicBlock &currentBlock = blocks[i];

        std::vector<LiftedInstruction *> nextInstructions;

        switch (currentBlock.bTerminator) {
        case BlockTerminator::Fallthrough:
            if (i + 1 < blocks.size())
                nextInstructions.push_back(currentBlock.lpTail + 1);
            break;

        case BlockTerminator::Unconditional: {
            int32_t offset = GetJumpOffset(currentBlock.lpTail);
            nextInstructions.push_back((currentBlock.lpTail) + offset);
            break;
        }

        case BlockTerminator::Conditional: {
            if (Fission::LoopForest::EndsPass(currentBlock.lpTail->operation)) {
                const int32_t offset = GetJumpOffset(currentBlock.lpTail);
                if (auto *prep = prepOf(currentBlock.lpTail)) {
                    // without an offset it goes on behind itself either way
                    if (offset != 0)
                        nextInstructions.push_back(prep);
                    const int32_t header = GetBlockIdAtInstruction(prep, leaderToBlockId);
                    currentBlock.loopHeader = header;
                    blocks.at(header).loopLatch = i;
                    ExplainDetail(currentBlock, "link: {} back-edge selects B{} as loop header", OperationToString(currentBlock.lpTail->operation), header);
                    ExplainDetail(blocks.at(header), "link: B{} {} selects this block as loop header", i, OperationToString(currentBlock.lpTail->operation));
                } else if (offset != 0) {
                    nextInstructions.push_back(currentBlock.lpTail + offset + Fission::LatchBias(currentBlock.lpTail->operation));
                }
                nextInstructions.push_back(currentBlock.lpTail + 1);
                currentBlock.loopLatch = i;
                break;
            }

            if (currentBlock.lpTail->operation == LiftedOperation::JUMPXEQK) {
                ASSERT(currentBlock.lpTail->operands.size() == 4, "missized operands for JUMPXEQK");
                auto isNot = currentBlock.lpTail->operands[3].value.imm.b;

                int32_t offset = GetJumpOffset(currentBlock.lpTail);
                // LiftCondition includes the NOT flag, so jump targets always represent true branches.
                (void)isNot;
                currentBlock.ifStatementTrue = GetBlockIdAtInstruction(currentBlock.lpTail + offset, leaderToBlockId);
                currentBlock.ifStatementFalse = GetBlockIdAtInstruction(currentBlock.lpTail + 1, leaderToBlockId);
                nextInstructions.push_back(currentBlock.lpTail + 1);
                nextInstructions.push_back((currentBlock.lpTail) + offset);
            } else {
                int32_t offset = GetJumpOffset(currentBlock.lpTail);
                // a skip threaded past the loop lands one word short, on a sibling loop's FORNLOOP that reuses these registers
                if (auto *landing = currentBlock.lpTail + offset; currentBlock.lpTail->operation == LiftedOperation::FORNPREP &&
                                                                  landing->operation == LiftedOperation::FORNLOOP &&
                                                                  landing->operands[0].value.reg == currentBlock.lpTail->operands[0].value.reg)
                    if (const auto *opener = prepOf(landing); opener && opener != currentBlock.lpTail)
                        ++offset;

                switch (currentBlock.lpTail->operation) {
                case LiftedOperation::JUMPIFNOT:
                default:
                    nextInstructions.push_back(currentBlock.lpTail + 1);
                    currentBlock.ifStatementFalse = GetBlockIdAtInstruction(currentBlock.lpTail + 1, leaderToBlockId);
                    currentBlock.ifStatementTrue = GetBlockIdAtInstruction(currentBlock.lpTail + offset, leaderToBlockId);
                    nextInstructions.push_back((currentBlock.lpTail) + offset);
                    break;
                case LiftedOperation::JUMPIF:
                    // JUMPIF targets the true branch of LiftCondition's unchanged expression.
                    nextInstructions.push_back((currentBlock.lpTail) + offset);
                    currentBlock.ifStatementTrue = GetBlockIdAtInstruction(currentBlock.lpTail + offset, leaderToBlockId);
                    currentBlock.ifStatementFalse = GetBlockIdAtInstruction(currentBlock.lpTail + 1, leaderToBlockId);
                    nextInstructions.push_back(currentBlock.lpTail + 1);
                    break;

                case LiftedOperation::JUMPIFEQ:
                case LiftedOperation::JUMPIFLE:
                    // Positive comparisons jump when LiftCondition is true.
                    currentBlock.ifStatementTrue = GetBlockIdAtInstruction(currentBlock.lpTail + offset, leaderToBlockId);
                    currentBlock.ifStatementFalse = GetBlockIdAtInstruction(currentBlock.lpTail + 1, leaderToBlockId);
                    nextInstructions.push_back(currentBlock.lpTail + 1);
                    nextInstructions.push_back((currentBlock.lpTail) + offset);
                    break;

                case LiftedOperation::JUMPIFNOTEQ:
                case LiftedOperation::JUMPIFNOTLE:
                case LiftedOperation::JUMPIFNOTLT:
                case LiftedOperation::JUMPIFLT:
                case LiftedOperation::CMPPROTO: // V11. Fallthrough = proto matches, jump = proto does not match.
                    currentBlock.ifStatementFalse = GetBlockIdAtInstruction(currentBlock.lpTail + 1, leaderToBlockId);
                    currentBlock.ifStatementTrue = GetBlockIdAtInstruction(currentBlock.lpTail + offset, leaderToBlockId);
                    nextInstructions.push_back(currentBlock.lpTail + 1);
                    nextInstructions.push_back((currentBlock.lpTail) + offset);
                    break;
                }
            }
            break;
        }

        case BlockTerminator::Return:
            break;

        default:
            break;
        }

        for (LiftedInstruction *targetInst : nextInstructions) {
            int32_t targetBlockId = GetBlockIdAtInstruction(targetInst, leaderToBlockId);
            ASSERT(targetBlockId != -1, "bad parsing or invalid bytecode");

            if (std::ranges::find(currentBlock.successors, targetBlockId) == currentBlock.successors.end())
                currentBlock.successors.push_back(targetBlockId);

            auto &predecessors = blocks[targetBlockId].predecessors;
            if (std::ranges::find(predecessors, currentBlock.dwBlockId) == predecessors.end())
                predecessors.push_back(currentBlock.dwBlockId);
        }

        if (currentBlock.ifStatementTrue && currentBlock.ifStatementFalse) {
            ExplainDetail(
                currentBlock, "link: {} maps true to B{} and false to B{}", OperationToString(currentBlock.lpTail->operation), *currentBlock.ifStatementTrue,
                *currentBlock.ifStatementFalse
            );
        } else if (currentBlock.successors.size() == 1) {
            ExplainDetail(
                currentBlock, "link: {} edge targets B{}", currentBlock.bTerminator == BlockTerminator::Fallthrough ? "fallthrough" : "jump",
                currentBlock.successors.front()
            );
        } else if (currentBlock.successors.empty()) {
            ExplainDetail(currentBlock, "link: no successor; path terminates here");
        }
    }
    if (!blocks.empty() && blocks.back().bTerminator == BlockTerminator::Fallthrough) {
        std::vector<bool> visited(blocks.size(), false);
        std::vector<uint32_t> pending{blocks.back().dwBlockId};
        while (!pending.empty()) {
            Fission::CheckDecompileDeadline();
            const auto id = pending.back();
            pending.pop_back();
            if (id == 0)
                throw Fission::DecompilerError("malformed bytecode: reachable fallthrough past the instruction stream");
            if (visited[id])
                continue;
            visited[id] = true;
            pending.insert(pending.end(), blocks[id].predecessors.begin(), blocks[id].predecessors.end());
        }
    }
}

std::vector<BasicBlock> ControlFlowAnalyzer::PartitionBlocks(LiftedFunction *lpLiftedFunction) {
    std::vector<BasicBlock> basicBlocks;

    size_t totalInstructions = lpLiftedFunction->instructions.size();
    if (totalInstructions == 0)
        return basicBlocks;
    std::vector<uint8_t> leader(totalInstructions, 0);
    leader[0] = 1; // the first instruction of the function is a leader, as it's the start of a simple standard block.

    for (size_t currentIndex = 0; currentIndex < totalInstructions; ++currentIndex) {
        auto instruction = &lpLiftedFunction->instructions.at(currentIndex);
        if (this->IsTerminator(instruction->operation)) {
            if (currentIndex + 1 < totalInstructions)
                leader[currentIndex + 1] = 1;

            // FORNLOOP and FORGLOOP targets must start blocks because other branches can skip to them.
            if (instruction->operation == LiftedOperation::FORNLOOP || instruction->operation == LiftedOperation::FORGLOOP ||
                instruction->operation == LiftedOperation::FORNPREP || instruction->operation == LiftedOperation::FORGPREP ||
                instruction->operation == LiftedOperation::FORGPREP_INEXT || instruction->operation == LiftedOperation::FORGPREP_NEXT ||
                instruction->operation == LiftedOperation::JUMP) {
                leader[currentIndex] = 1;
            }

            if (instruction->operation != LiftedOperation::RETURN) {
                const int32_t offset = GetJumpOffset(instruction);
                int64_t targetIndex = static_cast<int64_t>(currentIndex) + offset;
                if (targetIndex >= 0 && targetIndex < static_cast<int64_t>(totalInstructions)) {
                    leader[static_cast<size_t>(targetIndex)] = 1;
                }
                // where the next pass resumes, which is not behind a prep once the code was moved
                if (const int64_t resumes = targetIndex + 1; Fission::LoopForest::EndsPass(instruction->operation) && resumes >= 0 && resumes < static_cast<int64_t>(totalInstructions))
                    leader[static_cast<size_t>(resumes)] = 1;
            }
        }
    }

    // FORXPREP needs leaders for both body entry and loop exit despite not being a terminator.
    for (size_t currentIndex = 0; currentIndex < totalInstructions; ++currentIndex) {
        auto instruction = &lpLiftedFunction->instructions.at(currentIndex);
        if (instruction->operation == LiftedOperation::FORNPREP || instruction->operation == LiftedOperation::FORGPREP ||
            instruction->operation == LiftedOperation::FORGPREP_INEXT || instruction->operation == LiftedOperation::FORGPREP_NEXT) {
            // a shuffled latch is re-pointed at the prep itself, which must not share a block with the setup before it
            leader[currentIndex] = 1;
            if (currentIndex + 1 < totalInstructions)
                leader[currentIndex + 1] = 1;
            const int32_t offset = GetJumpOffset(instruction);
            int64_t targetIndex = static_cast<int64_t>(currentIndex) + offset;
            if (targetIndex >= 0 && targetIndex < static_cast<int64_t>(totalInstructions))
                leader[static_cast<size_t>(targetIndex)] = 1;
        }
    }

    int32_t blockIdCounter = 0;
    size_t startIndex = 0;

    while (startIndex < totalInstructions) {
        Fission::CheckDecompileDeadline();
        if (!leader[startIndex]) {
            ++startIndex;
            continue;
        }

        size_t endIndex = startIndex + 1;
        while (endIndex < totalInstructions && !leader[endIndex])
            ++endIndex;
        endIndex = (endIndex < totalInstructions ? endIndex : totalInstructions) - 1;

        BasicBlock block;
        block.dwBlockId = blockIdCounter++;
        block.lpHead = &lpLiftedFunction->instructions[startIndex];
        block.lpTail = &lpLiftedFunction->instructions[endIndex];
        LiftedInstruction *tailInst = block.lpTail;

        block.bType = BlockType::Standard;

        // Malformed bytecode may end with JUMP instead of RETURN.
        const LiftedInstruction *lpInstructionsEnd = lpLiftedFunction->instructions.data() + lpLiftedFunction->instructions.size();
        const bool hasNextInst = (tailInst + 1) < lpInstructionsEnd;

        switch (tailInst->operation) {
        case LiftedOperation::JUMP: {
            block.bTerminator = BlockTerminator::Unconditional;

            if (hasNextInst && ((tailInst + 1)->operation == LiftedOperation::FORNLOOP || (tailInst + 1)->operation == LiftedOperation::FORGLOOP)) {
                // Physical adjacency is not logical order in the shuffled hard tier: the jump can
                // target a body block laid out after the latch. Leave the forward role to the loop
                // pass, which compares the target with the actual exit; a backward edge is still a
                // continue candidate.
                const auto jmpOffset = GetJumpOffset(tailInst);
                if (jmpOffset < 0)
                    block.bType = BlockType::Continue;
                ExplainDetail(block, "partition: JUMP before FORxLOOP uses offset {}; role left to loop pass", jmpOffset);
                break;
            }

            auto jmpOffset = GetJumpOffset(tailInst);
            if (jmpOffset < 0) {
                block.bType = BlockType::Continue;
                ExplainDetail(block, "partition: backward JUMP offset {} creates continue/back-edge candidate", jmpOffset);
            } else {
                // Dominance analysis later classifies forward jumps inside loops.
                ExplainDetail(block, "partition: forward JUMP offset {}; loop pass decides break role", jmpOffset);
            }

            break;
        }
        case LiftedOperation::LOADNJUMP: // DO NOT FUCKING ADD FORXPREP OPERATIONS HERE, THEY ARE NOT A TERMINATOR.
            block.bTerminator = BlockTerminator::Unconditional;
            if (GetJumpOffset(tailInst) < 0) {
                block.bType = BlockType::LoopLatch;
                ExplainDetail(block, "partition: LOADNJUMP offset {} creates loop-latch candidate", GetJumpOffset(tailInst));
            } else {
                ExplainDetail(block, "partition: LOADNJUMP offset {} is forward", GetJumpOffset(tailInst));
            }

            break;
        case LiftedOperation::JUMPXEQK: {
            block.bTerminator = BlockTerminator::Conditional;
            // A backward conditional is normally a loop latch, but a long `break` inside a huge loop
            // is lowered as a short backward conditional onto an unconditional jump that leaves the
            // loop forwards (a trampoline). Treating that as the latch ends the body at the break test
            // and silently drops every statement after it.
            const int32_t offset = GetJumpOffset(tailInst);
            const LiftedInstruction *const lpInstructionsBegin = lpLiftedFunction->instructions.data();
            const auto isForwardEscapeTrampoline = [&](int32_t jumpOffset) {
                const LiftedInstruction *target = tailInst + jumpOffset;
                if (target <= lpInstructionsBegin || target > lpInstructionsEnd || target->operation != LiftedOperation::JUMP)
                    return false;
                const int32_t escape = GetJumpOffset(target);
                return escape > 0 && target + escape > tailInst;
            };
            if (offset < 0 && !isForwardEscapeTrampoline(offset)) {
                block.bType = BlockType::LoopLatch;
                ExplainDetail(block, "partition: backward JUMPXEQK offset {} creates loop-latch candidate", offset);
            } else {
                block.bType = BlockType::IfHeader;
                ExplainDetail(block, "partition: forward JUMPXEQK offset {} creates conditional header", offset);
            }
            break;
        }

        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORNPREP: {
            block.bTerminator = BlockTerminator::Conditional;
            block.bType = BlockType::LoopHeader;
            ExplainDetail(block, "partition: {} is loop-preparation opcode", OperationToString(tailInst->operation));
            break;
        }
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
            block.bType = BlockType::IfHeader;
            block.bTerminator = BlockTerminator::Conditional;
            ExplainDetail(block, "partition: {} creates conditional header", OperationToString(tailInst->operation));
            break;
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGLOOP:
            block.bTerminator = BlockTerminator::Conditional;
            block.bType = BlockType::LoopLatch;
            ExplainDetail(block, "partition: {} offset {} creates loop latch", OperationToString(tailInst->operation), GetJumpOffset(tailInst));
            break;
        case LiftedOperation::RETURN:
            block.bTerminator = BlockTerminator::Return;
            block.bType = BlockType::Return;
            ExplainDetail(block, "partition: RETURN terminates function path");
            break;
        default:
            block.bTerminator = BlockTerminator::Fallthrough;
            block.bType = BlockType::Standard;
            ExplainDetail(block, "partition: tail {} falls through", OperationToString(tailInst->operation));
            break;
        }

        basicBlocks.push_back(block);
        startIndex = endIndex + 1;
    }
    return basicBlocks;
}

// Makes every loop end go back to the body its one prep falls into. Copied code can leave an end that goes on at a copy of the
// body, or two preps ahead of one body: where the copies run alike they are made one. Returns whether the code changed.
static bool JoinLoopCopies(LiftedFunction &function) {
    using Fission::LoopForest;
    auto &code = function.instructions;
    const auto size = static_cast<int32_t>(code.size());
    const auto counted = [&](int32_t at) { return code[at].operation == LiftedOperation::FORNPREP || code[at].operation == LiftedOperation::FORNLOOP; };
    const auto pairs = [&](int32_t prep, int32_t latch) {
        return LoopForest::Prepares(code[prep].operation) && counted(prep) == counted(latch) && code[prep].operands[0].value.reg == code[latch].operands[0].value.reg;
    };
    if (std::ranges::none_of(code, [](const LiftedInstruction &instruction) { return LoopForest::Prepares(instruction.operation); }))
        return false;
    const auto run = ReachedCode(code.data(), size);
    bool laidOut = true;
    int32_t open = 0;
    for (int32_t at = 0; at < size && laidOut; ++at)
        if (LoopForest::Prepares(code[at].operation)) {
            ++open;
        } else if (LoopForest::EndsPass(code[at].operation)) {
            --open;
            const int32_t resumes = Fission::JumpTargetOf(code[at], at);
            laidOut = code[at].operands[1].value.imm.n == 0 || (resumes >= 1 && resumes < size && pairs(resumes - 1, at) && (run[resumes - 1] || !run[at]));
        }
    if (laidOut && open == 0)
        return false;
    const auto settle = [&](int32_t at) {
        for (int32_t hops = 0; hops <= size && at >= 0 && at < size; ++hops) {
            if (code[at].operation == LiftedOperation::JUMP && !code[at].operands.empty())
                at = Fission::JumpTargetOf(code[at], at);
            else if (code[at].operation == LiftedOperation::NOP)
                ++at;
            else
                break;
        }
        return at;
    };
    const Fission::ProgramComparison::Program program{code, function.upvalueCloses, function.lpDeserialized->constants};
    const auto alike = [&](int32_t a, int32_t b, std::span<const int32_t> way = {}) {
        Fission::CheckDecompileDeadline();
        Fission::ProgramComparison comparison{program, program};
        return comparison.RunsAlikeKnowingConstants(a, b, way) || comparison.RunsAlikeKnowingConstants(b, a, way);
    };
    // the one instruction run right before each, or -1 and -2 for none and several
    std::vector<int32_t> before(static_cast<size_t>(size), -1);
    for (int32_t at = 0; at < size; ++at) {
        const auto operation = code[at].operation;
        if (!run[at] || operation == LiftedOperation::RETURN)
            continue;
        const auto leads = [&](int32_t to) {
            if (to >= 0 && to < size)
                before[to] = before[to] == -1 ? at : -2;
        };
        const bool jumps = operation != LiftedOperation::NOP && ControlFlowAnalyzer::JumpOperand(operation) && !code[at].operands.empty();
        if (jumps)
            leads(Fission::JumpTargetOf(code[at], at));
        if (!jumps || (operation != LiftedOperation::JUMP && operation != LiftedOperation::LOADNJUMP))
            leads(at + 1);
    }
    const auto wayTo = [&](int32_t at) {
        std::vector<int32_t> way;
        while (before[at] >= 0 && way.size() < static_cast<size_t>(size))
            way.push_back(at = before[at]);
        std::ranges::reverse(way);
        return way;
    };
    std::vector<int32_t> preps, latches;
    for (int32_t at = 0; at < size; ++at)
        if (run[at] && LoopForest::Prepares(code[at].operation))
            preps.push_back(at);
        else if (run[at] && LoopForest::EndsPass(code[at].operation) && code[at].operands[1].value.imm.n != 0)
            latches.push_back(at);
    // a generic loop starts at its end, which asks for the first values
    const auto starts = [&](int32_t prep) { return settle(counted(prep) ? prep + 1 : Fission::JumpTargetOf(code[prep], prep)); };
    const auto resumesAt = [&](int32_t prep, int32_t latch) {
        return pairs(prep, latch) && starts(prep) == (counted(latch) ? settle(Fission::JumpTargetOf(code[latch], latch)) : latch);
    };
    const auto ends = [&](int32_t prep) { return std::ranges::any_of(latches, [&](int32_t latch) { return resumesAt(prep, latch); }); };
    bool changed = false;
    // ends of one loop that go on at the same places are one; a generic prep names the one to keep
    for (auto &latch : latches) {
        const auto &end = code[latch];
        const auto kept = std::ranges::find_if(latches, [&](int32_t at) {
            const auto &other = code[at];
            return at != latch && other.operation == end.operation && other.operands.size() == end.operands.size() &&
                   other.operands[0].Matches(end.operands[0]) && (end.operands.size() < 3 || other.operands[2].Matches(end.operands[2])) &&
                   settle(Fission::JumpTargetOf(other, at)) == settle(Fission::JumpTargetOf(end, latch)) && settle(at + 1) == settle(latch + 1);
        });
        const auto named = [&](int32_t at) { return std::ranges::any_of(preps, [&](int32_t prep) { return Fission::JumpTargetOf(code[prep], prep) == at; }); };
        if (kept == latches.end() || named(latch))
            continue;
        LiftedOperand offset{};
        offset.type = LiftedOperandType::ImmediateInteger;
        code[latch].operation = LiftedOperation::JUMP;
        code[latch].operands = {offset};
        Fission::PointJumpAt(code[latch], latch, *kept);
        changed = true;
    }
    std::erase_if(latches, [&](int32_t at) { return !LoopForest::EndsPass(code[at].operation); });
    // two preps ahead of one body, or one no pass comes back to
    for (const int32_t other : preps)
        for (const int32_t kept : preps) {
            if (kept == other || code[kept].operation != code[other].operation || code[kept].operands[0].value.reg != code[other].operands[0].value.reg)
                continue;
            if (starts(kept) == starts(other) ? kept > other : !ends(kept) || ends(other))
                continue;
            if (!alike(kept, other, wayTo(other)))
                continue;
            LiftedOperand offset{};
            offset.type = LiftedOperandType::ImmediateInteger;
            code[other].operation = LiftedOperation::JUMP;
            code[other].operands = {offset};
            Fission::PointJumpAt(code[other], other, kept);
            changed = true;
            break;
        }
    std::erase_if(preps, [&](int32_t at) { return !LoopForest::Prepares(code[at].operation); });
    for (const int32_t latch : latches) {
        const int32_t resumes = Fission::JumpTargetOf(code[latch], latch);
        if (const auto own = std::ranges::find_if(preps, [&](int32_t prep) { return resumesAt(prep, latch); }); own != preps.end()) {
            // a body that begins with a jump out sends the end there too; it goes back to the body in compiler layout
            if (*own < latch && resumes > latch && alike(*own + 1, resumes)) {
                Fission::PointJumpAt(code[latch], latch, *own + 1);
                changed = true;
            }
            continue;
        }
        const auto prep = std::ranges::find_if(preps, [&](int32_t at) { return pairs(at, latch) && alike(at + 1, resumes); });
        if (prep == preps.end())
            continue;
        Fission::PointJumpAt(code[latch], latch, *prep + 1);
        changed = true;
    }
    // a numeric prep leaves by naming an end of the loop: one a dropped copy left behind ends no pass
    for (const int32_t prep : preps) {
        const int32_t named = Fission::JumpTargetOf(code[prep], prep);
        if (!changed || !counted(prep) || named < 0 || named >= size || !pairs(prep, named))
            continue;
        const auto end = std::ranges::find_if(latches, [&](int32_t at) { return at != named && resumesAt(prep, at) && settle(at + 1) == settle(named + 1); });
        if (end == latches.end())
            continue;
        Fission::PointJumpAt(code[prep], prep, *end);
        if (ReachedCode(code.data(), size)[named])
            Fission::PointJumpAt(code[prep], prep, named);
    }
    return changed;
}

// Where an instruction's jump lands: a FORNPREP that names the end of its loop goes on behind it.
static int32_t LandsAt(const std::vector<LiftedInstruction> &code, int32_t at) {
    const auto &instruction = code[at];
    const int32_t target = Fission::JumpTargetOf(instruction, at);
    const bool end = instruction.operation == LiftedOperation::FORNPREP && target >= 0 && static_cast<size_t>(target) < code.size() &&
                     code[target].operation == LiftedOperation::FORNLOOP && code[target].operands[0].value.reg == instruction.operands[0].value.reg;
    return end ? target + 1 : target;
}

// Which instructions the entry gets to, and for each the ones run right before it.
static std::pair<std::vector<bool>, std::vector<std::vector<int32_t>>> WaysThrough(const std::vector<LiftedInstruction> &code) {
    std::vector<bool> run(code.size(), false);
    std::vector<std::vector<int32_t>> before(code.size());
    for (std::vector<int32_t> pending{0}; !pending.empty();) {
        const int32_t at = pending.back();
        pending.pop_back();
        if (run[at])
            continue;
        run[at] = true;
        const auto operation = code[at].operation;
        const auto leads = [&](int32_t to) {
            if (to >= 0 && static_cast<size_t>(to) < code.size()) {
                before[to].push_back(at);
                pending.push_back(to);
            }
        };
        if (operation == LiftedOperation::RETURN)
            continue;
        const bool jumps = operation != LiftedOperation::NOP && ControlFlowAnalyzer::JumpOperand(operation) && !code[at].operands.empty();
        if (jumps)
            leads(LandsAt(code, at));
        if (!jumps || (operation != LiftedOperation::JUMP && operation != LiftedOperation::LOADNJUMP))
            leads(at + 1);
    }
    return {std::move(run), std::move(before)};
}

// A test of a numeric loop's counter against itself goes one way: inside the loop it is a number, and no NaN passes the loop's own test.
static bool FoldCounterSelfTests(LiftedFunction &lifted) {
    auto &code = lifted.instructions;
    // whether a value goes the jump's way when it equals itself
    const auto jumps = [](LiftedOperation operation) -> std::optional<bool> {
        switch (operation) {
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFNOTLT:
            return true;
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFLT:
            return false;
        default:
            return std::nullopt;
        }
    };
    std::vector<int32_t> tests;
    for (int32_t at = 0; at < static_cast<int32_t>(code.size()); ++at)
        if (const auto &ops = code[at].operands; jumps(code[at].operation) && ops.size() > 2 && ops[0].type == LiftedOperandType::Register &&
                                                 ops[2].type == LiftedOperandType::Register && ops[0].value.reg == ops[2].value.reg)
            tests.push_back(at);
    if (tests.empty())
        return false;
    const auto [run, before] = WaysThrough(code);
    const auto counts = [&](int32_t test) {
        const uint8_t reg = code[test].operands[0].value.reg;
        std::vector<int32_t> pending{test};
        boost::unordered_flat_set<int32_t> seen{test};
        while (!pending.empty()) {
            Fission::CheckDecompileDeadline();
            const int32_t at = pending.back();
            pending.pop_back();
            if (at == 0)
                return false;
            for (const int32_t from : before[at]) {
                const auto &instruction = code[from];
                const bool prep = instruction.operation == LiftedOperation::FORNPREP;
                if ((prep || instruction.operation == LiftedOperation::FORNLOOP) && instruction.operands[0].value.reg + 2 == reg) {
                    if (at != (prep ? from + 1 : LandsAt(code, from)) || LandsAt(code, from) == from + 1)
                        return false;
                } else if (Fission::RegistersChanged(instruction).test(reg)) {
                    return false;
                } else if (seen.insert(from).second) {
                    pending.push_back(from);
                }
            }
        }
        return true;
    };
    std::erase_if(tests, [&](int32_t at) { return !run[at] || !counts(at); });
    for (const int32_t at : tests) {
        const int32_t target = LandsAt(code, at);
        const bool taken = *jumps(code[at].operation);
        LiftedOperand offset{};
        offset.type = LiftedOperandType::ImmediateInteger;
        code[at].operation = taken ? LiftedOperation::JUMP : LiftedOperation::NOP;
        code[at].operands.clear();
        if (taken) {
            code[at].operands.push_back(offset);
            Fission::PointJumpAt(code[at], at, target);
        }
    }
    return !tests.empty();
}

// Copies of blocks appended past the end of a function's stream, with the stream position each one copies.
struct AppendedCopies {
    std::vector<LiftedInstruction> instructions;
    std::vector<int32_t> origin;
};
static void CommitRegionCopies(LiftedFunction &lifted, int32_t size, AppendedCopies &copies);

// Whether the step in `reg` counts up where `at` runs: every way there has to load it as a number.
static std::optional<bool> StepsUp(const LiftedFunction &lifted, const std::vector<std::vector<int32_t>> &before, int32_t at, uint8_t reg) {
    std::optional<bool> up;
    std::vector<int32_t> pending = before[at];
    boost::unordered_flat_set<int32_t> seen(pending.begin(), pending.end());
    while (!pending.empty()) {
        Fission::CheckDecompileDeadline();
        const int32_t pc = pending.back();
        pending.pop_back();
        const auto &instruction = lifted.instructions[pc];
        // entering a loop makes numbers of its three registers, and going round it changes only the counter
        const bool counts = instruction.operation == LiftedOperation::FORNPREP ||
                            (instruction.operation == LiftedOperation::FORNLOOP && instruction.operands[0].value.reg + 2 != reg);
        if (!counts && Fission::RegistersChanged(instruction).test(reg)) {
            if (instruction.operation != LiftedOperation::LOAD || instruction.operands.size() < 2)
                return std::nullopt;
            std::optional<double> step;
            if (const auto &value = instruction.operands[1]; value.type == LiftedOperandType::ImmediateInteger) {
                step = value.value.imm.n;
            } else if (value.type == LiftedOperandType::ImmediateConstant && value.value.imm.k >= 0 &&
                       static_cast<size_t>(value.value.imm.k) < lifted.lpDeserialized->constants.size()) {
                const auto &constant = lifted.lpDeserialized->constants[value.value.imm.k];
                if (const auto *number = std::get_if<LuauNumber>(&constant.constantData); number && constant.kType == LUA_TNUMBER)
                    step = *number;
            }
            if (!step || (up && *up != (0 < *step)))
                return std::nullopt;
            up = 0 < *step;
            continue;
        }
        if (pc == 0 || before[pc].empty())
            return std::nullopt;
        for (const int32_t from : before[pc])
            if (seen.insert(from).second)
                pending.push_back(from);
    }
    return up;
}

static bool RunsAlike(const LiftedFunction &lifted, int32_t a, int32_t b);

// A compiler's `for` begins at one FORNPREP, ends its passes at one FORNLOOP and leaves its counter alone. Where code does not, both
// become the step and the tests they stand for, which any loop can hold.
// `ask` only tells whether there are such loops.
static bool SpellOutCounters(LiftedFunction &lifted, bool ask = false) {
    auto &code = lifted.instructions;
    const auto size = static_cast<int32_t>(code.size());
    const auto prepares = [&](int32_t at) { return code[at].operation == LiftedOperation::FORNPREP; };
    const auto ends = [&](int32_t at) { return code[at].operation == LiftedOperation::FORNLOOP; };
    if (std::ranges::none_of(code, [](const LiftedInstruction &instruction) {
            return instruction.operation == LiftedOperation::FORNPREP || instruction.operation == LiftedOperation::FORNLOOP;
        }))
        return false;
    const auto baseOf = [&](int32_t at) { return static_cast<uint8_t>(code[at].operands[0].value.reg); };
    const auto settle = [&](int32_t at) {
        for (int32_t hops = 0; hops <= size && at >= 0 && at < size; ++hops) {
            if (code[at].operation == LiftedOperation::JUMP && !code[at].operands.empty())
                at = Fission::JumpTargetOf(code[at], at);
            else if (code[at].operation == LiftedOperation::NOP)
                ++at;
            else
                break;
        }
        return at;
    };
    const auto targetOf = [&](int32_t at) { return LandsAt(code, at); };
    const auto [run, before] = WaysThrough(code);

    struct Counter {
        std::vector<int32_t> preps, latches;
    };
    // by the block a pass starts at and the base register
    std::map<std::pair<int32_t, uint8_t>, Counter> counters;
    for (int32_t at = 0; at < size; ++at)
        if (run[at] && prepares(at))
            counters[{settle(at + 1), baseOf(at)}].preps.push_back(at);
        else if (run[at] && ends(at) && code[at].operands[1].value.imm.n != 0)
            counters[{settle(targetOf(at)), baseOf(at)}].latches.push_back(at);

    const auto plain = [&](const Counter &counter, uint8_t base) {
        if (counter.preps.size() != 1 || counter.latches.size() > 1)
            return false;
        const int32_t prep = counter.preps.front();
        if (counter.latches.empty()) {
            const int32_t named = Fission::JumpTargetOf(code[prep], prep);
            return named >= 0 && named < size && ends(named) && baseOf(named) == base && (!run[named] || code[named].operands[1].value.imm.n == 0);
        }
        const int32_t latch = counter.latches.front();
        // a compiler gives each way out its own copy of a short tail
        if (const int32_t skipped = settle(targetOf(prep)), done = settle(latch + 1); skipped != done && !RunsAlike(lifted, skipped, done))
            return false;
        std::vector<int32_t> pending{latch};
        boost::unordered_flat_set<int32_t> inside{latch, prep};
        while (!pending.empty()) {
            Fission::CheckDecompileDeadline();
            const int32_t at = pending.back();
            pending.pop_back();
            // entered other than at its start
            if (at == 0)
                return false;
            if (at != latch)
                if (const auto changed = Fission::RegistersChanged(code[at]); changed.test(base) || changed.test(base + 1) || changed.test(base + 2))
                    return false;
            for (const int32_t from : before[at])
                if (inside.insert(from).second)
                    pending.push_back(from);
        }
        return true;
    };

    std::set<int32_t> repeated; // bodies some end goes back to
    for (const auto &[place, counter] : counters)
        if (!counter.latches.empty())
            repeated.insert(place.first);
    const auto placeOf = [&](int32_t prep) { return std::pair{settle(prep + 1), baseOf(prep)}; };
    std::set<std::pair<int32_t, uint8_t>> strange;
    for (const auto &[place, counter] : counters)
        if (!plain(counter, place.second))
            strange.insert(place);
    // by end: the starts its loop is entered at, which may lead into the middle of a pass
    std::map<int32_t, std::vector<int32_t>> starts;
    for (std::vector<std::pair<int32_t, uint8_t>> open(strange.begin(), strange.end()); !open.empty();) {
        const auto place = open.back();
        open.pop_back();
        for (const int32_t latch : counters.at(place).latches) {
            std::vector<int32_t> pending{latch};
            boost::unordered_flat_set<int32_t> seen{latch};
            while (!pending.empty()) {
                Fission::CheckDecompileDeadline();
                const int32_t at = pending.back();
                pending.pop_back();
                if (prepares(at) && baseOf(at) == place.second) {
                    starts[latch].push_back(at);
                    if (strange.insert(placeOf(at)).second)
                        open.push_back(placeOf(at));
                    continue;
                }
                for (const int32_t from : before[at])
                    if (seen.insert(from).second)
                        pending.push_back(from);
            }
        }
    }
    std::erase_if(counters, [&](const auto &entry) { return !strange.contains(entry.first); });
    if (ask)
        return !counters.empty();
    AppendedCopies copies;
    bool changed = false;
    // no pass of such a loop reaches its end; where the skip was sent straight on, it names no end either and gets one that nothing runs
    std::erase_if(counters, [&](const auto &entry) {
        const auto &[body, first] = entry.first;
        if (entry.second.preps.size() != 1 || first > 253 || repeated.contains(body))
            return false;
        const int32_t prep = entry.second.preps.front(), end = size + static_cast<int32_t>(copies.instructions.size());
        if (std::ranges::any_of(starts, [&](const auto &entered) { return std::ranges::contains(entered.second, prep); }))
            return false;
        LiftedOperand base{}, index{}, offset{};
        base.type = index.type = LiftedOperandType::Register;
        base.value.reg = first;
        index.value.reg = static_cast<uint8_t>(first + 2);
        offset.type = LiftedOperandType::ImmediateInteger;
        LiftedInstruction latch{LiftedOperation::FORNLOOP, end, {base, offset, index}}, leave{LiftedOperation::JUMP, end + 1, {offset}};
        Fission::PointJumpAt(latch, end, prep + 1);
        Fission::PointJumpAt(leave, end + 1, targetOf(prep));
        copies.instructions.push_back(std::move(latch));
        copies.instructions.push_back(std::move(leave));
        copies.origin.insert(copies.origin.end(), {prep, prep});
        Fission::PointJumpAt(code[prep], prep, end);
        return changed = true;
    });
    // which way each end counts; the ends around one body are spelled out together or not at all
    std::map<int32_t, bool> up;
    boost::unordered_flat_set<int32_t> kept;
    for (const auto &[place, counter] : counters)
        for (const auto &sites : {counter.preps, counter.latches})
            for (const int32_t at : sites)
                if (const auto direction = place.second > 253 ? std::nullopt : StepsUp(lifted, before, at, place.second + 1))
                    up.emplace(at, *direction);
                else
                    kept.insert(place.first);
    for (bool more = true; std::exchange(more, false);)
        for (const auto &[latch, entered] : starts)
            for (const int32_t prep : entered)
                if (const int32_t body = settle(targetOf(latch)), begun = placeOf(prep).first; kept.contains(body) != kept.contains(begun))
                    kept.insert({body, begun}), more = true;

    for (const auto &[place, counter] : counters) {
        const uint8_t base = place.second;
        if (kept.contains(place.first))
            continue;
        const auto test = [&](LiftedOperation operation, bool counts, int32_t at, int32_t target) {
            const auto left = static_cast<uint8_t>(counts ? base + 2 : base), right = static_cast<uint8_t>(counts ? base : base + 2);
            LiftedOperand first{}, offset{}, second{};
            first.type = second.type = LiftedOperandType::Register;
            first.value.reg = left;
            second.value.reg = right;
            offset.type = LiftedOperandType::ImmediateInteger;
            LiftedInstruction instruction{operation, at, {first, offset, second}};
            Fission::PointJumpAt(instruction, at, target);
            return instruction;
        };
        // a loop left as it is that skips by one of these ends goes where the end did
        for (int32_t at = 0; at < size; ++at)
            if (prepares(at) && !std::ranges::contains(counter.preps, at) && std::ranges::contains(counter.latches, Fission::JumpTargetOf(code[at], at)))
                Fission::PointJumpAt(code[at], at, targetOf(at));
        for (const int32_t at : counter.preps) {
            auto skip = test(LiftedOperation::JUMPIFNOTLE, up.at(at), at, targetOf(at));
            code[at].operation = skip.operation;
            code[at].operands = skip.operands;
        }
        for (const int32_t at : counter.latches) {
            const int32_t body = targetOf(at), next = size + static_cast<int32_t>(copies.instructions.size());
            LiftedOperand index{}, step{}, offset{};
            index.type = step.type = LiftedOperandType::Register;
            index.value.reg = static_cast<uint8_t>(base + 2);
            step.value.reg = static_cast<uint8_t>(base + 1);
            offset.type = LiftedOperandType::ImmediateInteger;
            copies.instructions.push_back(LiftedInstruction{LiftedOperation::ADD, next, {index, index, step}});
            LiftedInstruction leave{LiftedOperation::JUMP, next + 1, {offset}}, enter{LiftedOperation::JUMP, at, {offset}};
            // the test ahead of the loop is this one, where both leave for one place
            const auto same = std::ranges::find_if(counter.preps, [&](int32_t prep) {
                return up.at(prep) == up.at(at) && settle(targetOf(prep)) == settle(at + 1);
            });
            if (same == counter.preps.end()) {
                copies.instructions.push_back(test(LiftedOperation::JUMPIFLE, up.at(at), next + 1, body));
                copies.origin.push_back(at);
                leave.instructionIndex = next + 2;
            }
            Fission::PointJumpAt(leave, leave.instructionIndex, same == counter.preps.end() ? at + 1 : *same);
            Fission::PointJumpAt(enter, at, next);
            copies.instructions.push_back(std::move(leave));
            copies.origin.insert(copies.origin.end(), {at, at});
            code[at].operation = enter.operation;
            code[at].operands = enter.operands;
        }
        changed = true;
    }
    if (!copies.instructions.empty())
        CommitRegionCopies(lifted, size, copies);
    return changed;
}

// A generic loop's prep jumps to its end, and the code behind the prep is taken for the body. Where the end goes on elsewhere, the prep
// moves ahead of a jump there.
static void PutPrepsAheadOfBodies(LiftedFunction &lifted) {
    auto &code = lifted.instructions;
    const auto size = static_cast<int32_t>(code.size());
    const auto settle = [&](int32_t at) {
        for (int32_t hops = 0; hops <= size && at >= 0 && at < size; ++hops) {
            if (code[at].operation == LiftedOperation::JUMP && !code[at].operands.empty())
                at = Fission::JumpTargetOf(code[at], at);
            else if (code[at].operation == LiftedOperation::NOP)
                ++at;
            else
                break;
        }
        return at;
    };
    std::bitset<256> captured;
    for (const auto &instruction : code)
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && EffectiveCaptureMode(instruction) == LCT_REF)
            captured.set(static_cast<uint8_t>(instruction.operands[1].value.reg));
    // goes from a prep's target to the end of its loop over code the prep may as well come after
    const auto findEnd = [&](int32_t at, uint8_t base, std::vector<int32_t> &between) {
        for (int32_t steps = 0; steps <= size; ++steps) {
            at = settle(at);
            if (at < 0 || at >= size)
                return -1;
            const auto &instruction = code[at];
            switch (instruction.operation) {
            case LiftedOperation::FORGLOOP:
                return instruction.operands[0].value.reg == base ? at : -1;
            case LiftedOperation::LOAD:
            case LiftedOperation::MOVE:
            case LiftedOperation::NOT:
            case LiftedOperation::AND:
            case LiftedOperation::OR:
            case LiftedOperation::ANDK:
            case LiftedOperation::ORK:
            case LiftedOperation::NEWTABLE:
                break;
            default:
                return -1;
            }
            const auto changed = Fission::RegistersChanged(instruction), touched = changed | Fission::RegistersRead(instruction);
            if ((changed & captured).any() || touched.test(base) || touched.test(base + 1) || touched.test(base + 2))
                return -1;
            between.push_back(at++);
        }
        return -1;
    };
    struct Prep {
        int32_t at, end, body;
        std::vector<int32_t> between;
    };
    std::vector<Prep> preps;
    boost::unordered_flat_map<int32_t, int32_t> movedTo; // a loop's end -> its prep's new place, once one of its preps has to move
    for (int32_t at = 0; at < size; ++at) {
        if (!Fission::LoopForest::Prepares(code[at].operation) || code[at].operation == LiftedOperation::FORNPREP)
            continue;
        Prep prep{at, -1, -1, {}};
        prep.end = findEnd(Fission::JumpTargetOf(code[at], at), static_cast<uint8_t>(code[at].operands[0].value.reg), prep.between);
        if (prep.end < 0)
            continue;
        prep.body = Fission::JumpTargetOf(code[prep.end], prep.end);
        if (prep.body < 0 || prep.body >= size)
            continue;
        if (!prep.between.empty() || settle(at + 1) != settle(prep.body)) {
            // a body that only leaves for a return holds a copy of it, and the loop's end names the other
            if (const int32_t target = settle(prep.body); prep.between.empty() && target >= 0 && target < size &&
                                                          code[at + 1].operation == LiftedOperation::RETURN && SameInstruction(code[at + 1], code[target])) {
                Fission::PointJumpAt(code[prep.end], prep.end, at + 1);
                continue;
            }
            movedTo.emplace(prep.end, -1);
        }
        preps.push_back(std::move(prep));
    }
    AppendedCopies copies;
    for (const auto &[at, end, body, between] : preps) {
        const auto place = movedTo.find(end);
        if (place == movedTo.end())
            continue;
        const int32_t first = size + static_cast<int32_t>(copies.instructions.size());
        for (const int32_t from : between) {
            copies.instructions.push_back(code[from]);
            copies.origin.push_back(from);
        }
        const int32_t moved = size + static_cast<int32_t>(copies.instructions.size());
        LiftedOperand offset{};
        offset.type = LiftedOperandType::ImmediateInteger;
        LiftedInstruction enter{LiftedOperation::JUMP, moved + 1, {offset}};
        if (place->second < 0) {
            LiftedInstruction prep = code[at];
            Fission::PointJumpAt(prep, moved, end);
            Fission::PointJumpAt(enter, moved + 1, body);
            copies.instructions.push_back(std::move(prep));
            copies.instructions.push_back(std::move(enter));
            copies.origin.insert(copies.origin.end(), {at, at});
            Fission::PointJumpAt(code[end], end, moved + 1);
            place->second = moved;
        } else if (copies.instructions[place->second - size].operation == code[at].operation) {
            enter.instructionIndex = moved;
            Fission::PointJumpAt(enter, moved, place->second);
            copies.instructions.push_back(std::move(enter));
            copies.origin.push_back(at);
        } else
            continue;
        code[at].operation = LiftedOperation::JUMP;
        code[at].operands = {offset};
        Fission::PointJumpAt(code[at], at, first);
    }
    if (!copies.instructions.empty())
        CommitRegionCopies(lifted, size, copies);
}

AnalyzedFunction ControlFlowAnalyzer::DetermineBasicBlocksInternal(LiftedFunction *lpLiftedFunction) {
    FoldCounterSelfTests(*lpLiftedFunction);
    PutPrepsAheadOfBodies(*lpLiftedFunction);
    JoinLoopCopies(*lpLiftedFunction);
    SetDebugFunction(lpLiftedFunction);
    auto basicBlocks = PartitionBlocks(lpLiftedFunction);

    std::vector<AnalyzedFunction> subfuncs;
    // growth would copy whole subtrees: AnalyzedFunction's move is not noexcept
    subfuncs.reserve(lpLiftedFunction->subfunctions.size());
    for (auto &func : lpLiftedFunction->subfunctions)
        subfuncs.push_back(DetermineBasicBlocksInternal(&func));

    return AnalyzedFunction{lpLiftedFunction, std::move(basicBlocks), {}, {}, std::move(subfuncs), {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}};
}

void ControlFlowAnalyzer::OptimiseGraphInternal(std::vector<BasicBlock> &blocks) {
    bool changed = true;
    while (changed) {
        Fission::CheckDecompileDeadline();
        changed = false;

        for (auto &block : blocks) {
            if (block.bType == BlockType::Error)
                continue; // deleted/dead

            bool isEmpty = true;
            for (LiftedInstruction *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                if (((inst->operation != LiftedOperation::NOP && !IsTerminator(inst->operation)) || inst->operation == LiftedOperation::JUMP ||
                     inst->operation == LiftedOperation::LOADNJUMP) ||
                    inst->operation == LiftedOperation::FORNLOOP || inst->operation == LiftedOperation::FORGLOOP) {
                    isEmpty = false; // meaningful operations present.
                    break;
                }
            }

            // we can only optimize the graph if the successor is only one, and it's unconditional/fallthrough, else we will fuck things up.
            if (isEmpty && block.successors.size() == 1) {
                int32_t currentId = block.dwBlockId;
                int32_t targetId = block.successors[0];

                if (currentId == 0)
                    continue;

                if (targetId == currentId)
                    continue;

                // Redirect predecessors before removing this block.

                auto &targetPreds = blocks[targetId].predecessors;
                if (!block.predecessors.empty())
                    std::erase(targetPreds, currentId);
                boost::unordered_flat_set<uint32_t> presentPreds(targetPreds.begin(), targetPreds.end());
                for (int32_t predecesorId : block.predecessors) {
                    BasicBlock &predBlock = blocks[predecesorId];

                    for (size_t i = 0; i < predBlock.successors.size(); ++i) {
                        if (predBlock.successors[i] == static_cast<uint32_t>(currentId))
                            predBlock.successors[i] = targetId; // reassign to this block's target.
                    }

                    auto updateRef = [&](std::optional<uint32_t> &field) {
                        if (field.has_value() && *field == static_cast<uint32_t>(currentId))
                            field = targetId;
                    };
                    updateRef(predBlock.ifStatementTrue);
                    updateRef(predBlock.ifStatementFalse);
                    updateRef(predBlock.loopHeader);
                    updateRef(predBlock.loopLatch);
                    updateRef(predBlock.loopExit);

                    if (presentPreds.insert(static_cast<uint32_t>(predecesorId)).second)
                        targetPreds.push_back(predecesorId);
                }

                block.bType = BlockType::Dead; // mark dead
                block.bBypassed = !block.predecessors.empty();
                Explain(block, "optimize: empty forwarding block removed; predecessors redirected to B{}", targetId);
                block.successors.clear();
                block.predecessors.clear();

                changed = true; // reanalyze graph.
            }
        }
    }
}

// whether a depth-first back edge enters a block that does not dominate its source
template <class Dominates> static bool Irreducible(const std::vector<BasicBlock> &blocks, const Dominates &dominates) {
    if (blocks.empty())
        return false;
    std::vector<uint8_t> state(blocks.size(), 0); // 0 unseen, 1 on the DFS stack, 2 done
    std::vector<std::pair<uint32_t, size_t>> stack{{0, 0}};
    state[0] = 1;
    while (!stack.empty()) {
        auto &[id, next] = stack.back();
        if (next == blocks[id].successors.size()) {
            state[id] = 2;
            stack.pop_back();
            continue;
        }
        const uint32_t succ = blocks[id].successors[next++];
        if (succ >= blocks.size())
            continue;
        if (state[succ] == 1 && !dominates(static_cast<int32_t>(succ), static_cast<int32_t>(id)))
            return true;
        if (state[succ] == 0) {
            state[succ] = 1;
            stack.emplace_back(succ, 0);
        }
    }
    return false;
}

// Whether the block, up to its test, writes a register it was handed a value in: an assignment, which no loop condition holds.
static bool Reassigns(const BasicBlock &block) {
    std::bitset<256> liveIn, written;
    for (const auto *inst = block.lpHead; inst && inst < block.lpTail; ++inst) {
        std::bitset<256> writes;
        for (size_t idx = 0; idx < inst->operands.size(); ++idx) {
            if (inst->operands[idx].type != LiftedOperandType::Register)
                continue;
            const uint8_t reg = inst->operands[idx].value.reg;
            const AccessType access = SSABuilder::GetRegisterAccess(*inst, idx);
            if ((access == AccessType::Read || access == AccessType::ReadWrite) && !written.test(reg))
                liveIn.set(reg);
            if (access == AccessType::Write || access == AccessType::ReadWrite)
                writes.set(reg);
        }
        for (const int reg : SSABuilder::GetImplicitDefinitions(*inst))
            if (reg >= 0 && reg < 256)
                writes.set(static_cast<size_t>(reg));
        if ((writes & liveIn).any())
            return true;
        written |= writes;
    }
    return false;
}

// Whether the jump ends a value arm that skips its sibling: both arms of one branch meet in the test.
static bool JumpsOverSibling(const std::vector<BasicBlock> &blocks, const BasicBlock &jump, const BasicBlock &test) {
    const BasicBlock *arm = &jump;
    for (size_t hops = 0; hops < blocks.size() && arm->predecessors.size() == 1; ++hops) {
        const auto &previous = blocks[arm->predecessors.front()];
        if (previous.bTerminator == BlockTerminator::Conditional || previous.successors.size() != 1)
            break;
        arm = &previous;
    }
    if (arm->predecessors.size() != 1)
        return false;
    const auto &branch = blocks[arm->predecessors.front()];
    if (branch.bTerminator != BlockTerminator::Conditional || branch.successors.size() != 2)
        return false;
    const auto &sibling = blocks[branch.successors.front() == arm->dwBlockId ? branch.successors.back() : branch.successors.front()];
    return sibling.predecessors.size() == 1 && sibling.successors.size() == 1 && sibling.successors.front() == test.dwBlockId &&
           sibling.lpTail + 1 == test.lpHead && jump.lpTail < sibling.lpHead;
}

static LoopBlockFlags LoopFlagOf(const Fission::LoopInfo &loop, const BasicBlock &header) {
    switch (loop.kind) {
    case Fission::LoopInfo::Kind::Numeric:
        return LoopBlockFlags::ForNumericLoop;
    case Fission::LoopInfo::Kind::Generic:
        return header.lpTail->operation == LiftedOperation::FORGPREP_INEXT  ? LoopBlockFlags::ForGeneralLoop_Indexed
               : header.lpTail->operation == LiftedOperation::FORGPREP_NEXT ? LoopBlockFlags::ForGeneralLoop_Pairs
                                                                            : LoopBlockFlags::ForGeneralLoop;
    case Fission::LoopInfo::Kind::Repeat:
        return LoopBlockFlags::RepeatUntilLoop;
    case Fission::LoopInfo::Kind::While:
    case Fission::LoopInfo::Kind::Endless:
        break;
    }
    return LoopBlockFlags::WhileLoop;
}

static const char *LoopKindName(Fission::LoopInfo::Kind kind) {
    switch (kind) {
    case Fission::LoopInfo::Kind::Numeric:
        return "numeric for";
    case Fission::LoopInfo::Kind::Generic:
        return "generic for";
    case Fission::LoopInfo::Kind::While:
        return "while";
    case Fission::LoopInfo::Kind::Repeat:
        return "repeat";
    case Fission::LoopInfo::Kind::Endless:
        break;
    }
    return "endless";
}

void ControlFlowAnalyzer::IdentifyStructuresInternal(AnalyzedFunction &func) {
    auto &blocks = func.basicBlocks;
    func.loopTable = {};
    if (blocks.empty())
        return;
    // blocks fresh from linking still have edges from code nothing reaches
    if (std::ranges::none_of(blocks, [](const BasicBlock &block) { return block.bType == BlockType::Dead; }))
        PruneUnreachableBlocks(blocks);

    const bool relaid = func.relaid = m_relaid.contains(func.lpLiftedFunction);
    std::optional<Fission::LoopForest> forest;
    for (forest.emplace(func, relaid); !forest->LooseJumpsBack().empty(); forest.emplace(func, relaid)) {
        if (!GiveJumpsBack(func, forest->LooseJumpsBack()))
            throw Fission::DecompilerError("a conditional jump back to a loop header has no block of its own");
        blocks = PartitionBlocks(func.lpLiftedFunction);
        LinkBasicBlocks(blocks);
        OptimiseGraphInternal(blocks);
        PruneUnreachableBlocks(blocks);
    }
    func.loopTable = forest->Table();
    const auto &loops = func.loopTable.loops;

    for (auto &block : blocks) {
        block.dwBlockFlags = 0;
        block.loopHeader.reset();
        block.loopLatch.reset();
        block.loopExit.reset();
        if (block.bType == BlockType::Dead || block.bType == BlockType::Error)
            continue;
        block.bType = block.bTerminator == BlockTerminator::Conditional ? BlockType::IfHeader
                      : block.bTerminator == BlockTerminator::Return    ? BlockType::Return
                                                                        : BlockType::Standard;
    }

    // loops around come first, so a header they share keeps what the innermost says
    for (uint32_t index = 0; index < loops.size(); ++index) {
        const auto &loop = loops[index];
        const auto &back = forest->JumpsBack(index);
        const bool repeats = loop.kind == Fission::LoopInfo::Kind::Repeat;
        // the test of a one-block `repeat` is in its header, so the jump back stands for the latch
        const uint32_t latchId = repeats && loop.latch == loop.header ? back.back() : loop.latch;
        for (const uint32_t from : back)
            if (from != latchId && blocks[from].bType != BlockType::Dead &&
                (blocks[from].successors.size() == 1 || Fission::LoopForest::EndsPass(blocks[from].lpTail->operation)))
                blocks[from].bType = BlockType::Continue;

        auto &header = blocks[loop.header];
        auto &latch = blocks[latchId];
        const auto flags = static_cast<uint32_t>(LoopFlagOf(loop, header));
        header.bType = repeats && latchId == loop.header ? BlockType::LoopLatch : BlockType::LoopHeader;
        header.dwBlockFlags = flags;
        header.loopHeader.reset();
        header.loopLatch = latchId;
        header.loopExit = loop.follow;
        latch.loopHeader = loop.header;
        if (latchId != loop.header) {
            if (latch.bType != BlockType::Dead)
                latch.bType = BlockType::LoopLatch;
            latch.dwBlockFlags = flags;
            latch.loopExit = loop.follow;
            if (loop.IsCounted())
                latch.loopLatch = latchId;
            Explain(latch, "structure: ends a pass of the {} loop at B{}", LoopKindName(loop.kind), loop.header);
        }
        Explain(
            header, "structure: {} loop, latch B{}, goes on at {}", LoopKindName(loop.kind), latchId,
            loop.follow ? std::format("B{}", *loop.follow) : std::string("no block")
        );
        if (loop.parent && loops[*loop.parent].header == loop.header)
            Explain(
                header, "structure: B{} jumps back here for the loop around; preserve inner latch B{}", forest->JumpsBack(*loop.parent).back(), latchId
            );
    }

    for (auto &block : blocks) {
        if (block.bType != BlockType::Standard || block.bTerminator != BlockTerminator::Unconditional || !block.lpTail ||
            block.lpTail->operation != LiftedOperation::JUMP || block.successors.size() != 1)
            continue;
        const uint32_t index = forest->OpenAt(block.dwBlockId);
        if (index == Fission::LoopTable::kNone)
            continue;
        const auto &loop = loops[index];
        const uint32_t target = block.successors.front();
        const auto &test = blocks[loop.continueAt];
        const bool tested = test.bTerminator == BlockTerminator::Conditional;
        if (loop.follow == target) {
            block.bType = BlockType::Break;
            Explain(block, "structure: JUMP to B{} behind the loop at B{}; classify break", target, loop.header);
        } else if (forest->LeadsTo(target, loop.continueAt) && !(tested && target == loop.continueAt && JumpsOverSibling(blocks, block, test)) &&
                   !(tested && Reassigns(test))) {
            block.bType = BlockType::Continue;
            Explain(block, "structure: JUMP to B{} ends the pass of the loop at B{}; classify continue", target, loop.header);
        }
    }
}

// Unreachable code jumping into a straight run splits it at the target, and a value carried across that split (a
// multret call and its consumer) loses its adjacency. Such dead blocks are erased so the run partitions as one block.
bool ControlFlowAnalyzer::ClearDeadJumpsIntoStraightCode(AnalyzedFunction &func) {
    auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return false;
    std::vector<uint8_t> reachable(blocks.size(), 0);
    std::vector<uint32_t> pending{0};
    reachable[0] = 1;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        for (const auto succ : blocks[id].successors)
            if (static_cast<size_t>(succ) < reachable.size() && !reachable[succ]) {
                reachable[succ] = 1;
                pending.push_back(static_cast<uint32_t>(succ));
            }
    }
    const auto splitRun = [&](auto succ) {
        const auto id = static_cast<size_t>(succ);
        if (id >= blocks.size() || !reachable[id])
            return false;
        const BasicBlock *only = nullptr;
        for (const auto pred : blocks[id].predecessors)
            if (static_cast<size_t>(pred) < blocks.size() && reachable[pred]) {
                if (only)
                    return false;
                only = &blocks[pred];
            }
        if (!only || only->successors.size() != 1 || only->lpTail + 1 != blocks[id].lpHead || IsTerminator(only->lpTail->operation))
            return false;
        const auto &tail = *only->lpTail;
        const bool multretCall = (tail.operation == LiftedOperation::CALL || tail.operation == LiftedOperation::CALLFB) && tail.operands.size() > 2 &&
                                 tail.operands[2].value.imm.n == 0;
        const bool multretVarargs = tail.operation == LiftedOperation::GETVARARGS && tail.operands.size() > 1 && tail.operands[1].value.imm.n == 0;
        return multretCall || multretVarargs;
    };
    const auto loopInstruction = [](LiftedOperation op) {
        return op == LiftedOperation::FORNPREP || op == LiftedOperation::FORNLOOP || op == LiftedOperation::FORGPREP ||
               op == LiftedOperation::FORGPREP_NEXT || op == LiftedOperation::FORGPREP_INEXT || op == LiftedOperation::FORGLOOP;
    };
    bool cleared = false;
    for (size_t i = 0; i < blocks.size(); ++i) {
        auto &block = blocks[i];
        if (reachable[i] || !block.lpHead || !std::ranges::any_of(block.successors, splitRun))
            continue;
        bool hasLoop = false;
        for (const auto *inst = block.lpHead; inst <= block.lpTail && !hasLoop; ++inst)
            hasLoop = loopInstruction(inst->operation);
        if (hasLoop)
            continue;
        for (auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
            inst->operation = LiftedOperation::NOP;
            inst->operands.clear();
        }
        cleared = true;
    }
    return cleared;
}

void ControlFlowAnalyzer::PruneUnreachableBlocks(std::vector<BasicBlock> &blocks) {
    std::vector<bool> reachable(blocks.size(), false);
    std::queue<int32_t> qq;
    qq.push(0);
    reachable[0] = true;

    while (!qq.empty()) {
        Fission::CheckDecompileDeadline();
        const int32_t id = qq.front();
        qq.pop();
        for (int32_t succ : blocks[id].successors) {
            if (!reachable[succ]) {
                reachable[succ] = true;
                qq.push(succ);
            }
        }
    }

    bool pruned = false;
    for (size_t i = 0; i < blocks.size(); ++i) {
        if (!reachable[i]) {
            pruned = true;
            blocks[i].bType = BlockType::Dead;
            Explain(blocks[i], "prune: no path from entry B0 reaches this block");
            blocks[i].successors.clear();
        }
    }
    if (pruned)
        for (auto &block : blocks) {
            const auto dead = [&](auto id) { return id < reachable.size() && !reachable[id]; };
            std::erase_if(block.predecessors, dead);
            std::erase_if(block.successors, dead);
        }
}

// Compiler output only jumps backward to a loop header, which dominates the jump. Code whose blocks were moved
// and glued back together with jumps breaks that, and with it every layout assumption downstream. Such code is
// laid out again in reverse postorder of its fallthrough chains, visiting jump targets before the glue jump that
// ends a chain: the order the compiler emits structured code in. Chains end in an unconditional transfer, so any
// order of them runs the same.
// line info is per pc: re-encode it with one absolute line per instruction, the one `origin` names for each (-1: none);
// only the first `covered` pcs have a line of their own
static void ReencodeLines(DeserializedFunction &deserialized, const std::vector<int32_t> &origin, int32_t covered) {
    if (deserialized.lineinfo.empty())
        return;
    const auto lineAt = [&](int32_t pc) {
        if (pc < 0 || pc >= covered || static_cast<size_t>(pc) >= deserialized.abslineinfoOffset)
            return -1;
        const size_t offset = deserialized.abslineinfoOffset + (static_cast<size_t>(pc) >> deserialized.linegaplog2) * sizeof(int);
        if (offset + sizeof(int) > deserialized.lineinfo.size())
            return -1;
        int base = 0;
        std::memcpy(&base, deserialized.lineinfo.data() + offset, sizeof(int));
        return base + deserialized.lineinfo[pc];
    };
    std::vector<int> lines(origin.size());
    for (size_t at = 0; at < origin.size(); ++at)
        lines[at] = lineAt(origin[at]);
    const size_t absOffset = (origin.size() + 3) & ~static_cast<size_t>(3);
    std::vector<uint8_t> encoded(absOffset + lines.size() * sizeof(int), 0);
    std::memcpy(encoded.data() + absOffset, lines.data(), lines.size() * sizeof(int));
    deserialized.lineinfo = std::move(encoded);
    deserialized.abslineinfoOffset = absOffset;
    deserialized.linegaplog2 = 0;
}

bool ControlFlowAnalyzer::NormalizeLayout(AnalyzedFunction &func, bool force) {
    auto *lifted = func.lpLiftedFunction;
    auto &instructions = lifted->instructions;
    const auto &blocks = func.basicBlocks;
    if (instructions.empty() || blocks.empty())
        return false;
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    const auto dominates = [&](int32_t ancestor, int32_t block) { return intervals.Dominates(ancestor, block); };
    if (!force) {
        bool shuffled = false;
        for (const auto &block : blocks) {
            if (shuffled)
                break;
            if (!block.lpTail || !DominatorReached(dominators, static_cast<int32_t>(block.dwBlockId)))
                continue;
            const auto operation = block.lpTail->operation;
            if ((operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP) && GetJumpOffset(block.lpTail) > 0) {
                shuffled = true;
                break;
            }
            for (const uint32_t succ : block.successors)
                if (succ < blocks.size() && blocks[succ].lpHead && blocks[succ].lpHead <= block.lpTail &&
                    !dominates(static_cast<int32_t>(succ), static_cast<int32_t>(block.dwBlockId))) {
                    shuffled = true;
                    break;
                }
        }
        if (!shuffled)
            return false;
    }

    const auto size = static_cast<int32_t>(instructions.size());
    // a latch operand names the word before the body, which is the prep only in compiler layout
    const auto latchBias = [&](LiftedOperation operation) {
        return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP ? 1 : 0;
    };
    const auto targetOf = [&](int32_t at) -> std::optional<int32_t> {
        const auto &instruction = instructions[at];
        const auto jump = JumpOperand(instruction.operation);
        if (!jump || instruction.operands.size() <= jump->first)
            return std::nullopt;
        const int32_t target = at + instruction.operands[jump->first].value.imm.n + jump->second + latchBias(instruction.operation);
        return target >= 0 && target < size ? std::optional{target} : std::nullopt;
    };
    // a glue jump several chains share says nothing about where any one of them goes; a loop's latch is not glue, encoded as
    // a JUMPBACK or not
    std::vector<uint8_t> latch(size, 0);
    for (const auto &block : blocks)
        if (block.lpTail && block.lpTail->operation == LiftedOperation::JUMP && block.successors.size() == 1 &&
            DominatorReached(dominators, static_cast<int32_t>(block.dwBlockId)) &&
            dominates(static_cast<int32_t>(block.successors.front()), static_cast<int32_t>(block.dwBlockId)))
            latch[block.lpTail - instructions.data()] = 1;
    const auto jumpBack = [&](int32_t at) {
        const auto &operands = instructions[at].operands;
        return latch[at] != 0 || (operands.size() > 1 && operands[1].type == LiftedOperandType::ImmediateBool && operands[1].value.imm.b);
    };
    const auto resolve = [&](int32_t at) {
        auto target = targetOf(at);
        for (int hops = 0; target && hops < 8 && instructions[*target].operation == LiftedOperation::JUMP && !jumpBack(*target) && *target != at; ++hops)
            if (const auto next = targetOf(*target))
                target = next;
            else
                break;
        return target;
    };

    const auto ends = [&](int32_t at) {
        const auto operation = instructions[at].operation;
        return operation == LiftedOperation::JUMP || operation == LiftedOperation::LOADNJUMP || operation == LiftedOperation::RETURN;
    };
    std::vector<int32_t> chainOf(size);
    std::vector<std::pair<int32_t, int32_t>> chains; // [begin, end)
    const auto partition = [&](const std::vector<uint8_t> &split) {
        chains.clear();
        for (int32_t at = 0, begin = 0; at < size; ++at) {
            chainOf[at] = static_cast<int32_t>(chains.size());
            if (ends(at) || at + 1 == size || split[at + 1]) {
                chains.emplace_back(begin, at + 1);
                begin = at + 1;
            }
        }
    };
    {
        // a join that other chains jump into must be free to move away from the code falling into it
        std::vector<uint8_t> split(size, 0);
        partition(split);
        for (int32_t at = 0; at < size; ++at)
            if (const auto target = resolve(at); target && chainOf[*target] != chainOf[at] && chains[chainOf[*target]].first != *target)
                split[*target] = 1;
        partition(split);
    }
    const auto fallsInto = [&](size_t chain) {
        return chain + 1 < chains.size() && !ends(chains[chain].second - 1) ? static_cast<int32_t>(chain + 1) : -1;
    };
    // forced for a dispatcher: every way into a join keeps a jump of its own, so each can be threaded apart
    std::vector<uint8_t> joined(chains.size(), 0);
    if (force)
        for (int32_t at = 0; at < size; ++at)
            if (const auto target = resolve(at); target && chainOf[*target] != chainOf[at])
                joined[chainOf[*target]] = 1;

    std::vector<std::vector<int32_t>> successors(chains.size());
    for (size_t chain = 0; chain < chains.size(); ++chain) {
        // the latch a generic-for prep enters must be reached through the body, or the body lands after the loop
        std::vector<int32_t> latches;
        for (int32_t at = chains[chain].first; at < chains[chain].second; ++at)
            if (const auto target = resolve(at)) {
                const auto operation = instructions[at].operation;
                const bool prep = operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT || operation == LiftedOperation::FORGPREP_NEXT;
                // a numeric prep runs into the body itself; reached through the latch, a body that never gets there lands after the loop
                if (operation == LiftedOperation::FORNLOOP)
                    continue;
                (prep ? latches : successors[chain]).push_back(chainOf[*target]);
            }
        if (const auto next = fallsInto(chain); next != -1)
            successors[chain].push_back(next);
        successors[chain].insert(successors[chain].end(), latches.begin(), latches.end());
    }

    std::vector<int32_t> postorder;
    std::vector<uint8_t> seen(chains.size(), 0);
    std::vector<std::pair<int32_t, size_t>> stack{{0, 0}};
    seen[0] = 1;
    while (!stack.empty()) {
        auto &[chain, next] = stack.back();
        if (next == successors[chain].size()) {
            postorder.push_back(chain);
            stack.pop_back();
            continue;
        }
        const int32_t succ = successors[chain][next++];
        if (!seen[succ]) {
            seen[succ] = 1;
            stack.emplace_back(succ, 0);
        }
    }
    std::vector<int32_t> order(postorder.rbegin(), postorder.rend());
    for (int32_t chain = 0; chain < static_cast<int32_t>(chains.size()); ++chain)
        if (!seen[chain])
            order.push_back(chain);

    ProvenEdit edit(func);
    edit.Begin();
    // the glue jump ending a chain disappears when the chain it joins now follows; a jump to the glue lands there too
    std::vector<std::optional<int32_t>> resolved(size);
    for (int32_t at = 0; at < size; ++at)
        resolved[at] = resolve(at);
    std::vector<int32_t> moved(size), origin, forced;
    std::vector<LiftedInstruction> rebuilt;
    rebuilt.reserve(size);
    origin.reserve(size);
    forced.reserve(size);
    for (size_t index = 0; index < order.size(); ++index) {
        const auto [begin, end] = chains[order[index]];
        const bool hasNext = index + 1 < order.size();
        for (int32_t at = begin; at < end; ++at) {
            moved[at] = static_cast<int32_t>(rebuilt.size());
            if (at + 1 == end && hasNext && instructions[at].operation == LiftedOperation::JUMP && resolved[at] == chains[order[index + 1]].first &&
                !joined[order[index + 1]])
                continue;
            origin.push_back(at);
            forced.push_back(-1);
            rebuilt.push_back(std::move(instructions[at]));
        }
        if (const auto next = fallsInto(order[index]); next != -1 && (!hasNext || order[index + 1] != next || joined[next])) {
            LiftedOperand offset{};
            offset.type = LiftedOperandType::ImmediateInteger;
            rebuilt.push_back(LiftedInstruction{LiftedOperation::JUMP, 0, {offset}});
            origin.push_back(end - 1);
            forced.push_back(chains[next].first);
        }
    }
    const auto newSize = static_cast<int32_t>(rebuilt.size());
    for (int32_t at = 0; at < newSize; ++at) {
        auto &instruction = rebuilt[at];
        if (const auto target = forced[at] != -1 ? std::optional{forced[at]} : resolved[origin[at]]) {
            const auto jump = *JumpOperand(instruction.operation);
            instruction.operands[jump.first].value.imm.n = moved[*target] - at - jump.second - latchBias(instruction.operation);
        }
        instruction.instructionIndex = at;
    }

    const auto permute = [&](std::vector<int32_t> &table) {
        if (table.size() != static_cast<size_t>(size))
            return;
        std::vector<int32_t> permuted(newSize);
        for (int32_t at = 0; at < newSize; ++at)
            permuted[at] = table[origin[at]];
        table = std::move(permuted);
    };
    permute(lifted->inlineOrigin);
    permute(lifted->inlineLine);
    permute(lifted->recoveredCallAt);
    for (auto &close : lifted->upvalueCloses)
        if (close.first >= 0 && close.first < size)
            close.first = moved[close.first];
    // readers take the first close past a capture as the one ending its cell
    std::ranges::sort(lifted->upvalueCloses);

    auto *deserialized = lifted->lpDeserialized;
    ReencodeLines(*deserialized, origin, size);
    deserialized->locvars.clear();
    // a range of code is no range any more, for the typed locals either
    if (!deserialized->typeinfo.empty())
        deserialized->codeMovedTo.assign(static_cast<size_t>(size) + 1, INT32_MAX);

    instructions = std::move(rebuilt);
    if (!edit.Holds())
        return false;
    Explain(func.basicBlocks.front(), "layout: shuffled blocks laid out again in compiler order");
    if (!force)
        m_relaid.insert(lifted);
    return true;
}

// A LOADB that skips only NOPs is a plain load, and splitting its block there hides `while true` and friends.
static bool DropNopSkips(LiftedFunction &lifted) {
    auto &instructions = lifted.instructions;
    bool changed = false;
    for (size_t at = 0; at < instructions.size(); ++at) {
        auto &instruction = instructions[at];
        if (instruction.operation != LiftedOperation::LOADNJUMP || instruction.operands.size() < 3)
            continue;
        const int64_t target = static_cast<int64_t>(at) + instruction.operands[2].value.imm.n;
        if (target <= static_cast<int64_t>(at) || target > static_cast<int64_t>(instructions.size()) ||
            !std::all_of(instructions.begin() + static_cast<ptrdiff_t>(at) + 1, instructions.begin() + target, [](const LiftedInstruction &skipped) {
                return skipped.operation == LiftedOperation::NOP;
            }))
            continue;
        instruction.operation = LiftedOperation::LOAD;
        instruction.operands.resize(2);
        changed = true;
    }
    return changed;
}

// Luau reaches a far target through `JUMP +1; JUMPX target; OP -2`: OP jumps back into the JUMPX the fallthrough skips
static bool DropJumpTrampolines(AnalyzedFunction &func) {
    auto &instructions = func.lpLiftedFunction->instructions;
    ProvenEdit edit(func);
    const auto size = static_cast<int32_t>(instructions.size());
    const auto biasOf = [](LiftedOperation operation) {
        return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP ? 1 : 0;
    };
    const auto targetOf = [&](int32_t at) -> std::optional<int32_t> {
        const auto &instruction = instructions[at];
        const auto operand = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        if (!operand || instruction.operands.size() <= operand->first)
            return std::nullopt;
        const int32_t target = at + static_cast<int32_t>(instruction.operands[operand->first].value.imm.n) + operand->second + biasOf(instruction.operation);
        return target >= 0 && target < size ? std::optional{target} : std::nullopt;
    };
    for (int32_t at = 0; at + 2 < size; ++at) {
        auto &skip = instructions[at], &far = instructions[at + 1], &op = instructions[at + 2];
        if (skip.operation != LiftedOperation::JUMP || far.operation != LiftedOperation::JUMP || targetOf(at) != at + 2 || targetOf(at + 2) != at + 1)
            continue;
        const auto target = targetOf(at + 1);
        if (!target)
            continue;
        edit.Begin();
        const auto operand = *ControlFlowAnalyzer::JumpOperand(op.operation);
        op.operands[operand.first].value.imm.n = *target - (at + 2) - operand.second - biasOf(op.operation);
        for (auto *trampoline : {&skip, &far}) {
            trampoline->operation = LiftedOperation::NOP;
            trampoline->operands.clear();
        }
    }
    return edit.Holds();
}

// From O1 up, the jump that ends an arm becomes a copy of the return it led to, and keeps the line of the code before it: a return that
// was written there has a line of its own. Puts the jump back.
static bool RestoreReturnJumps(AnalyzedFunction &func) {
    auto &code = func.lpLiftedFunction->instructions;
    const auto &source = *func.lpLiftedFunction->lpDeserialized;
    const auto size = static_cast<int32_t>(code.size());
    const auto lineOf = [&](int32_t at) { return source.LineAt(at).value_or(-1); };
    const auto targetOf = [&](int32_t at) {
        const auto operand = ControlFlowAnalyzer::JumpOperand(code[at].operation);
        return operand && code[at].operands.size() > operand->first ? at + static_cast<int32_t>(code[at].operands[operand->first].value.imm.n) + operand->second
                                                                    : at;
    };
    const auto same = [](const LiftedInstruction &a, const LiftedInstruction &b) {
        return a.operands.size() == b.operands.size() &&
               std::equal(a.operands.begin(), a.operands.end(), b.operands.begin(), [](const LiftedOperand &x, const LiftedOperand &y) {
                   return x.Matches(y);
               });
    };
    constexpr int32_t kLongestArm = 4096;
    // the last and the first test that pass over all code up to each place
    std::vector<int32_t> testPast(static_cast<size_t>(size) + 1, -1), firstPast = testPast;
    for (int32_t at = 0; at < size; ++at)
        if (const int32_t target = targetOf(at); target > at && target <= size && code[at].operation != LiftedOperation::JUMP &&
                                                 !Fission::LoopForest::Prepares(code[at].operation) && !Fission::LoopForest::EndsPass(code[at].operation)) {
            testPast[target] = at;
            if (firstPast[target] < 0)
                firstPast[target] = at;
        }
    // whether `reg` holds a local where the test at `test` runs: a temporary is read on the line that makes it
    const auto holdsLocal = [&](int32_t reg, int32_t test) {
        for (int32_t at = test - 1; at >= 0 && test - at < kLongestArm; --at) {
            if (!Fission::RegistersChanged(code[at]).test(reg))
                continue;
            if (code[at].operation == LiftedOperation::CALL || code[at].operation == LiftedOperation::CALLFB) {
                const int64_t results = code[at].operands[2].value.imm.n - 1;
                if (results >= 0 && reg >= code[at].operands[0].value.reg + results)
                    return false;
            }
            for (int32_t reader = at + 1; reader <= test && lineOf(reader) == lineOf(at); ++reader)
                if (Fission::RegistersRead(code[reader]).test(reg))
                    return false;
            return true;
        }
        return reg < source.numparams;
    };
    const auto endsArm = [&](int32_t at) {
        if (at == 0 || lineOf(at) < 0 || lineOf(at) != lineOf(at - 1) || testPast[at + 1] < 0 || code[at].operands.size() < 2)
            return false;
        int32_t work = at - 1;
        while (work > testPast[at + 1] && code[work].operation == LiftedOperation::NOP)
            --work;
        if (work <= testPast[at + 1])
            return false;
        const int64_t values = code[at].operands[1].value.imm.n - 1;
        return (values == 0 && lineOf(testPast[at + 1]) != lineOf(at)) || (values == 1 && holdsLocal(code[at].operands[0].value.reg, testPast[at + 1]));
    };
    // whether a test ahead already goes on to the return at `to` with a value of its own: both are what one choice gives
    const auto joins = [&](int32_t at, int32_t to) {
        const int32_t test = firstPast[to];
        if (test < 0 || test > at || (lineOf(at) >= 0 && lineOf(at) != lineOf(at - 1)) || code[at].operands[1].value.imm.n != 2)
            return false;
        const int32_t reg = code[at].operands[0].value.reg;
        return Fission::RegistersRead(code[test]).test(reg) &&
               std::any_of(code.begin() + test, code.begin() + at, [&](const LiftedInstruction &made) { return Fission::RegistersChanged(made).test(reg); });
    };
    // unfolded, a `break` still jumps
    const bool keepsJumps = std::ranges::any_of(std::views::iota(0, size), [&](int32_t at) {
        const int32_t to = targetOf(at);
        return code[at].operation == LiftedOperation::JUMP && to > at && to < size && code[to].operation == LiftedOperation::RETURN;
    });
    ProvenEdit edit(func);
    const auto jumpTo = [&](int32_t at, int32_t to) {
        edit.Begin();
        LiftedOperand offset{};
        offset.type = LiftedOperandType::ImmediateInteger;
        code[at].operation = LiftedOperation::JUMP;
        code[at].operands = {offset};
        Fission::PointJumpAt(code[at], at, to);
    };
    for (int32_t at = 0; at < size; ++at) {
        if (code[at].operation != LiftedOperation::RETURN)
            continue;
        const bool ends = endsArm(at);
        int32_t reach = at + 1;
        for (int32_t to = at + 1; to < size && to - at < kLongestArm; ++to) {
            if (code[to].operation == LiftedOperation::RETURN && same(code[at], code[to]) &&
                ((ends && reach <= to && lineOf(to) > lineOf(to - 1)) || joins(at, to))) {
                jumpTo(at, to);
                break;
            }
            const int32_t target = targetOf(to);
            if (target <= at && target != to)
                break;
            reach = (std::max)(reach, target);
        }
    }
    // A `break` whose loop is followed by a return is such a jump too. In the loop, a return of the same local is one where the loop sets
    // or uses the local; one of a value it never names is as likely written there.
    for (int32_t latch = 0; latch < size && !keepsJumps; ++latch) {
        const int32_t header = targetOf(latch);
        int32_t exit = latch + 1;
        while (exit < size && code[exit].operation == LiftedOperation::NOP)
            ++exit;
        if (header >= latch || exit >= size || code[exit].operation != LiftedOperation::RETURN || code[exit].operands[1].value.imm.n != 2)
            continue;
        const int32_t reg = code[exit].operands[0].value.reg;
        std::vector<int32_t> returns;
        bool named = false;
        for (int32_t at = header; at < latch; ++at)
            if (code[at].operation == LiftedOperation::RETURN && same(code[at], code[exit]))
                returns.push_back(at);
            else
                named = named || Fission::RegistersChanged(code[at]).test(reg) || Fission::RegistersRead(code[at]).test(reg);
        // an inner loop's `break` stays in this one
        for (int32_t inner = header + 1; inner < latch && named && !returns.empty(); ++inner)
            if (const int32_t start = targetOf(inner); start < inner && start >= header)
                std::erase_if(returns, [&](int32_t at) { return at >= start && at < inner; });
        if (named)
            for (const int32_t at : returns)
                jumpTo(at, exit);
    }
    return edit.Holds();
}

// A test that cannot run a metamethod, choosing between two copies of the same straight-line code that
// meet again, decides nothing: run the fallthrough copy.
static bool FoldTwinArms(AnalyzedFunction &func) {
    auto &instructions = func.lpLiftedFunction->instructions;
    ProvenEdit edit(func);
    const auto size = static_cast<int32_t>(instructions.size());
    // `skip` names an operand left out, a test's offset
    const auto same = [](const LiftedInstruction &a, const LiftedInstruction &b, size_t skip = SIZE_MAX) {
        if (a.operation != b.operation || a.operands.size() != b.operands.size())
            return false;
        for (size_t i = 0; i < a.operands.size(); ++i)
            if (i != skip && !a.operands[i].Matches(b.operands[i]))
                return false;
        return true;
    };
    const auto offsetOf = [](const LiftedInstruction &instruction) {
        const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        return jump && instruction.operands.size() > jump->first ? instruction.operands[jump->first].value.imm.n + jump->second : 0;
    };
    // past NOPs and jumps, glue included
    const auto settle = [&](int32_t at) -> std::optional<int32_t> {
        for (int32_t hops = 0; at >= 0 && at < size && hops < 64; ++hops) {
            if (instructions[at].operation == LiftedOperation::NOP)
                ++at;
            else if (instructions[at].operation == LiftedOperation::JUMP)
                at += offsetOf(instructions[at]);
            else
                return at;
        }
        return std::nullopt;
    };
    // a latch operand names the word before where it resumes
    const auto biasOf = [](const LiftedInstruction &instruction) {
        return instruction.operation == LiftedOperation::FORNLOOP || instruction.operation == LiftedOperation::FORGLOOP ? 1 : 0;
    };
    const auto targetOf = [&](int32_t from) -> std::optional<int32_t> {
        const auto &instruction = instructions[from];
        const auto operand = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        if (!operand || instruction.operands.size() <= operand->first)
            return std::nullopt;
        const int32_t target = from + offsetOf(instruction) + biasOf(instruction);
        return target >= 0 && target < size ? std::optional{target} : std::nullopt;
    };
    // retargeting changes offsets only, so the instructions that jump stay the same ones
    std::vector<int32_t> jumps;
    for (int32_t from = 0; from < size; ++from)
        if (const auto operand = ControlFlowAnalyzer::JumpOperand(instructions[from].operation); operand && instructions[from].operands.size() > operand->first)
            jumps.push_back(from);
    // every jump entering the copy at `head` enters `to` instead
    const auto retarget = [&](int32_t head, int32_t to, std::optional<int32_t> keep) {
        for (const int32_t from : jumps) {
            const auto target = targetOf(from);
            if (!target || target == keep || settle(*target) != head)
                continue;
            auto &other = instructions[from];
            const auto operand = *ControlFlowAnalyzer::JumpOperand(other.operation);
            other.operands[operand.first].value.imm.n = to - from - operand.second - biasOf(other);
        }
    };
    // two arms that run the same instructions step for step, branching alike and rejoining or returning alike,
    // even where copying laid them out differently
    const auto twinRegions = [&](int32_t fall, int32_t jump) {
        std::vector<std::pair<int32_t, int32_t>> work{{fall, jump}};
        boost::unordered_flat_set<uint64_t> seen;
        while (!work.empty()) {
            const auto [p0, q0] = work.back();
            work.pop_back();
            const auto p = settle(p0), q = settle(q0);
            if (!p || !q)
                return false;
            if (*p == *q || !seen.insert(static_cast<uint64_t>(static_cast<uint32_t>(*p)) << 32 | static_cast<uint32_t>(*q)).second)
                continue;
            if (seen.size() > 512)
                return false;
            const auto &a = instructions[*p], &b = instructions[*q];
            const auto operand = ControlFlowAnalyzer::JumpOperand(a.operation);
            if (!same(a, b, operand ? operand->first : SIZE_MAX))
                return false;
            if (a.operation == LiftedOperation::RETURN)
                continue;
            if (operand) {
                const auto ta = targetOf(*p), tb = targetOf(*q);
                if (!ta || !tb)
                    return false;
                work.emplace_back(*ta, *tb);
            }
            const bool falls = a.operation != LiftedOperation::LOADNJUMP && a.operation != LiftedOperation::FORGPREP &&
                               a.operation != LiftedOperation::FORGPREP_NEXT && a.operation != LiftedOperation::FORGPREP_INEXT;
            if (falls)
                work.emplace_back(*p + 1, *q + 1);
        }
        return !seen.empty();
    };
    for (int32_t at = 0; at < size; ++at) {
        auto &branch = instructions[at];
        if (branch.operation != LiftedOperation::JUMPIF && branch.operation != LiftedOperation::JUMPIFNOT && branch.operation != LiftedOperation::JUMPXEQK)
            continue;
        auto fall = settle(at + 1), jump = settle(at + offsetOf(branch));
        int32_t matched = 0;
        while (fall && jump && *fall != *jump && matched < 64) {
            const auto &a = instructions[*fall], &b = instructions[*jump];
            if (!same(a, b) || ControlFlowAnalyzer::JumpOperand(a.operation) || a.operation == LiftedOperation::RETURN)
                break;
            ++matched;
            fall = settle(*fall + 1);
            jump = settle(*jump + 1);
        }
        if (!matched || !fall || fall != jump) {
            // the taken arm is the code that was there first (a loop's head); the fallthrough copy is left unentered
            if (twinRegions(at + 1, at + offsetOf(branch))) {
                edit.Begin();
                LiftedOperand offset = branch.operands[ControlFlowAnalyzer::JumpOperand(branch.operation)->first];
                offset.value.imm.n = offsetOf(branch);
                branch.operation = LiftedOperation::JUMP;
                branch.operands = {offset};
            }
            continue;
        }
        edit.Begin();
        const auto twin = settle(at + offsetOf(branch));
        branch.operation = LiftedOperation::NOP;
        branch.operands.clear();
        retarget(*twin, at + 1, at + 1);
    }

    // a copy of straight-line code entered only by jumps, which meets the original again, is the original:
    // a loop's break and its normal exit each running their own copy of the code after the loop
    const auto signature = [&](int32_t at) {
        const auto &instruction = instructions[at];
        const auto operand = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        size_t hash = std::hash<uint32_t>{}(static_cast<uint32_t>(instruction.operation));
        for (size_t i = 0; i < instruction.operands.size(); ++i)
            if (!operand || i != operand->first)
                hash = hash * 31 + instruction.operands[i].Payload();
        return hash;
    };
    const auto ends = [](const LiftedInstruction &instruction) {
        switch (instruction.operation) {
        case LiftedOperation::RETURN:
        case LiftedOperation::JUMP:
        case LiftedOperation::LOADNJUMP:
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGLOOP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
            return true;
        default:
            return false;
        }
    };
    // twins agree step for step until they meet and share every step after, so the next few steps from each match
    // too; retargeting one twin onto the other leaves this as it was
    const auto runSignature = [&](int32_t at) {
        size_t hash = 0;
        std::optional<int32_t> step = at;
        for (int32_t steps = 0; step && steps < 16; ++steps) {
            hash = hash * 1000003 ^ signature(*step);
            if (ends(instructions[*step]))
                break;
            step = settle(*step + 1);
        }
        return hash;
    };
    // where the fallthrough walk from a step first ends; twins meet before it, and retargeting a twin onto the other keeps it
    constexpr int32_t kUnset = -3, kVisiting = -2, kUnknown = -1;
    std::vector<int32_t> endOf(size, kUnset);
    std::vector<int32_t> trail;
    const auto walkEnd = [&](int32_t at) {
        int32_t result = kUnknown;
        for (std::optional<int32_t> step = at; step;) {
            if (endOf[*step] != kUnset) {
                result = endOf[*step] == kVisiting ? kUnknown : endOf[*step];
                break;
            }
            if (ends(instructions[*step])) {
                result = *step;
                break;
            }
            endOf[*step] = kVisiting;
            trail.push_back(*step);
            step = settle(*step + 1);
        }
        if (result != kUnknown && endOf[result] == kUnset)
            endOf[result] = result;
        for (const int32_t step : trail)
            endOf[step] = result;
        trail.clear();
        return result;
    };
    boost::unordered_flat_map<size_t, std::vector<int32_t>> bySignature;
    boost::unordered_flat_map<std::pair<size_t, int32_t>, std::vector<int32_t>> bySignatureEnd;
    for (int32_t at = 0; at < size; ++at)
        if (instructions[at].operation != LiftedOperation::NOP && instructions[at].operation != LiftedOperation::JUMP) {
            const auto key = runSignature(at);
            bySignature[key].push_back(at);
            bySignatureEnd[{key, walkEnd(at)}].push_back(at);
        }
    std::vector<int32_t> candidates;
    boost::unordered_flat_set<int32_t> heads;
    for (const int32_t from : jumps)
        if (const auto target = targetOf(from))
            if (const auto head = settle(*target))
                heads.insert(*head);
    std::vector<int32_t> ordered(heads.begin(), heads.end());
    std::ranges::sort(ordered);
    boost::unordered_flat_set<int32_t> gone;
    for (const int32_t dropped : ordered) {
        // the instruction before the head, NOPs aside, keeps running into it
        int32_t before = dropped - 1;
        while (before >= 0 && instructions[before].operation == LiftedOperation::NOP)
            --before;
        if (before >= 0 && instructions[before].operation != LiftedOperation::JUMP && instructions[before].operation != LiftedOperation::LOADNJUMP &&
            instructions[before].operation != LiftedOperation::RETURN)
            continue;
        const auto key = runSignature(dropped);
        const int32_t end = endOf[dropped] == kUnset ? walkEnd(dropped) : endOf[dropped];
        const std::vector<int32_t> *source = &bySignature[key];
        if (end != kUnknown) {
            static const std::vector<int32_t> none;
            const auto lookup = [&](int32_t at) -> const std::vector<int32_t> & {
                const auto found = bySignatureEnd.find({key, at});
                return found == bySignatureEnd.end() ? none : found->second;
            };
            const auto &known = lookup(end);
            const auto &unknown = lookup(kUnknown);
            candidates.clear();
            std::ranges::merge(known, unknown, std::back_inserter(candidates));
            source = &candidates;
        }
        for (const int32_t kept : *source) {
            if (kept >= dropped)
                break;
            if (gone.contains(kept))
                continue;
            auto keep = std::optional{kept}, drop = std::optional{dropped};
            int32_t matched = 0;
            while (keep && drop && *keep != *drop && matched < 64) {
                const auto &a = instructions[*keep], &b = instructions[*drop];
                if (a.operation == LiftedOperation::RETURN || a.operation == LiftedOperation::JUMP || a.operation == LiftedOperation::LOADNJUMP ||
                    a.operation == LiftedOperation::FORNPREP || a.operation == LiftedOperation::FORNLOOP || a.operation == LiftedOperation::FORGLOOP ||
                    a.operation == LiftedOperation::FORGPREP || a.operation == LiftedOperation::FORGPREP_INEXT || a.operation == LiftedOperation::FORGPREP_NEXT)
                    break;
                // a test in both copies matches when everything but its offset does and both sides then meet too
                if (const auto operand = ControlFlowAnalyzer::JumpOperand(a.operation)) {
                    if (b.operands.size() <= operand->first || a.operands.size() <= operand->first)
                        break;
                    const auto takenA = targetOf(*keep), takenB = targetOf(*drop);
                    if (!same(a, b, operand->first) || !takenA || !takenB || settle(*takenA) != settle(*takenB))
                        break;
                } else if (!same(a, b))
                    break;
                ++matched;
                keep = settle(*keep + 1);
                drop = settle(*drop + 1);
            }
            // copies that meet again only at a loop header each end an iteration; merged, one of them would run another's continue.
            // A meeting the dropped copy jumps back to puts the kept one outside its loop, and the merge would loop through it
            if (!matched || !keep || keep != drop || *keep <= dropped)
                continue;
            edit.Begin();
            retarget(dropped, kept, std::nullopt);
            gone.insert(dropped);
            break;
        }
    }
    return edit.Holds();
}

// a register tested for equality against three or more distinct constants may be a flattened dispatcher's state
static bool HasDispatchCandidate(const LiftedFunction &lifted) {
    boost::unordered_flat_map<uint8_t, boost::unordered_flat_set<uint64_t>> comparands;
    for (const auto &instruction : lifted.instructions) {
        const auto &ops = instruction.operands;
        if (instruction.operation != LiftedOperation::JUMPXEQK || ops.size() < 3 || ops[0].type != LiftedOperandType::Register)
            continue;
        auto &seen = comparands[ops[0].value.reg];
        seen.insert((static_cast<uint64_t>(ops[2].type) << 56) ^ ops[2].Payload());
        if (seen.size() >= 3)
            return true;
    }
    return false;
}

static bool NonNumberConstant(const AnalyzedFunction &func, const LiftedOperand &value);

// the registers only constants other than numbers name states of
static std::bitset<256> TextStates(const std::vector<LiftedInstruction> &instructions, const AnalyzedFunction &func) {
    std::array<boost::unordered_flat_set<uint64_t>, 256> numbers, others;
    for (const auto &instruction : instructions)
        if (const auto &ops = instruction.operands;
            instruction.operation == LiftedOperation::JUMPXEQK && ops.size() > 2 && ops[0].type == LiftedOperandType::Register)
            (NonNumberConstant(func, ops[2]) ? others : numbers)[ops[0].value.reg].insert((static_cast<uint64_t>(ops[2].type) << 56) ^ ops[2].Payload());
    std::bitset<256> text;
    for (size_t reg = 0; reg < 256; ++reg)
        text.set(reg, others[reg].size() >= 3 && numbers[reg].empty());
    return text;
}

// Threaded states form a structured program only when each join is passed by every path from where its arms split that
// goes on to the code after it; a path that skips the join and rejoins its continuation needs a copy of the join's code,
// which the lifter makes only for a straight run.
static bool Arithmetic(const LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::ADD:
    case LiftedOperation::SUB:
    case LiftedOperation::MUL:
    case LiftedOperation::DIV:
    case LiftedOperation::MOD:
    case LiftedOperation::POW:
    case LiftedOperation::IDIV:
    case LiftedOperation::ADDK:
    case LiftedOperation::SUBK:
    case LiftedOperation::MULK:
    case LiftedOperation::DIVK:
    case LiftedOperation::MODK:
    case LiftedOperation::POWK:
    case LiftedOperation::IDIVK:
    case LiftedOperation::SUBRK:
    case LiftedOperation::DIVRK:
    case LiftedOperation::MINUS:
        return true;
    default:
        return false;
    }
}

static bool CrossesJoin(const AnalyzedFunction &func) {
    const auto &blocks = func.basicBlocks;
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    const auto forward = [&](uint32_t from, uint32_t to) { return to < blocks.size() && !intervals.Dominates(to, from); };
    const auto returns = [&](uint32_t id) { return blocks[id].lpTail && blocks[id].lpTail->operation == LiftedOperation::RETURN; };
    std::vector<uint32_t> joinPreds(blocks.size(), 0);
    for (const auto &block : blocks)
        if (DominatorReached(dominators, block.dwBlockId))
            for (const uint32_t succ : block.successors)
                if (forward(block.dwBlockId, succ))
                    ++joinPreds[succ];
    const auto straightTo = [&](uint32_t from, uint32_t to) {
        for (int hops = 0; hops < 64 && from != to; ++hops) {
            if (blocks[from].successors.size() != 1 || !forward(from, blocks[from].successors.front()))
                return false;
            from = blocks[from].successors.front();
        }
        return from == to;
    };
    // the last test of an `a or b` that heads the join: it computes only what its branch reads, and its other edge enters the join
    const auto orExit = [&](uint32_t id, uint32_t join) {
        const auto &block = blocks[id];
        if (block.predecessors.size() != 1 || block.successors.size() != 2 || !block.lpTail || !ControlFlowAnalyzer::JumpOperand(block.lpTail->operation) ||
            !std::ranges::any_of(block.successors, [&](uint32_t succ) { return straightTo(succ, join); }))
            return false;
        for (const auto *inst = block.lpHead; inst < block.lpTail; ++inst) {
            switch (inst->operation) {
            case LiftedOperation::NOP:
                continue;
            case LiftedOperation::LOAD:
            case LiftedOperation::GETIMPORT:
            case LiftedOperation::GETGLOBAL:
            case LiftedOperation::GETUPVAL:
            case LiftedOperation::GETTABLE:
            case LiftedOperation::GETTABLEKS:
            case LiftedOperation::GETTABLEN:
            case LiftedOperation::LENGTH:
            case LiftedOperation::NOT:
            case LiftedOperation::MINUS:
                break;
            default:
                if (!Arithmetic(inst->operation))
                    return false;
            }
            if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register)
                return false;
            const uint8_t dest = inst->operands[0].value.reg;
            if (!std::any_of(inst + 1, static_cast<const LiftedInstruction *>(block.lpTail + 1), [&](const LiftedInstruction &later) {
                    return std::ranges::any_of(std::span(later.operands).subspan(&later == block.lpTail || later.operands.empty() ? 0 : 1),
                                               [&](const LiftedOperand &operand) { return operand.type == LiftedOperandType::Register && operand.value.reg == dest; });
                }))
                return false;
        }
        return true;
    };
    std::vector<uint32_t> after(blocks.size(), 0), skipped(blocks.size(), 0), pending;
    uint32_t stamp = 0;
    for (uint32_t join = 0; join < blocks.size(); ++join) {
        const int32_t split = DominatorOf(dominators, join);
        if (joinPreds[join] < 2 || split < 0)
            continue;
        ++stamp;
        pending.assign(1, join);
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            for (const uint32_t succ : blocks[id].successors)
                if (forward(id, succ) && after[succ] != stamp) {
                    after[succ] = stamp;
                    pending.push_back(succ);
                }
        }
        skipped[static_cast<uint32_t>(split)] = stamp;
        pending.assign(1, static_cast<uint32_t>(split));
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            for (const uint32_t succ : blocks[id].successors) {
                if (succ == join || !forward(id, succ) || skipped[succ] == stamp)
                    continue;
                skipped[succ] = stamp;
                if (after[succ] == stamp && !returns(succ)) {
                    if (!straightTo(join, succ) && !orExit(id, join))
                        return true;
                    continue;
                }
                pending.push_back(succ);
            }
        }
    }
    return false;
}

// a threaded loop can close through the exit of a loop nested in it; that inner header is then also the outer latch,
// which the lifter cannot end an iteration with
static bool LatchHeadsLoop(const AnalyzedFunction &func) {
    const auto &blocks = func.basicBlocks;
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    const auto backEdge = [&](uint32_t from, uint32_t to) { return to < blocks.size() && DominatorReached(dominators, from) && intervals.Dominates(to, from); };
    for (const auto &block : blocks) {
        const uint32_t id = block.dwBlockId;
        if (!std::ranges::any_of(block.predecessors, [&](uint32_t pred) { return backEdge(pred, id); }))
            continue;
        if (std::ranges::any_of(block.successors, [&](uint32_t succ) { return succ != id && backEdge(id, succ); })) {
            return true;
        }
    }
    return false;
}

static bool NonNumberConstant(const AnalyzedFunction &func, const LiftedOperand &value) {
    if (value.type == LiftedOperandType::ImmediateNil || value.type == LiftedOperandType::ImmediateBool)
        return true;
    const auto &constants = func.lpLiftedFunction->lpDeserialized->constants;
    return value.type == LiftedOperandType::ImmediateConstant && value.value.imm.k >= 0 && static_cast<size_t>(value.value.imm.k) < constants.size() &&
           !std::holds_alternative<LuauNumber>(constants[value.value.imm.k].constantData);
}

// the block's last write to `reg` ahead of its terminator leaves a value no state store writes: a non-number constant, a call's
// result, a read, a length, a fresh table, string or closure
// some instruction of the loop `latch` closes back to `header` may write `reg`
static bool LoopWrites(const AnalyzedFunction &func, uint32_t header, uint32_t latch, uint8_t reg) {
    std::vector<uint8_t> seen(func.basicBlocks.size(), 0);
    std::vector<uint32_t> pending{header};
    seen[header] = 1;
    while (!pending.empty()) {
        const auto &block = func.basicBlocks[pending.back()];
        pending.pop_back();
        for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
            switch (inst->operation) {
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
                continue;
            default:
                break;
            }
            const auto first = std::ranges::find_if(inst->operands, [](const LiftedOperand &operand) { return operand.type == LiftedOperandType::Register; });
            if (first != inst->operands.end() && first->value.reg <= reg)
                switch (inst->operation) {
                case LiftedOperation::CALL:
                case LiftedOperation::CALLFB:
                case LiftedOperation::NAMECALL:
                case LiftedOperation::GETVARARGS:
                case LiftedOperation::FORNPREP:
                case LiftedOperation::FORNLOOP:
                case LiftedOperation::FORGPREP:
                case LiftedOperation::FORGPREP_INEXT:
                case LiftedOperation::FORGPREP_NEXT:
                case LiftedOperation::FORGLOOP:
                    return true;
                default:
                    break;
                }
            if (first != inst->operands.end() && first->value.reg == reg)
                return true;
        }
        if (block.dwBlockId == header) {
            if (!seen[latch]) {
                seen[latch] = 1;
                pending.push_back(latch);
            }
            continue;
        }
        for (const uint32_t pred : block.predecessors)
            if (pred < seen.size() && !seen[pred]) {
                seen[pred] = 1;
                pending.push_back(pred);
            }
    }
    return false;
}

// every write the loop makes to `reg` is arithmetic, never a state-store load
static bool LoopUpdatesArithmetic(const AnalyzedFunction &func, uint32_t header, uint32_t latch, uint8_t reg) {
    std::vector<uint8_t> seen(func.basicBlocks.size(), 0);
    std::vector<uint32_t> pending{header};
    seen[header] = 1;
    bool writes = false;
    while (!pending.empty()) {
        const auto &block = func.basicBlocks[pending.back()];
        pending.pop_back();
        for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
            if (ControlFlowAnalyzer::JumpOperand(inst->operation) || inst->operation == LiftedOperation::RETURN)
                continue;
            if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || inst->operands[0].value.reg != reg)
                continue;
            if (!Arithmetic(inst->operation))
                return false;
            writes = true;
        }
        if (block.dwBlockId == header) {
            if (!seen[latch]) {
                seen[latch] = 1;
                pending.push_back(latch);
            }
            continue;
        }
        for (const uint32_t pred : block.predecessors)
            if (pred < seen.size() && !seen[pred]) {
                seen[pred] = 1;
                pending.push_back(pred);
            }
    }
    return writes;
}

// an enclosing loop that updates `reg` only by arithmetic, never a state-store load
static std::optional<uint32_t> EnclosingArithmeticLoop(
    const AnalyzedFunction &func, const DominatorIntervals &dominance, const BasicBlock &block, uint8_t reg
) {
    std::optional<uint32_t> best;
    for (uint32_t id = 0; id < func.basicBlocks.size(); ++id) {
        if (id == block.dwBlockId || !dominance.Dominates(static_cast<int32_t>(id), static_cast<int32_t>(block.dwBlockId)))
            continue;
        bool loop = false, writes = false, arithmetic = true;
        for (const uint32_t pred : func.basicBlocks[id].predecessors) {
            if (pred >= func.basicBlocks.size() || !dominance.Dominates(static_cast<int32_t>(id), static_cast<int32_t>(pred)))
                continue;
            loop = true;
            if (LoopWrites(func, id, pred, reg)) {
                writes = true;
                if (!LoopUpdatesArithmetic(func, id, pred, reg)) {
                    arithmetic = false;
                    break;
                }
            }
        }
        if (!loop || !writes || !arithmetic)
            continue;
        if (!best || dominance.Dominates(static_cast<int32_t>(*best), static_cast<int32_t>(id)))
            best = id;
    }
    return best;
}

static bool FromConstants(const AnalyzedFunction &func, const DominatorIntervals &dominance, const BasicBlock &start, const LiftedInstruction *at, uint8_t reg,
                          int depth) {
    const auto *block = &start;
    const auto *inst = at;
    for (int steps = 0; depth < 16 && steps < 64 && block->lpHead && block->lpTail; ++steps) {
        while (inst-- > block->lpHead) {
            if (ControlFlowAnalyzer::JumpOperand(inst->operation) || inst->operation == LiftedOperation::RETURN)
                continue;
            if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register)
                continue;
            const uint8_t dest = inst->operands[0].value.reg;
            switch (inst->operation) {
            case LiftedOperation::CALL:
            case LiftedOperation::CALLFB:
            case LiftedOperation::NAMECALL:
            case LiftedOperation::GETVARARGS:
            case LiftedOperation::FORNPREP:
            case LiftedOperation::FORNLOOP:
            case LiftedOperation::FORGPREP:
            case LiftedOperation::FORGPREP_INEXT:
            case LiftedOperation::FORGPREP_NEXT:
            case LiftedOperation::FORGLOOP:
                if (dest <= reg)
                    return false;
                continue;
            default:
                break;
            }
            if (dest != reg)
                continue;
            switch (inst->operation) {
            case LiftedOperation::LOAD:
                return inst->operands.size() > 1 && inst->operands[1].type != LiftedOperandType::Register;
            case LiftedOperation::MOVE:
                return inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::Register &&
                       FromConstants(func, dominance, *block, inst, inst->operands[1].value.reg, depth + 1);
            default:
                break;
            }
            if (!Arithmetic(inst->operation))
                return false;
            for (size_t index = 1; index < inst->operands.size(); ++index)
                if (inst->operands[index].type == LiftedOperandType::Register &&
                    !FromConstants(func, dominance, *block, inst, inst->operands[index].value.reg, depth + 1))
                    return false;
            return true;
        }
        // a path from code nothing enters carries no value; an arithmetic loop is checked from the ways that enter it
        std::vector<uint32_t> entries;
        if (const auto header = EnclosingArithmeticLoop(func, dominance, *block, reg)) {
            for (const uint32_t id : func.basicBlocks[*header].predecessors)
                if (id < func.basicBlocks.size() && !dominance.Dominates(static_cast<int32_t>(*header), static_cast<int32_t>(id)))
                    entries.push_back(id);
        } else if (block->predecessors.empty()) {
            return block != &func.basicBlocks.front();
        } else {
            for (const uint32_t id : block->predecessors) {
                if (id >= func.basicBlocks.size())
                    return false;
                if (!dominance.Dominates(block->dwBlockId, id))
                    entries.push_back(id);
                else if (LoopWrites(func, block->dwBlockId, id, reg) && !LoopUpdatesArithmetic(func, block->dwBlockId, id, reg))
                    return false;
            }
        }
        if (entries.empty())
            return false;
        if (entries.size() > 1)
            return std::ranges::all_of(entries, [&](uint32_t id) {
                const auto &before = func.basicBlocks[id];
                return FromConstants(func, dominance, before, before.lpTail + 1, reg, depth + 1);
            });
        block = &func.basicBlocks[entries[0]];
        inst = block->lpTail + 1;
    }
    return false;
}

static bool HoldsNoState(const AnalyzedFunction &func, const DominatorIntervals &dominance, const BasicBlock &test, uint8_t reg) {
    if (test.lpTail && FromConstants(func, dominance, test, test.lpTail, reg, 0))
        return true;
    const auto *block = &test;
    for (int steps = 0; steps < 64 && block->lpHead && block->lpTail; ++steps) {
        const auto *inst = block == &test ? block->lpTail : block->lpTail + 1;
        while (inst-- > block->lpHead) {
            if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || inst->operands[0].value.reg != reg)
                continue;
            switch (inst->operation) {
            case LiftedOperation::LOAD:
                return inst->operands.size() > 1 && NonNumberConstant(func, inst->operands[1]);
            case LiftedOperation::CALL:
            case LiftedOperation::CALLFB:
            case LiftedOperation::NAMECALL:
            case LiftedOperation::CONCAT:
            case LiftedOperation::NEWTABLE:
            case LiftedOperation::DUPTABLE:
            case LiftedOperation::NEWCLOSURE:
            case LiftedOperation::DUPCLOSURE:
            case LiftedOperation::GETIMPORT:
            case LiftedOperation::GETGLOBAL:
            case LiftedOperation::GETUPVAL:
            case LiftedOperation::GETTABLE:
            case LiftedOperation::GETTABLEKS:
            case LiftedOperation::GETTABLEN:
            case LiftedOperation::LENGTH:
            case LiftedOperation::NOT:
                return true;
            default:
                // an opaque predicate's arithmetic over constants, in a register a state also used
                return Arithmetic(inst->operation) && FromConstants(func, dominance, *block, inst + 1, reg, 0);
            }
        }
        if (block->predecessors.size() != 1 || block->predecessors[0] >= func.basicBlocks.size())
            return false;
        block = &func.basicBlocks[block->predecessors[0]];
    }
    return false;
}

// a reachable branch still tests one of the threaded dispatcher's state registers
static bool DispatchRemains(const AnalyzedFunction &func, const std::bitset<256> &states, const std::bitset<256> &text) {
    const auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return false;
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals dominance{dominators};
    std::vector<uint8_t> live(blocks.size(), 0);
    std::vector<uint32_t> pending{0};
    live[0] = 1;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        const auto *tail = blocks[id].lpTail;
        // a loop's own prep and step, and a register compared with itself, test no state value
        const auto loop = [](LiftedOperation operation) {
            switch (operation) {
            case LiftedOperation::FORNPREP:
            case LiftedOperation::FORNLOOP:
            case LiftedOperation::FORGPREP:
            case LiftedOperation::FORGPREP_INEXT:
            case LiftedOperation::FORGPREP_NEXT:
            case LiftedOperation::FORGLOOP:
                return true;
            default:
                return false;
            }
        };
        const auto selfCompare = [](const LiftedInstruction &test) {
            const auto registers = std::ranges::count_if(test.operands, [](const LiftedOperand &operand) { return operand.type == LiftedOperandType::Register; });
            const auto first = std::ranges::find_if(test.operands, [](const LiftedOperand &operand) { return operand.type == LiftedOperandType::Register; });
            return registers > 1 && std::ranges::all_of(test.operands, [&](const LiftedOperand &operand) {
                       return operand.type != LiftedOperandType::Register || operand.value.reg == first->value.reg;
                   });
        };
        if (tail && tail->operation == LiftedOperation::JUMPXEQK && !tail->operands.empty() && tail->operands[0].type == LiftedOperandType::Register &&
            (states & text).test(tail->operands[0].value.reg))
            return true;
        // other states are numbers, so a test against another constant is the program's own; a dispatch tests equality
        const bool constantTest = tail && ((tail->operation == LiftedOperation::JUMPXEQK && tail->operands.size() > 2 && NonNumberConstant(func, tail->operands[2])) ||
                                           tail->operation == LiftedOperation::JUMPIFLT || tail->operation == LiftedOperation::JUMPIFNOTLT ||
                                           tail->operation == LiftedOperation::JUMPIFLE || tail->operation == LiftedOperation::JUMPIFNOTLE);
        if (tail && ControlFlowAnalyzer::JumpOperand(tail->operation) && tail->operation != LiftedOperation::JUMP && tail->operation != LiftedOperation::LOADNJUMP &&
            !loop(tail->operation) && !selfCompare(*tail) && !constantTest)
            for (const auto &operand : tail->operands)
                if (operand.type == LiftedOperandType::Register && states.test(operand.value.reg) && !HoldsNoState(func, dominance, blocks[id], operand.value.reg))
                    return true;
        for (const uint32_t succ : blocks[id].successors)
            if (succ < live.size() && !live[succ]) {
                live[succ] = 1;
                pending.push_back(succ);
            }
    }
    return false;
}

static bool SplitOpenReads(AnalyzedFunction &func);

void ControlFlowAnalyzer::DetermineBasicBlocksInternalAdvanced(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
    const bool restored = RestoreReturnJumps(func);
    if (const bool trampolines = DropJumpTrampolines(func); DropNopSkips(*func.lpLiftedFunction) || trampolines || restored)
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
    this->LinkBasicBlocks(func.basicBlocks);
    const auto passes = [&] {
        // layout follows edges, so the ones opaque predicates fake go first; dead scratch math gone, twin arms match.
        // Compiler output repeats tails (every `break` arm) on purpose, so copies merge only in code shown to carry junk.
        // a dispatcher's entry that the layout turned from a fallthrough into a jump threads on the next pass
        for (int pass = 0; pass < 8; ++pass) {
            bool folded = false, dispatched = false;
            bool threaded = true;
            for (int round = 0; round < 64 && threaded; ++round) {
                threaded = false;
                if (DropNopSkips(*func.lpLiftedFunction)) {
                    func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
                    this->LinkBasicBlocks(func.basicBlocks);
                }
                if (!this->FoldConstantBranches(func, threaded))
                    break;
                folded = true;
                dispatched |= threaded;
                // a fold that drops the load a LOADB skipped leaves a plain load the dispatch walk passes
                threaded |= DropNopSkips(*func.lpLiftedFunction);
                if (threaded) {
                    func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
                    this->LinkBasicBlocks(func.basicBlocks);
                }
            }
            if (folded) {
                if (dispatched || m_opaqueTests.contains(func.lpLiftedFunction))
                    FoldTwinArms(func);
                func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
                this->LinkBasicBlocks(func.basicBlocks);
            }
            // the dispatcher left behind still jumps into every state, which would order the layout by dead edges
            if (dispatched && m_dispatchStates.contains(func.lpLiftedFunction) && !func.basicBlocks.empty()) {
                std::vector<uint8_t> live(func.basicBlocks.size(), 0);
                std::vector<uint32_t> pending{0};
                live[0] = 1;
                while (!pending.empty()) {
                    const uint32_t id = pending.back();
                    pending.pop_back();
                    for (const uint32_t succ : func.basicBlocks[id].successors)
                        if (succ < live.size() && !live[succ]) {
                            live[succ] = 1;
                            pending.push_back(succ);
                        }
                }
                bool cleared = false;
                // a loop's end is linked to its prep, whatever its own jump runs through first
                auto &code = func.lpLiftedFunction->instructions;
                const auto run = ReachedCode(code.data(), static_cast<int32_t>(code.size()));
                for (auto &block : func.basicBlocks)
                    if (!live[block.dwBlockId] && block.lpHead)
                        for (auto *inst = block.lpHead; inst <= block.lpTail; ++inst)
                            if (inst->operation != LiftedOperation::NOP && !run[inst - code.data()]) {
                                inst->operation = LiftedOperation::NOP;
                                inst->operands.clear();
                                cleared = true;
                            }
                if (cleared) {
                    func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
                    this->LinkBasicBlocks(func.basicBlocks);
                }
            }
            const bool relaid = this->NormalizeLayout(func, dispatched && m_dispatchStates.contains(func.lpLiftedFunction));
            if (relaid) {
                func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
                this->LinkBasicBlocks(func.basicBlocks);
                // copies the shuffled layout fell into are entered by jumps now
                if (FoldTwinArms(func)) {
                    func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
                    this->LinkBasicBlocks(func.basicBlocks);
                }
            }
            if (!dispatched || !relaid)
                break;
        }
    };
    // a dispatcher is threaded only when that removes all of it: a state body entered both by threaded jumps and by a
    // surviving dispatch has no structured form
    auto *lifted = func.lpLiftedFunction;
    if (m_keepDispatchers || m_threadingUndone.contains(lifted) || !HasDispatchCandidate(*lifted)) {
        passes();
    } else {
        auto *deserialized = lifted->lpDeserialized;
        auto instructions = lifted->instructions;
        auto inlineOrigin = lifted->inlineOrigin;
        auto inlineLine = lifted->inlineLine;
        auto recoveredCallAt = lifted->recoveredCallAt;
        auto upvalueCloses = lifted->upvalueCloses;
        auto lineinfo = deserialized->lineinfo;
        auto locvars = deserialized->locvars;
        auto codeMovedTo = deserialized->codeMovedTo;
        const auto abslineinfoOffset = deserialized->abslineinfoOffset;
        const auto linegaplog2 = deserialized->linegaplog2;
        const bool flattened = m_flattened;
        m_threadingAllowed = true;
        const auto text = TextStates(instructions, func);
        passes();
        // a loop latch the states share merges what each one stored; laid out again, every store has a jump of its own
        bool relaid = false;
        const auto pending = [&] {
            const auto states = m_dispatchStates.find(lifted);
            return states == m_dispatchStates.end() || DispatchRemains(func, states->second, text);
        };
        // a retry that ends where the last one did goes round the same way to the end
        auto last = FoldDigest(lifted);
        for (int retry = 0; retry < 4 && pending() && this->NormalizeLayout(func, true); ++retry) {
            relaid = true;
            func.basicBlocks = this->PartitionBlocks(lifted);
            this->LinkBasicBlocks(func.basicBlocks);
            passes();
            if (const auto now = FoldDigest(lifted); now != last)
                last = now;
            else
                break;
        }
        m_threadingAllowed = false;
        const auto states = m_dispatchStates.find(lifted);
        if (states == m_dispatchStates.end() ? relaid : DispatchRemains(func, states->second, text) || CrossesJoin(func) || LatchHeadsLoop(func)) {
            m_threadingUndone.insert(lifted);
            m_flattened = flattened;
            if (states != m_dispatchStates.end())
                m_dispatchStates.erase(states);
            Explain(func.basicBlocks.front(), "optimize: threading left part of the dispatcher live; undone");
            lifted->instructions = std::move(instructions);
            lifted->inlineOrigin = std::move(inlineOrigin);
            lifted->inlineLine = std::move(inlineLine);
            lifted->recoveredCallAt = std::move(recoveredCallAt);
            lifted->upvalueCloses = std::move(upvalueCloses);
            deserialized->lineinfo = std::move(lineinfo);
            deserialized->locvars = std::move(locvars);
            deserialized->codeMovedTo = std::move(codeMovedTo);
            deserialized->abslineinfoOffset = abslineinfoOffset;
            deserialized->linegaplog2 = linegaplog2;
            func.basicBlocks = this->PartitionBlocks(lifted);
            this->LinkBasicBlocks(func.basicBlocks);
            passes();
        }
    }
    bool split = false;
    while (SplitOpenReads(func)) {
        split = true;
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    if (split) {
        this->NormalizeLayout(func, true);
        // a list and its reader stand in one block
        auto &code = func.lpLiftedFunction->instructions;
        for (size_t at = 0; at < code.size(); ++at) {
            if (code[at].operation != LiftedOperation::JUMP)
                continue;
            size_t next = at + 1;
            while (next < code.size() && code[next].operation == LiftedOperation::NOP)
                ++next;
            const int32_t target = Fission::JumpTargetOf(code[at], static_cast<int32_t>(at));
            if (target > static_cast<int32_t>(at) && target <= static_cast<int32_t>(next)) {
                code[at].operation = LiftedOperation::NOP;
                code[at].operands.clear();
            }
        }
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
        passes();
    }
    for (auto &sub : func.innerFunctions) {
        this->DetermineBasicBlocksInternalAdvanced(sub);
    }
}

AnalyzedFunction ControlFlowAnalyzer::DetermineBasicBlocks(LiftedFunction *lpLiftedFunction) {
    DEBUG_ASSERT(lpLiftedFunction != nullptr);
    auto analyzed = DetermineBasicBlocksInternal(lpLiftedFunction);
    DetermineBasicBlocksInternalAdvanced(analyzed);
    return analyzed;
}

// Luau copies the `return` after an if-chain into every arm. When the copies return a variable the chain reads or
// assigns, the earlier copies become jumps to the last one, restoring the chain's shared exit.
bool ControlFlowAnalyzer::ConvergeReturns(AnalyzedFunction &func) {
    auto &blocks = func.basicBlocks;
    const auto dominators = ImmediateDominators(func);
    const auto idom = [&](int32_t id) { return DominatorOf(dominators, id); };
    std::vector<int32_t> depths(dominators.size(), -1);
    const auto depthOf = [&](int32_t id) {
        std::vector<int32_t> chain;
        int32_t cursor = id;
        for (; cursor != -1 && depths[cursor] == -1; cursor = idom(cursor))
            chain.push_back(cursor);
        int32_t depth = cursor == -1 ? -1 : depths[cursor];
        for (auto at = chain.rbegin(); at != chain.rend(); ++at)
            depths[*at] = ++depth;
        return depths[id];
    };

    std::map<std::pair<int32_t, int32_t>, std::vector<uint32_t>> copies;
    for (const auto &block : blocks) {
        const auto *tail = block.lpTail;
        if (block.bType != BlockType::Dead && tail && tail->operation == LiftedOperation::RETURN && tail->operands.size() >= 2 &&
            tail->operands[0].type == LiftedOperandType::Register && tail->operands[1].value.imm.n >= 2 && DominatorReached(dominators, block.dwBlockId))
            copies[{tail->operands[0].value.reg, tail->operands[1].value.imm.n}].push_back(block.dwBlockId);
    }

    const auto &source = *func.lpLiftedFunction->lpDeserialized;
    for (auto &[shape, members] : copies) {
        // a copy keeps the line of the code before it; a return on a line of its own was written there
        const uint32_t closing = members.back();
        std::erase_if(members, [&](const uint32_t id) {
            const auto at = static_cast<int32_t>(blocks[id].lpTail - func.lpLiftedFunction->instructions.data());
            return id != closing && blocks[id].lpTail != blocks[id].lpHead && source.LineAt(at).value_or(-1) > source.LineAt(at - 1).value_or(-1);
        });
        if (members.size() < 2)
            continue;
        const int32_t first = shape.first, last = shape.first + shape.second - 2;
        const uint32_t kept = members.back();

        const auto writes = [&](const LiftedInstruction &inst, int32_t reg) {
            for (size_t i = 0; i < inst.operands.size(); ++i) {
                const auto access = SSABuilder::GetRegisterAccess(inst, i);
                if (inst.operands[i].type == LiftedOperandType::Register && inst.operands[i].value.reg == reg &&
                    (access == AccessType::Write || access == AccessType::ReadWrite))
                    return true;
            }
            return false;
        };
        // registers each copy reads before writing them
        bool work = false;
        std::vector<std::pair<uint32_t, int32_t>> reads;
        for (const uint32_t id : members) {
            std::set<int32_t> written;
            for (auto *inst = blocks[id].lpHead; inst <= blocks[id].lpTail; ++inst) {
                if (id != kept && inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::RETURN)
                    work = true;
                for (size_t i = 0; i < inst->operands.size(); ++i) {
                    const auto &operand = inst->operands[i];
                    const auto access = SSABuilder::GetRegisterAccess(*inst, i);
                    if (operand.type == LiftedOperandType::Register && operand.value.reg >= first && operand.value.reg <= last &&
                        (access == AccessType::Read || access == AccessType::ReadWrite) && written.insert(operand.value.reg).second)
                        reads.emplace_back(id, operand.value.reg);
                }
                for (int32_t reg = first; reg <= last; ++reg)
                    if (writes(*inst, reg))
                        written.insert(reg);
            }
        }
        if (reads.empty() || !work)
            continue;

        int32_t head = static_cast<int32_t>(members.front());
        for (const uint32_t id : members) {
            if (head == -1)
                break;
            int32_t cursor = static_cast<int32_t>(id);
            int32_t headDepth = depthOf(head), cursorDepth = depthOf(cursor);
            for (; headDepth > cursorDepth; --headDepth)
                head = idom(head);
            for (; cursorDepth > headDepth; --cursorDepth)
                cursor = idom(cursor);
            while (head != cursor) {
                head = idom(head);
                cursor = idom(cursor);
            }
        }
        if (head < 0)
            continue;

        // a copy shares the chain's variable only when its old value can arrive from the head; a temporary each arm
        // computes afresh is not one, and an arm that only returns is a guard clause
        const auto arrivesFromHead = [&](uint32_t member, int32_t reg) {
            if (member == static_cast<uint32_t>(head))
                return true;
            std::set<uint32_t> seen;
            std::vector<uint32_t> pending(blocks[member].predecessors.begin(), blocks[member].predecessors.end());
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (id == static_cast<uint32_t>(head))
                    return true;
                if (!seen.insert(id).second)
                    continue;
                bool fresh = false;
                for (auto *inst = blocks[id].lpHead; inst && inst <= blocks[id].lpTail && !fresh; ++inst)
                    fresh = writes(*inst, reg);
                if (!fresh)
                    pending.insert(pending.end(), blocks[id].predecessors.begin(), blocks[id].predecessors.end());
            }
            return false;
        };
        if (std::ranges::none_of(reads, [&](const auto &read) { return arrivesFromHead(read.first, read.second); }))
            continue;

        // the copies must hang off the chain through forward edges only; a loop in between would turn a copy into a break
        bool straight = std::ranges::none_of(blocks[head].predecessors, [&](uint32_t pred) { return pred >= static_cast<uint32_t>(head); });
        std::set<uint32_t> region(members.begin(), members.end());
        std::vector<uint32_t> pending(members.begin(), members.end());
        while (straight && !pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            if (std::ranges::any_of(blocks[id].successors, [&](uint32_t succ) { return succ <= id; }))
                straight = false;
            if (id == static_cast<uint32_t>(head))
                continue;
            for (const uint32_t pred : blocks[id].predecessors) {
                if (pred >= id)
                    straight = false;
                else if (region.insert(pred).second)
                    pending.push_back(pred);
            }
        }
        if (!straight)
            continue;

        ProvenEdit edit(func);
        edit.Begin();
        auto *const instructions = func.lpLiftedFunction->instructions.data();
        const auto target = blocks[kept].lpTail - instructions;
        for (const uint32_t id : members) {
            if (id == kept)
                continue;
            auto *copy = blocks[id].lpTail;
            copy->operation = LiftedOperation::JUMP;
            // the second operand tells this jump from the compiler's own
            copy->operands.assign(2, LiftedOperand{});
            copy->operands[0].type = copy->operands[1].type = LiftedOperandType::ImmediateInteger;
            copy->operands[0].value.imm.n = static_cast<int32_t>(target - (copy - instructions));
            copy->operands[1].value.imm.n = 0;
            copy->instructionRemarks = std::format("INFO: copied return converges on PC {}", target);
        }
        if (!edit.Holds())
            continue;
        Explain(blocks[kept], "optimize: {} copies of this return converge here", members.size());
        return true;
    }
    return false;
}

bool ControlFlowAnalyzer::FoldConditionValues(AnalyzedFunction &func) {
    auto &blocks = func.basicBlocks;
    const auto realInstruction = [](const BasicBlock &block) -> LiftedInstruction * {
        LiftedInstruction *found = nullptr;
        if (!block.lpHead || !block.lpTail)
            return nullptr;
        for (auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP)
                continue;
            if (found)
                return nullptr;
            found = inst;
        }
        return found;
    };
    const auto boolLoad = [](const LiftedInstruction *inst, LiftedOperation operation) {
        return inst && inst->operation == operation && inst->operands.size() >= 2 && inst->operands[0].type == LiftedOperandType::Register &&
               inst->operands[1].type == LiftedOperandType::ImmediateBool;
    };

    // `local x [= constant]` ahead of the test, never read: its arms are statements storing to it, as one value would be its initializer
    const auto declaredAhead = [](const BasicBlock &header, const uint8_t reg) {
        for (const auto *inst = header.lpTail; inst >= header.lpHead; --inst) {
            const bool names = std::ranges::any_of(inst->operands, [&](const LiftedOperand &operand) {
                return operand.type == LiftedOperandType::Register && operand.value.reg == reg;
            });
            if (names)
                return inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 && inst->operands[1].type != LiftedOperandType::Register;
            if (inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB || inst->operation == LiftedOperation::CONCAT ||
                inst->operation == LiftedOperation::SETLIST || inst->operation == LiftedOperation::GETVARARGS)
                return false;
        }
        return false;
    };

    bool changed = false;
    for (auto &header : blocks) {
        auto *branch = header.lpTail;
        if (header.bType == BlockType::Dead || !branch || !header.ifStatementTrue || !header.ifStatementFalse)
            continue;
        switch (branch->operation) {
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPXEQK:
            break;
        default:
            continue;
        }
        const auto &taken = blocks[*header.ifStatementTrue], &fallthrough = blocks[*header.ifStatementFalse];
        // `if x then else end`: a truthiness test whose arms are empty decides nothing
        if ((branch->operation == LiftedOperation::JUMPIF || branch->operation == LiftedOperation::JUMPIFNOT) && taken.lpHead > branch) {
            auto *cursor = branch + 1;
            while (cursor < taken.lpHead && cursor->operation == LiftedOperation::NOP)
                ++cursor;
            if (cursor == taken.lpHead) {
                branch->operation = LiftedOperation::NOP;
                branch->operands.clear();
                Explain(header, "optimize: both arms of a truthiness test are empty; branch dropped");
                changed = true;
                continue;
            }
        }
        if (const auto &origin = func.lpLiftedFunction->inlineOrigin; m_deferInlineSelects) {
            const auto pc = static_cast<size_t>(branch - func.lpLiftedFunction->instructions.data());
            // the callee's own select stays unfolded too, so a recovery compares the two bodies in one form
            if (func.lpLiftedFunction->inlinedElsewhere || (pc < origin.size() && origin[pc] >= 0)) {
                m_deferredInlineSelect = true;
                continue;
            }
        }
        auto *falseLoad = realInstruction(fallthrough);
        auto *trueLoad = realInstruction(taken);
        LiftedInstruction *falseJump = nullptr;
        if (boolLoad(falseLoad, LiftedOperation::LOADNJUMP) && boolLoad(trueLoad, LiftedOperation::LOAD) &&
            falseLoad->operands[0].value.reg == trueLoad->operands[0].value.reg && falseLoad->operands[1].value.imm.b != trueLoad->operands[1].value.imm.b) {
            // the arms sit between the branch and their join, reached only through this branch
            if (fallthrough.lpHead != branch + 1 || taken.lpHead != fallthrough.lpTail + 1 || fallthrough.predecessors.size() != 1 ||
                taken.predecessors.size() != 1 || fallthrough.successors.size() != 1 || taken.successors != fallthrough.successors)
                continue;
            // a loop's back edge into the join changes nothing here; another way forward into it is a longer condition's
            const auto &join = blocks[fallthrough.successors[0]];
            if (join.lpHead != taken.lpTail + 1 ||
                std::ranges::count_if(join.predecessors, [&](uint32_t pred) { return pred < blocks.size() && blocks[pred].lpHead < join.lpHead; }) != 2)
                continue;
        } else if (!ConstantSelect(func, header, falseLoad, falseJump, trueLoad) || declaredAhead(header, falseLoad->operands[0].value.reg)) {
            continue;
        }

        OperandList operands{falseLoad->operands[0]};
        operands.insert(operands.end(), branch->operands.begin(), branch->operands.end());
        operands.emplace_back().type = LiftedOperandType::ImmediateInteger;
        operands.back().value.imm.n = static_cast<int32_t>(branch->operation);
        operands.push_back(trueLoad->operands[1]);
        operands.push_back(falseLoad->operands[1]);
        branch->operation = LiftedOperation::CONDVALUE;
        branch->operands = std::move(operands);
        for (auto *load : {falseLoad, falseJump, trueLoad}) {
            if (!load)
                continue;
            load->operation = LiftedOperation::NOP;
            load->operands.clear();
        }
        Explain(header, "optimize: branch only selects between two constants; folded into one value");
        changed = true;
    }
    return changed;
}

// whether a test settled as `decision` goes to `succ`; both its ways can lead to one block
static bool EdgeTaken(const std::vector<BasicBlock> &blocks, const BasicBlock &block, uint32_t succ, const LiftedInstruction *takenHead, bool decision) {
    // a block of nothing on the way is linked past
    const auto *at = takenHead;
    while (at != blocks[succ].lpHead && at >= blocks.front().lpHead && at < blocks.back().lpTail && at->operation == LiftedOperation::NOP)
        ++at;
    return (blocks[succ].lpHead == at) == decision || std::ranges::all_of(block.successors, [&](const uint32_t other) { return other == succ; });
}

// The VM nils every frame slot above the parameters on entry, so a register can be known before any write.
// Optimistic propagation over executable edges only: a branch decided by constants never feeds its dead arm.
struct FoldTableShape;
// a register's value as constant folding knows it; a table is one no other register or call can reach
struct FoldValue {
    // Object is a table or function other code may hold too, and OneOf, Falsy, Truthy and Range (numbers in [number, upper]) are what a
    // join of differing values still knows; only tests read these
    enum class Kind : uint8_t { Nil, Bool, Number, String, Table, Falsy, Truthy, Range, Object, OneOf } kind;
    bool boolean = false;
    double number = 0;
    const std::string *text = nullptr;
    // owned by the fold that made it, which outlives every value it hands out
    const FoldTableShape *table = nullptr;
    double upper = 0;
    enum class Special : uint8_t { None, NaN, PosInf, NegInf } special = Special::None;
    // 0 or -0: what `x == 0` tells, and what paths holding one each leave
    bool eitherZero = false;
    // the values it is one of, all true to a test; owned like `table`
    const std::vector<FoldValue> *choices = nullptr;
    // where a table was made that only registers hold yet; `boolean` tells that this runs once
    const LiftedInstruction *site = nullptr;
    bool Truthy() const { return kind != Kind::Nil && kind != Kind::Falsy && (kind != Kind::Bool || boolean); }
    bool Lossy() const { return kind >= Kind::Falsy; }
    bool Refers() const { return kind == Kind::Table || kind == Kind::Object; }
    bool IsNaN() const { return kind == Kind::Number && (special == Special::NaN || Fission::IsNaNDouble(number)); }
    bool IsFinite() const { return kind != Kind::Number || (special == Special::None && Fission::IsFiniteDouble(number)); }
    // as `==` in Luau, which takes 0 and -0 for one
    bool operator==(const FoldValue &other) const;
};
// a fresh table's whole contents: its array part with no holes, and its string-keyed fields
struct FoldTableShape {
    std::vector<FoldValue> array;
    std::vector<std::pair<std::string, FoldValue>> fields;
};
bool FoldValue::operator==(const FoldValue &other) const {
    if (kind != other.kind)
        return false;
    switch (kind) {
    case Kind::Nil:
    case Kind::Falsy:
    case Kind::Truthy:
        return true;
    case Kind::Object:
        return site == other.site;
    case Kind::Range:
        return number == other.number && upper == other.upper;
    case Kind::Bool:
        return boolean == other.boolean;
    case Kind::Number:
        if (IsNaN() || other.IsNaN() || special != other.special)
            return false;
        return special == Special::None ? number == other.number : true;
    case Kind::String:
        return *text == *other.text;
    case Kind::OneOf:
        return choices == other.choices || *choices == *other.choices;
    case Kind::Table:
        return table == other.table || (table && other.table && table->array == other.table->array && table->fields == other.table->fields);
    }
    return false;
}

static std::span<const FoldValue> ChoicesOf(const FoldValue &value) {
    return value.kind == FoldValue::Kind::OneOf ? std::span<const FoldValue>{*value.choices} : std::span{&value, 1};
}

// The least and the greatest number it can be, where it is one and no NaN.
static std::optional<std::pair<double, double>> NumberSpan(const FoldValue &value) {
    std::optional<std::pair<double, double>> span;
    for (const auto &choice : ChoicesOf(value)) {
        if (choice.kind != FoldValue::Kind::Range && (choice.kind != FoldValue::Kind::Number || choice.IsNaN()))
            return std::nullopt;
        const double upper = choice.kind == FoldValue::Kind::Range ? choice.upper : choice.number;
        span = span ? std::pair{(std::min)(span->first, choice.number), (std::max)(span->second, upper)} : std::pair{choice.number, upper};
    }
    return span;
}

// What `test` says of every pair of values the two can be, where that is one answer.
template <typename Test> static std::optional<bool> ForEveryChoice(const FoldValue &a, const FoldValue &b, Test &&test) {
    std::optional<bool> every;
    for (const auto &left : ChoicesOf(a))
        for (const auto &right : ChoicesOf(b)) {
            const std::optional<bool> one = test(left, right);
            if (!one || (every && *every != *one))
                return std::nullopt;
            every = one;
        }
    return every;
}

// Whether `a == b`, which values of two types never are, whatever metamethods they have.
static std::optional<bool> KnownEqual(const FoldValue &a, const FoldValue &b) {
    using Kind = FoldValue::Kind;
    return ForEveryChoice(a, b, [](const FoldValue &left, const FoldValue &right) -> std::optional<bool> {
        if (left.Truthy() != right.Truthy())
            return false;
        const auto typeOf = [](const FoldValue &value) { return value.kind == Kind::Range ? Kind::Number : value.Refers() ? Kind::Object : value.kind; };
        const auto untyped = [](Kind kind) { return kind == Kind::Truthy || kind == Kind::Falsy; };
        if (untyped(left.kind) || untyped(right.kind))
            return std::nullopt;
        if (typeOf(left) != typeOf(right))
            return false;
        // a known table is in no other register, and one with no metatable equals itself alone
        if (left.Refers() && (left.kind != right.kind || (left.site && right.site && left.site != right.site)))
            return false;
        if (left.kind == Kind::Object && left.site && left.site == right.site && left.boolean)
            return true;
        if (const auto x = NumberSpan(left), y = NumberSpan(right); x && y && (x->second < y->first || y->second < x->first))
            return false;
        return left.Lossy() || right.Lossy() || left.Refers() ? std::nullopt : std::optional{left == right};
    });
}

// Whether `a < b`, or `a <= b`, for numbers.
static std::optional<bool> KnownOrdered(const FoldValue &a, const FoldValue &b, bool orEqual) {
    return ForEveryChoice(a, b, [orEqual](const FoldValue &left, const FoldValue &right) -> std::optional<bool> {
        const auto counts = [](const FoldValue &value) { return value.kind == FoldValue::Kind::Number || value.kind == FoldValue::Kind::Range; };
        if (!counts(left) || !counts(right))
            return std::nullopt;
        if (left.IsNaN() || right.IsNaN())
            return false;
        const auto x = *NumberSpan(left), y = *NumberSpan(right);
        if (orEqual ? x.second <= y.first : x.second < y.first)
            return true;
        return (orEqual ? y.second < x.first : y.second <= x.first) ? std::optional{false} : std::nullopt;
    });
}

static bool IsArithmetic(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::ADD:
    case LiftedOperation::SUB:
    case LiftedOperation::MUL:
    case LiftedOperation::DIV:
    case LiftedOperation::MOD:
    case LiftedOperation::POW:
    case LiftedOperation::IDIV:
    case LiftedOperation::ADDK:
    case LiftedOperation::SUBK:
    case LiftedOperation::MULK:
    case LiftedOperation::DIVK:
    case LiftedOperation::MODK:
    case LiftedOperation::POWK:
    case LiftedOperation::IDIVK:
    case LiftedOperation::SUBRK:
    case LiftedOperation::DIVRK:
    case LiftedOperation::MINUS:
        return true;
    default:
        return false;
    }
}

// `and` and `or` give one of their operands
static bool IsSelection(LiftedOperation operation) {
    return operation == LiftedOperation::AND || operation == LiftedOperation::OR || operation == LiftedOperation::ANDK || operation == LiftedOperation::ORK;
}

static FoldValue MakeNaN() {
    FoldValue out{FoldValue::Kind::Number, false, 0};
    out.special = FoldValue::Special::NaN;
    return out;
}

static FoldValue MakeInfinity(bool negative) {
    FoldValue out{FoldValue::Kind::Number, false, 0};
    out.special = negative ? FoldValue::Special::NegInf : FoldValue::Special::PosInf;
    out.number = negative ? -Fission::InfinityDouble : Fission::InfinityDouble;
    return out;
}

static FoldValue MakeNumber(double value) {
    if (Fission::IsNaNDouble(value))
        return MakeNaN();
    if (!Fission::IsFiniteDouble(value))
        return MakeInfinity((std::bit_cast<uint64_t>(value) >> 63) != 0);
    FoldValue out{FoldValue::Kind::Number, false, value};
    return out;
}

static bool IsInfinity(const FoldValue &value) {
    return value.kind == FoldValue::Kind::Number && (value.special == FoldValue::Special::PosInf || value.special == FoldValue::Special::NegInf);
}

static bool IsNegative(const FoldValue &value) {
    return value.special == FoldValue::Special::NegInf || ((std::bit_cast<uint64_t>(value.number) >> 63) != 0);
}

static FoldValue EitherZero() {
    FoldValue out{FoldValue::Kind::Number, false, 0};
    out.eitherZero = true;
    return out;
}

static bool SameValue(const FoldValue &a, const FoldValue &b) {
    if (a.kind == FoldValue::Kind::OneOf && b.kind == FoldValue::Kind::OneOf)
        return a.choices == b.choices || std::ranges::equal(*a.choices, *b.choices, SameValue);
    return a == b && (a.kind != FoldValue::Kind::Number || (a.eitherZero == b.eitherZero && (a.eitherZero || IsNegative(a) == IsNegative(b))));
}

// A table once a second register holds it.
static FoldValue Shared(const FoldValue &table) {
    FoldValue shared{FoldValue::Kind::Object, table.boolean};
    shared.site = table.site;
    return shared;
}

// What a register still holds where paths holding `a` and `b` meet.
static std::optional<FoldValue> JoinValues(const FoldValue &a, const FoldValue &b, std::deque<std::vector<FoldValue>> &owned) {
    using Kind = FoldValue::Kind;
    if (SameValue(a, b))
        return a;
    if (a == b && a.kind == Kind::Number)
        return EitherZero();
    if (a.Truthy() != b.Truthy())
        return std::nullopt;
    if (!a.Truthy())
        return FoldValue{Kind::Falsy};
    if (a.kind != Kind::Truthy && b.kind != Kind::Truthy) {
        const auto x = NumberSpan(a), y = NumberSpan(b);
        std::vector<FoldValue> choices;
        for (const auto &side : {ChoicesOf(a), ChoicesOf(b)})
            for (auto choice : side) {
                if (choice.kind == Kind::Table)
                    choice = Shared(choice);
                const auto same = std::ranges::find_if(choices, [&](const FoldValue &other) { return other == choice; });
                if (same == choices.end())
                    choices.push_back(choice);
                else if (!SameValue(*same, choice))
                    *same = EitherZero();
            }
        constexpr size_t kChoices = 8;
        if (choices.size() == 1)
            return choices.front();
        for (const auto *side : {&a, &b})
            if (std::ranges::equal(choices, ChoicesOf(*side), SameValue))
                return *side;
        if (choices.size() <= kChoices && std::ranges::none_of(choices, [](const FoldValue &choice) { return choice.kind == Kind::Range; })) {
            FoldValue either{Kind::OneOf};
            either.choices = &owned.emplace_back(std::move(choices));
            return either;
        }
        if (x && y) {
            FoldValue range{Kind::Range, false, (std::min)(x->first, y->first)};
            range.upper = (std::max)(x->second, y->second);
            return range;
        }
    }
    return FoldValue{Kind::Truthy};
}

static std::optional<FoldValue> FoldKnownArithmetic(LiftedOperation operation, const FoldValue &lhs, const FoldValue &rhs) {
    if (lhs.kind != FoldValue::Kind::Number || rhs.kind != FoldValue::Kind::Number)
        return std::nullopt;
    const bool lhsNaN = lhs.IsNaN(), rhsNaN = rhs.IsNaN();
    const bool lhsInf = IsInfinity(lhs), rhsInf = IsInfinity(rhs);
    const auto add = [&]() -> FoldValue {
        if (lhsNaN || rhsNaN)
            return MakeNaN();
        if (lhsInf && rhsInf)
            return IsNegative(lhs) == IsNegative(rhs) ? MakeInfinity(IsNegative(lhs)) : MakeNaN();
        if (lhsInf)
            return lhs;
        if (rhsInf)
            return rhs;
        return MakeNumber(lhs.number + rhs.number);
    };
    const auto sub = [&]() -> FoldValue {
        if (lhsNaN || rhsNaN)
            return MakeNaN();
        if (lhsInf && rhsInf)
            return IsNegative(lhs) != IsNegative(rhs) ? lhs : MakeNaN();
        if (lhsInf)
            return lhs;
        if (rhsInf)
            return MakeInfinity(!IsNegative(rhs));
        return MakeNumber(lhs.number - rhs.number);
    };
    const auto mul = [&]() -> FoldValue {
        if (lhsNaN || rhsNaN)
            return MakeNaN();
        if (lhsInf || rhsInf) {
            if ((!lhsInf && lhs.number == 0) || (!rhsInf && rhs.number == 0))
                return MakeNaN();
            const bool negative = IsNegative(lhs) != IsNegative(rhs);
            return MakeInfinity(negative);
        }
        return MakeNumber(lhs.number * rhs.number);
    };
    const auto div = [&]() -> FoldValue {
        if (lhsNaN || rhsNaN)
            return MakeNaN();
        if (lhsInf && rhsInf)
            return MakeNaN();
        if (lhsInf)
            return MakeInfinity(IsNegative(lhs) != IsNegative(rhs));
        if (rhsInf) {
            const double zero = IsNegative(lhs) != IsNegative(rhs) ? -0.0 : 0.0;
            return MakeNumber(zero);
        }
        if (rhs.number == 0) {
            if (lhs.number == 0)
                return MakeNaN();
            return MakeInfinity(IsNegative(lhs) != IsNegative(rhs));
        }
        return MakeNumber(lhs.number / rhs.number);
    };
    switch (operation) {
    case LiftedOperation::ADD:
    case LiftedOperation::ADDK:
        return add();
    case LiftedOperation::SUB:
    case LiftedOperation::SUBK:
    case LiftedOperation::SUBRK:
        return sub();
    case LiftedOperation::MUL:
    case LiftedOperation::MULK:
        return mul();
    case LiftedOperation::DIV:
    case LiftedOperation::DIVK:
    case LiftedOperation::DIVRK:
        return div();
    case LiftedOperation::MOD:
    case LiftedOperation::MODK: {
        if (lhsNaN || rhsNaN || lhsInf || rhsInf || rhs.number == 0)
            return MakeNaN();
        return MakeNumber(lhs.number - std::floor(lhs.number / rhs.number) * rhs.number);
    }
    case LiftedOperation::IDIV:
    case LiftedOperation::IDIVK: {
        const auto quotient = div();
        if (quotient.IsNaN() || IsInfinity(quotient))
            return quotient;
        return MakeNumber(std::floor(quotient.number));
    }
    case LiftedOperation::POW:
    case LiftedOperation::POWK: {
        if ((!rhsNaN && rhs.number == 0) || (!lhsNaN && !lhsInf && lhs.number == 1.0))
            return MakeNumber(1.0);
        if (lhsNaN || rhsNaN)
            return MakeNaN();
        const bool root = operation == LiftedOperation::POWK && !rhsInf && rhs.number == 0.5;
        if (root && lhsInf && IsNegative(lhs))
            return MakeNaN();
        if (lhsInf || rhsInf) {
            if (!lhsInf && lhs.number == -1.0)
                return MakeNumber(1.0);
            if (!lhsInf) {
                const double magnitude = std::abs(lhs.number);
                const bool reciprocal = rhs.special == FoldValue::Special::NegInf || (!rhsInf && rhs.number < 0);
                if (magnitude > 1.0)
                    return reciprocal ? MakeNumber(0.0) : MakeInfinity(false);
                if (magnitude < 1.0)
                    return reciprocal ? MakeInfinity(false) : MakeNumber(0.0);
                return MakeNaN();
            }
            if (lhsInf && !rhsInf) {
                const bool reciprocal = rhs.number < 0;
                const bool negative = std::floor(rhs.number) == rhs.number && std::fmod(rhs.number, 2.0) != 0.0 && IsNegative(lhs);
                return reciprocal ? MakeNumber(negative ? -0.0 : 0.0) : MakeInfinity(negative);
            }
            return IsNegative(rhs) ? MakeNumber(0.0) : MakeInfinity(false);
        }
        return MakeNumber(operation == LiftedOperation::POWK ? Fission::PowerByConstant(lhs.number, rhs.number) : std::pow(lhs.number, rhs.number));
    }
    default:
        return std::nullopt;
    }
}

// A zero of unknown sign folds only where both signs come to the same.
static std::optional<FoldValue> FoldArithmetic(LiftedOperation operation, const FoldValue &lhs, const FoldValue &rhs) {
    if (!lhs.eitherZero && !rhs.eitherZero)
        return FoldKnownArithmetic(operation, lhs, rhs);
    const std::array zeros{MakeNumber(0.0), MakeNumber(-0.0)};
    std::optional<FoldValue> met;
    for (const auto &left : lhs.eitherZero ? std::span<const FoldValue>{zeros} : std::span{&lhs, 1})
        for (const auto &right : rhs.eitherZero ? std::span<const FoldValue>{zeros} : std::span{&rhs, 1}) {
            const auto value = FoldKnownArithmetic(operation, left, right);
            if (!value || (met && !(*met == *value) && !(met->IsNaN() && value->IsNaN())))
                return std::nullopt;
            met = met && !met->IsNaN() && !SameValue(*met, *value) ? EitherZero() : *value;
        }
    return met;
}

static FoldValue FoldNegate(const FoldValue &value) {
    if (value.eitherZero)
        return value;
    if (value.IsNaN())
        return MakeNaN();
    if (value.special == FoldValue::Special::PosInf)
        return MakeInfinity(true);
    if (value.special == FoldValue::Special::NegInf)
        return MakeInfinity(false);
    return MakeNumber(-value.number);
}


static const LiftedFunction *ClosureProto(const LiftedFunction &parent, const LiftedInstruction &closure) {
    const auto *deserialized = parent.lpDeserialized;
    const long k = closure.operands.size() > 1 ? closure.operands[1].value.imm.k : -1;
    if (closure.operation != LiftedOperation::NEWCLOSURE || !deserialized || k < 0 || static_cast<size_t>(k) >= deserialized->subfunctions.size())
        return nullptr;
    // the lifted ones stand in the same order, with some left out
    const auto *proto = deserialized->subfunctions[k];
    for (size_t at = (std::min)(static_cast<size_t>(k) + 1, parent.subfunctions.size()); at-- > 0;)
        if (parent.subfunctions[at].lpDeserialized == proto)
            return &parent.subfunctions[at];
    return nullptr;
}

// whether `function`, or a closure it hands that upvalue on to, can store to its upvalue `index`
static bool WritesUpvalue(const LiftedFunction &function, int32_t index, int depth) {
    if (depth > 8)
        return true;
    const LiftedFunction *capturing = nullptr;
    int32_t captureIndex = 0;
    for (const auto &inst : function.instructions) {
        if (inst.operation == LiftedOperation::SETUPVAL && inst.operands.size() > 1 && inst.operands[1].value.imm.n == index)
            return true;
        if (inst.operation == LiftedOperation::NEWCLOSURE || inst.operation == LiftedOperation::DUPCLOSURE) {
            capturing = ClosureProto(function, inst);
            captureIndex = 0;
        } else if (inst.operation == LiftedOperation::CAPTURE && inst.operands.size() > 1) {
            if (inst.operands[0].value.imm.n == LCT_UPVAL && inst.operands[1].value.reg == index && (!capturing || WritesUpvalue(*capturing, captureIndex, depth + 1)))
                return true;
            ++captureIndex;
        }
    }
    return false;
}

bool CaptureWritten(const LiftedFunction &function, uint8_t reg, const std::function<bool(const LiftedInstruction &)> &counts) {
    const LiftedFunction *capturing = nullptr;
    int32_t captureIndex = 0;
    for (const auto &inst : function.instructions)
        if (inst.operation == LiftedOperation::NEWCLOSURE || inst.operation == LiftedOperation::DUPCLOSURE) {
            capturing = ClosureProto(function, inst);
            captureIndex = 0;
        } else if (inst.operation == LiftedOperation::CAPTURE && inst.operands.size() > 1) {
            if (EffectiveCaptureMode(inst) == LCT_REF && inst.operands[1].value.reg == reg && counts(inst) &&
                (!capturing || WritesUpvalue(*capturing, captureIndex, 0)))
                return true;
            ++captureIndex;
        }
    return false;
}

std::array<uint64_t, 4> ControlFlowAnalyzer::FoldDigest(const LiftedFunction *lifted) const {
    const auto bitsOf = [lifted](const boost::unordered_flat_map<const LiftedFunction *, std::bitset<256>> &map) {
        const auto found = map.find(lifted);
        return std::pair{found != map.end(), found == map.end() ? std::bitset<256>{} : found->second};
    };
    uint64_t first = 1469598103934665603ull, second = 0x9e3779b97f4a7c15ull;
    const auto mix = [&](uint64_t word) {
        first = (first ^ word) * 1099511628211ull;
        second = (second + word + 0x9e3779b97f4a7c15ull) * 0xbf58476d1ce4e5b9ull;
        second ^= second >> 31;
    };
    for (const auto &inst : lifted->instructions) {
        mix(static_cast<uint64_t>(inst.operation) << 32 | inst.operands.size());
        for (const auto &operand : inst.operands) {
            mix(static_cast<uint64_t>(operand.type) << 32 | static_cast<uint32_t>(operand.ssaVersion));
            mix(operand.Payload());
        }
    }
    const auto *deserialized = lifted->lpDeserialized;
    for (const auto &local : deserialized->locvars) {
        mix(std::hash<std::string>{}(local.varname));
        mix(static_cast<uint64_t>(static_cast<uint32_t>(local.startpc)) << 32 | static_cast<uint32_t>(local.endpc));
        mix(local.reg);
    }
    for (const auto line : deserialized->lineinfo)
        mix(line);
    mix(static_cast<uint64_t>(static_cast<uint32_t>(deserialized->abslineinfoOffset)) << 32 | deserialized->linegaplog2);
    mix(deserialized->maxstacksize);
    for (const auto &list : {&lifted->inlineOrigin, &lifted->recoveredCallAt}) {
        mix(list->size());
        for (const auto at : *list)
            mix(static_cast<uint32_t>(at));
    }
    mix(lifted->upvalueCloses.size());
    for (const auto &[at, reg] : lifted->upvalueCloses)
        mix(static_cast<uint64_t>(static_cast<uint32_t>(at)) << 8 | reg);
    for (const auto &[present, bits] : {bitsOf(m_dispatchStates), bitsOf(m_foldedTests)}) {
        mix(present);
        for (uint32_t word = 0; word < 4; ++word)
            mix(((bits >> (word * 64)) & std::bitset<256>(~0ull)).to_ullong());
    }
    mix(m_entryStates.contains(lifted));
    mix(m_oddCounters.contains(lifted));
    mix(m_threadingAllowed | m_deferInlineSelects << 1 | m_flattened << 2 | m_deferredInlineSelect << 3);
    return std::array<uint64_t, 4>{reinterpret_cast<uintptr_t>(lifted), lifted->instructions.size(), first, second};
}

bool ControlFlowAnalyzer::FoldConstantBranches(AnalyzedFunction &func, bool &threaded) {
    auto *lifted = func.lpLiftedFunction;
    if (!lifted || !lifted->lpDeserialized)
        return FoldConstantBranchesOnce(func, threaded);
    const auto before = FoldDigest(lifted);
    if (m_idleFolds.contains(before))
        return false;
    const bool wasThreaded = threaded;
    const bool changed = FoldConstantBranchesOnce(func, threaded);
    if (!changed && threaded == wasThreaded && FoldDigest(lifted) == before)
        m_idleFolds.insert(before);
    return changed;
}

bool ControlFlowAnalyzer::FoldConstantBranchesOnce(AnalyzedFunction &func, bool &threaded) {
    using Value = FoldValue;
    using State = boost::container::flat_map<uint8_t, Value>;
    const auto eraseIf = [](State &state, auto &&pred) {
        auto sequence = state.extract_sequence();
        size_t kept = 0;
        for (size_t at = 0; at < sequence.size(); ++at)
            if (!pred(sequence[at])) {
                if (kept != at)
                    sequence[kept] = std::move(sequence[at]);
                ++kept;
            }
        const size_t erased = sequence.size() - kept;
        sequence.resize(kept);
        state.adopt_sequence(boost::container::ordered_unique_range, std::move(sequence));
        return erased;
    };
    auto &blocks = func.basicBlocks;
    std::deque<FoldTableShape> shapes;
    std::deque<std::vector<FoldValue>> choices;
    const auto newShape = [&shapes](FoldTableShape shape = {}) { return &shapes.emplace_back(std::move(shape)); };
    if (blocks.empty())
        return false;

    // source-level constant tests (`if not true`, `until false`, `true and x`) stay as written. Opaque predicates
    // guarding junk are folded: they enter cycles past their header, or test scratch registers nothing but constant
    // loads, arithmetic among themselves and branches ever touch
    bool irreducible = false;
    std::bitset<256> scratch;
    std::vector<uint8_t> reachable(blocks.size(), 0);
    const auto isBranch = [](LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPXEQK:
            return true;
        default:
            return false;
        }
    };
    // the highest register code other than a would-be predicate names; an open range (a multret list) runs to it
    int32_t highestNamed = -1;
    const auto predicateOp = [&](const LiftedInstruction &instruction) {
        switch (instruction.operation) {
        case LiftedOperation::LOAD:
            return instruction.operands.size() >= 2 && instruction.operands[1].type != LiftedOperandType::Register;
        case LiftedOperation::MOVE:
        case LiftedOperation::NOT:
            return true;
        default:
            return isBranch(instruction.operation) || IsArithmetic(instruction.operation) || IsSelection(instruction.operation);
        }
    };
    // a table nothing is ever put into, and what a predicate asks of it
    const auto asksTable = [](LiftedOperation operation) {
        return operation == LiftedOperation::NEWTABLE || operation == LiftedOperation::LENGTH || operation == LiftedOperation::GETTABLEN;
    };
    for (const auto &instruction : func.lpLiftedFunction->instructions)
        if (!predicateOp(instruction) && !asksTable(instruction.operation) && instruction.operation != LiftedOperation::LOADNJUMP)
            for (const auto &operand : instruction.operands)
                if (operand.type == LiftedOperandType::Register)
                    highestNamed = (std::max)(highestNamed, static_cast<int32_t>(operand.value.reg));
    // every register an instruction may read or write
    const auto touch = [&](const LiftedInstruction &instruction, std::bitset<256> &out) {
        int32_t lowest = 256;
        for (const auto &operand : instruction.operands)
            if (operand.type == LiftedOperandType::Register) {
                out.set(operand.value.reg);
                lowest = (std::min)(lowest, static_cast<int32_t>(operand.value.reg));
            }
        const auto span = [&](int32_t from, int32_t count) {
            for (int32_t reg = (std::max)(from, 0); reg < from + count && reg < 256; ++reg)
                out.set(reg);
        };
        const auto immediate = [&](size_t index) { return index < instruction.operands.size() ? instruction.operands[index].value.imm.n : -1; };
        const int32_t base = lowest;
        switch (instruction.operation) {
        case LiftedOperation::CALL:
        case LiftedOperation::CALLFB:
            // a fixed argument list is read whatever the result count; a multret result still runs open
            if (immediate(1) > 0)
                span(base, immediate(1));
            if (immediate(1) > 0 && immediate(2) > 0) {
                span(base, (std::max)(immediate(1), immediate(2) - 1));
                return;
            }
            break;
        case LiftedOperation::RETURN:
            if (immediate(1) > 0) {
                span(base, immediate(1) - 1);
                return;
            }
            break;
        case LiftedOperation::NAMECALL:
            span(base, 2);
            return;
        case LiftedOperation::CONCAT:
            if (instruction.operands.size() >= 3 && instruction.operands[1].type == LiftedOperandType::Register &&
                instruction.operands[2].type == LiftedOperandType::Register) {
                span(instruction.operands[1].value.reg, instruction.operands[2].value.reg - instruction.operands[1].value.reg + 1);
                return;
            }
            break;
        case LiftedOperation::SETLIST:
            if (immediate(2) > 0 && instruction.operands.size() > 1) {
                span(instruction.operands[1].value.reg, immediate(2) - 1);
                return;
            }
            break;
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
            span(base, 3);
            return;
        case LiftedOperation::FORGLOOP:
            span(base, 3 + static_cast<int32_t>(static_cast<uint32_t>(immediate(2)) & 0xFF));
            return;
        default:
            break;
        }
        switch (instruction.operation) {
        case LiftedOperation::NOP:
        case LiftedOperation::LOAD:
        case LiftedOperation::LOADNJUMP:
        case LiftedOperation::MOVE:
        case LiftedOperation::GETGLOBAL:
        case LiftedOperation::SETGLOBAL:
        case LiftedOperation::GETUPVAL:
        case LiftedOperation::SETUPVAL:
        case LiftedOperation::GETIMPORT:
        case LiftedOperation::GETTABLE:
        case LiftedOperation::SETTABLE:
        case LiftedOperation::GETTABLEKS:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::GETTABLEN:
        case LiftedOperation::SETTABLEN:
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::DUPCLOSURE:
        case LiftedOperation::NEWTABLE:
        case LiftedOperation::DUPTABLE:
        case LiftedOperation::CAPTURE:
        case LiftedOperation::JUMP:
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPXEQK:
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::IDIV:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
        case LiftedOperation::NOT:
        case LiftedOperation::MINUS:
        case LiftedOperation::LENGTH:
        case LiftedOperation::PREPVARARGS:
            return;
        default:
            break;
        }
        for (int32_t reg = lowest; reg <= highestNamed && reg < 256; ++reg)
            out.set(reg);
    };
    std::vector<uint32_t> pending{0};
    reachable[0] = 1;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        for (const uint32_t succ : blocks[id].successors)
            if (succ < blocks.size() && !reachable[succ]) {
                reachable[succ] = 1;
                pending.push_back(succ);
            }
    }
    scratch.set();
    for (uint32_t reg = 0; reg < func.lpLiftedFunction->numparams && reg < 256; ++reg)
        scratch.reset(reg);
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t id = 0; id < blocks.size(); ++id) {
            if (!reachable[id] || !blocks[id].lpHead)
                continue;
            for (const auto *instruction = blocks[id].lpHead; instruction <= blocks[id].lpTail; ++instruction) {
                std::bitset<256> used;
                touch(*instruction, used);
                if ((used & ~scratch).none() && (predicateOp(*instruction) || asksTable(instruction->operation)))
                    continue;
                if ((used & scratch).any()) {
                    scratch &= ~used;
                    changed = true;
                }
            }
        }
    }
    // the constant load a branch's own block last puts into `reg`, as `s <= 4` stages its 4
    const auto blockConstant = [&](const BasicBlock &block, uint8_t reg) -> const LiftedOperand * {
        for (const auto *inst = block.lpTail; inst != block.lpHead;) {
            --inst;
            std::bitset<256> used;
            touch(*inst, used);
            if (!used.test(reg))
                continue;
            const bool load = inst->operation == LiftedOperation::LOAD && inst->operands.size() >= 2 &&
                              inst->operands[0].type == LiftedOperandType::Register && inst->operands[0].value.reg == reg &&
                              inst->operands[1].type != LiftedOperandType::Register;
            return load ? &inst->operands[1] : nullptr;
        }
        return nullptr;
    };
    const auto testsAmong = [&](const BasicBlock &block, const std::bitset<256> &registers) {
        if (block.dwBlockId >= reachable.size() || !reachable[block.dwBlockId])
            return false;
        const auto *branch = block.lpTail;
        if (!branch || branch->operands.empty() || !isBranch(branch->operation))
            return false;
        bool any = false;
        for (const auto &operand : branch->operands)
            if (operand.type == LiftedOperandType::Register) {
                if (registers.test(operand.value.reg))
                    any = true;
                else if (!blockConstant(block, operand.value.reg))
                    return false;
            }
        return any;
    };
    const auto testsScratch = [&](const BasicBlock &block) { return testsAmong(block, scratch); };
    // junk in an arm a predicate never takes may read its scratch: registers only reads disqualify are candidates,
    // settled once the dataflow knows which blocks run
    const auto scratchOver = [&](std::bitset<256> &registers, const auto &counts, bool readsCount) {
        registers.set();
        for (uint32_t reg = 0; reg < func.lpLiftedFunction->numparams && reg < 256; ++reg)
            registers.reset(reg);
        for (bool changed = true; changed;) {
            changed = false;
            for (size_t id = 0; id < blocks.size(); ++id) {
                if (!counts(id) || !blocks[id].lpHead)
                    continue;
                for (const auto *instruction = blocks[id].lpHead; instruction <= blocks[id].lpTail; ++instruction) {
                    std::bitset<256> used;
                    touch(*instruction, used);
                    if ((used & ~registers).none() && (predicateOp(*instruction) || asksTable(instruction->operation)))
                        continue;
                    if (!readsCount && (!ControlFlowAnalyzer::JumpOperand(instruction->operation) || isBranch(instruction->operation)) && instruction->operation != LiftedOperation::CALL &&
                        instruction->operation != LiftedOperation::CALLFB && instruction->operation != LiftedOperation::NAMECALL &&
                        instruction->operation != LiftedOperation::GETVARARGS) {
                        used.reset();
                        for (size_t i = 0; i < instruction->operands.size(); ++i)
                            if (instruction->operands[i].type == LiftedOperandType::Register &&
                                SSABuilder::GetRegisterAccess(*instruction, i) != AccessType::Read)
                                used.set(instruction->operands[i].value.reg);
                    }
                    if ((used & registers).any()) {
                        registers &= ~used;
                        changed = true;
                    }
                }
            }
        }
    };
    std::bitset<256> candidates;
    scratchOver(candidates, [&](size_t id) { return reachable[id] != 0; }, false);
    const auto testsCandidates = [&](const BasicBlock &block) { return testsAmong(block, candidates); };
    const auto *deserialized = func.lpLiftedFunction->lpDeserialized;
    // the constants operands name: an outlined closure being run swaps in its own
    const auto *pool = &deserialized->constants;
    const auto immediate = [&](const LiftedOperand &operand) -> std::optional<Value> {
        const auto &constants = *pool;
        switch (operand.type) {
        case LiftedOperandType::ImmediateNil:
            return Value{Value::Kind::Nil};
        case LiftedOperandType::ImmediateBool:
            return Value{Value::Kind::Bool, operand.value.imm.b};
        case LiftedOperandType::ImmediateInteger:
            return MakeNumber(static_cast<double>(operand.value.imm.n));
        case LiftedOperandType::ImmediateConstant:
            if (operand.value.imm.k >= 0 && static_cast<size_t>(operand.value.imm.k) < constants.size())
            {
                const auto &data = constants[operand.value.imm.k].constantData;
                if (const auto *number = std::get_if<LuauNumber>(&data))
                    return MakeNumber(*number);
                if (const auto *text = std::get_if<LuauString>(&data))
                    return Value{Value::Kind::String, false, 0, text};
                const auto &constant = constants[operand.value.imm.k];
                if (constant.kType == LUA_TBOOLEAN)
                    return Value{Value::Kind::Bool, std::get<LuauBoolean>(data)};
                if (constant.kType == LUA_TNIL && !constant.IsClassShape())
                    return Value{Value::Kind::Nil};
            }
            return std::nullopt;
        default:
            return std::nullopt;
        }
    };
    const auto upvalue = [&frozen = func.lpLiftedFunction->frozenUpvalues](const LiftedOperand &operand) -> std::optional<Value> {
        const int32_t index = operand.value.imm.n;
        if (index < 0 || static_cast<size_t>(index) >= frozen.size() || !frozen[index])
            return std::nullopt;
        if (const auto *flag = std::get_if<bool>(&*frozen[index]))
            return Value{Value::Kind::Bool, *flag};
        if (const auto *number = std::get_if<double>(&*frozen[index]))
            return MakeNumber(*number);
        if (const auto *text = std::get_if<std::string>(&*frozen[index]))
            return Value{Value::Kind::String, false, 0, text};
        return Value{Value::Kind::Nil};
    };
    const auto writtenBy = [](const LiftedInstruction &instruction, boost::container::small_vector<uint8_t, 4> &out) {
        out.clear();
        const auto &ops = instruction.operands;
        const bool multret = ((instruction.operation == LiftedOperation::CALL || instruction.operation == LiftedOperation::CALLFB) && ops.size() > 2 &&
                              ops[2].value.imm.n == 0) ||
                             (instruction.operation == LiftedOperation::GETVARARGS && ops.size() > 1 && ops[1].value.imm.n == 0);
        if (multret && !ops.empty()) {
            for (int reg = ops[0].value.reg; reg < 256; ++reg)
                out.push_back(static_cast<uint8_t>(reg));
            return;
        }
        for (size_t index = 0; index < ops.size(); ++index)
            if (const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
                ops[index].type == LiftedOperandType::Register && (access == AccessType::Write || access == AccessType::ReadWrite))
                out.push_back(ops[index].value.reg);
        for (const int reg : SSABuilder::GetImplicitDefinitions(instruction))
            if (reg >= 0 && reg < 256)
                out.push_back(static_cast<uint8_t>(reg));
    };
    // cells closures share can change behind any call; a register every write gives one value holds it wherever read
    std::bitset<256> cells;
    // every cell a closure can still read, whoever writes it
    const auto captured = SharedCells(func.lpLiftedFunction->instructions);
    std::array<std::optional<Value>, 256> fixed;
    {
        std::array<boost::container::small_vector<const LiftedInstruction *, 2>, 256> writers;
        std::array<FoldTableShape *, 256> tableShapes{};
        boost::container::small_vector<uint8_t, 4> written;
        // a multret call's open SSA range covers guard registers restored after it; only its own results are writes here
        const auto collectWriters = [](const LiftedInstruction &instruction, boost::container::small_vector<uint8_t, 4> &out) {
            out.clear();
            const auto &ops = instruction.operands;
            if (ops.empty())
                return;
            for (size_t index = 0; index < ops.size(); ++index)
                if (const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
                    ops[index].type == LiftedOperandType::Register && (access == AccessType::Write || access == AccessType::ReadWrite))
                    out.push_back(ops[index].value.reg);
            for (const int reg : SSABuilder::GetImplicitDefinitions(instruction))
                if (reg >= 0 && reg < 256)
                    out.push_back(static_cast<uint8_t>(reg));
        };
        const LiftedFunction *capturing = nullptr;
        int32_t captureIndex = 0;
        for (const auto &block : blocks) {
            if (block.dwBlockId >= reachable.size() || !reachable[block.dwBlockId])
                continue;
            for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
                if (inst->operation == LiftedOperation::NEWCLOSURE || inst->operation == LiftedOperation::DUPCLOSURE) {
                    capturing = ClosureProto(*func.lpLiftedFunction, *inst);
                    captureIndex = 0;
                } else if (inst->operation == LiftedOperation::CAPTURE && inst->operands.size() > 1) {
                    // a cell only closures that never store to it read changes only where the function writes it
                    if (EffectiveCaptureMode(*inst) == LCT_REF && (!capturing || WritesUpvalue(*capturing, captureIndex, 0)))
                        cells.set(inst->operands[1].value.reg);
                    ++captureIndex;
                }
                collectWriters(*inst, written);
                for (const uint8_t reg : written)
                    if (writers[reg].empty() || writers[reg].back() != inst)
                        writers[reg].push_back(inst);
            }
        }
        std::bitset<256> tables;
        for (size_t reg = 0; reg < writers.size(); ++reg)
            if (writers[reg].size() == 1 && writers[reg][0]->operation == LiftedOperation::NEWTABLE && writers[reg][0]->operands.size() >= 1 &&
                writers[reg][0]->operands[0].type == LiftedOperandType::Register && writers[reg][0]->operands[0].value.reg == reg) {
                tables.set(reg);
                tableShapes[reg] = newShape();
            }
        // only a fresh table nothing mutates or hands out keeps its known shape
        for (const auto &block : blocks) {
            if (block.dwBlockId >= reachable.size() || !reachable[block.dwBlockId])
                continue;
            for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
                if (inst->operation == LiftedOperation::NEWTABLE && inst->operands.size() >= 1 && inst->operands[0].type == LiftedOperandType::Register &&
                    tables.test(inst->operands[0].value.reg))
                    continue;
                for (size_t index = 0; index < inst->operands.size(); ++index) {
                    const auto &operand = inst->operands[index];
                    if (operand.type != LiftedOperandType::Register || !tables.test(operand.value.reg))
                        continue;
                    const bool safe = (index == 1 && (inst->operation == LiftedOperation::LENGTH || inst->operation == LiftedOperation::GETTABLEN ||
                                                      inst->operation == LiftedOperation::GETTABLE || inst->operation == LiftedOperation::GETTABLEKS)) ||
                                      (isBranch(inst->operation) && inst->operation != LiftedOperation::JUMP) ||
                                      (inst->operation == LiftedOperation::JUMPXEQK && index == 0);
                    if (!safe)
                        tables.reset(operand.value.reg);
                }
            }
        }
        const auto operandValue = [&](const LiftedOperand &operand) -> std::optional<Value> {
            if (operand.type != LiftedOperandType::Register)
                return immediate(operand);
            return fixed[operand.value.reg];
        };
        const auto evaluate = [&](const LiftedInstruction &inst, uint8_t reg) -> std::optional<Value> {
            collectWriters(inst, written);
            if (written.size() != 1 || written[0] != reg)
                return std::nullopt;
            const auto &ops = inst.operands;
            if (ops.empty() || ops[0].type != LiftedOperandType::Register || ops[0].value.reg != reg)
                return std::nullopt;
            const auto arg = [&](size_t index) -> std::optional<Value> {
                return index < ops.size() ? operandValue(ops[index]) : std::nullopt;
            };
            switch (inst.operation) {
            case LiftedOperation::LOAD:
            case LiftedOperation::LOADNJUMP:
            case LiftedOperation::MOVE:
                return arg(1);
            case LiftedOperation::NOT:
                if (const auto source = arg(1))
                    return Value{Value::Kind::Bool, !source->Truthy()};
                return std::nullopt;
            case LiftedOperation::ADD:
            case LiftedOperation::SUB:
            case LiftedOperation::MUL:
            case LiftedOperation::ADDK:
            case LiftedOperation::SUBK:
            case LiftedOperation::MULK: {
                const auto lhs = arg(1), rhs = arg(2);
                if (!lhs || !rhs)
                    return std::nullopt;
                const auto x = NumberSpan(*lhs), y = NumberSpan(*rhs);
                if (!x || !y || !std::ranges::all_of(std::array{x->first, x->second, y->first, y->second}, Fission::IsFiniteDouble))
                    return std::nullopt;
                double low = 0, high = 0;
                switch (inst.operation) {
                case LiftedOperation::ADD:
                case LiftedOperation::ADDK:
                    low = x->first + y->first;
                    high = x->second + y->second;
                    break;
                case LiftedOperation::SUB:
                case LiftedOperation::SUBK:
                    low = x->first - y->second;
                    high = x->second - y->first;
                    break;
                default: {
                    const double values[] = {x->first * y->first, x->first * y->second, x->second * y->first, x->second * y->second};
                    low = *std::min_element(values, values + 4);
                    high = *std::max_element(values, values + 4);
                    break;
                }
                }
                if (!Fission::IsFiniteDouble(low) || !Fission::IsFiniteDouble(high))
                    return std::nullopt;
                if (low == high)
                    return Value{Value::Kind::Number, false, low};
                return Value{Value::Kind::Range, false, low, nullptr, nullptr, high};
            }
            case LiftedOperation::NEWTABLE:
                if (tables.test(reg))
                    return Value{Value::Kind::Table, false, 0, nullptr, tableShapes[reg]};
                return Value{Value::Kind::Object};
            case LiftedOperation::DUPTABLE:
            case LiftedOperation::NEWCLOSURE:
            case LiftedOperation::DUPCLOSURE:
                return Value{Value::Kind::Object};
            case LiftedOperation::AND:
            case LiftedOperation::OR:
            case LiftedOperation::ANDK:
            case LiftedOperation::ORK: {
                const auto left = arg(1);
                if (!left)
                    return std::nullopt;
                return left->Truthy() == (inst.operation == LiftedOperation::OR || inst.operation == LiftedOperation::ORK) ? left : arg(2);
            }
            case LiftedOperation::MINUS:
                if (const auto source = arg(1); source && source->kind == Value::Kind::Number && source->IsFinite())
                    return FoldNegate(*source);
                return std::nullopt;
            case LiftedOperation::LENGTH:
                if (const auto source = arg(1)) {
                    if (source->kind == Value::Kind::Table && source->table)
                        return Value{Value::Kind::Number, false, static_cast<double>(source->table->array.size())};
                    if (source->kind == Value::Kind::String && source->text)
                        return Value{Value::Kind::Number, false, static_cast<double>(source->text->size())};
                }
                return std::nullopt;
            case LiftedOperation::GETTABLEN:
                if (const auto source = arg(1); source && source->kind == Value::Kind::Table && source->table && ops.size() >= 3 &&
                                                 ops[2].type != LiftedOperandType::Register) {
                    const auto index = static_cast<size_t>(ops[2].value.imm.n);
                    if (ops[2].value.imm.n < 0)
                        return std::nullopt;
                    return index < source->table->array.size() ? source->table->array[index] : Value{Value::Kind::Nil};
                }
                return std::nullopt;
            default:
                if (const auto lhs = arg(1), rhs = arg(2); lhs && rhs && IsArithmetic(inst.operation))
                    if (const auto result = FoldArithmetic(inst.operation, *lhs, *rhs); result && result->IsFinite())
                        return result;
                return std::nullopt;
            }
        };
        for (int iteration = 0; iteration < 64; ++iteration) {
            bool changed = false;
            for (size_t reg = 0; reg < fixed.size(); ++reg) {
                if (writers[reg].empty() || reg < deserialized->numparams || cells.test(reg))
                    continue;
                std::optional<Value> joined;
                bool known = true;
                for (const auto *writer : writers[reg]) {
                    const auto value = evaluate(*writer, static_cast<uint8_t>(reg));
                    if (!value) {
                        known = false;
                        break;
                    }
                    if (!joined)
                        joined = *value;
                    else if (
                        auto next = joined->kind == Value::Kind::Table && value->kind == Value::Kind::Table && joined->table != value->table
                                        ? std::optional{Value{Value::Kind::Object}}
                                        : JoinValues(*joined, *value, choices)
                    )
                        joined = std::move(*next);
                    else {
                        known = false;
                        break;
                    }
                }
                if (!known)
                    joined.reset();
                if (joined.has_value() != fixed[reg].has_value() || (joined && !SameValue(*joined, *fixed[reg]))) {
                    fixed[reg] = std::move(joined);
                    changed = true;
                }
            }
            if (!changed)
                break;
        }
    }
    const auto *fixedOf = &fixed;
    // a comparand its block computes from constants, `57475 - value` over a register fixed to one constant
    const std::function<std::optional<Value>(const BasicBlock &, const LiftedInstruction *, uint8_t, int)> computed =
        [&](const BasicBlock &block, const LiftedInstruction *before, uint8_t reg, int depth) -> std::optional<Value> {
        boost::container::small_vector<uint8_t, 4> written;
        for (const auto *inst = before; depth < 4 && inst != block.lpHead;) {
            --inst;
            writtenBy(*inst, written);
            if (std::ranges::find(written, reg) == written.end())
                continue;
            const auto &ops = inst->operands;
            if (ops.empty() || ops[0].type != LiftedOperandType::Register || ops[0].value.reg != reg || written.size() != 1)
                return std::nullopt;
            const auto operand = [&](size_t index) -> std::optional<Value> {
                if (index >= ops.size())
                    return std::nullopt;
                return ops[index].type == LiftedOperandType::Register ? computed(block, inst, ops[index].value.reg, depth + 1) : immediate(ops[index]);
            };
            switch (inst->operation) {
            case LiftedOperation::LOAD:
            case LiftedOperation::MOVE:
                return operand(1);
            case LiftedOperation::GETUPVAL:
                return ops.size() > 1 ? upvalue(ops[1]) : std::nullopt;
            case LiftedOperation::ADD:
            case LiftedOperation::SUB:
            case LiftedOperation::MUL:
            case LiftedOperation::ADDK:
            case LiftedOperation::SUBK:
            case LiftedOperation::MULK:
            case LiftedOperation::SUBRK: {
                const auto lhs = operand(1), rhs = operand(2);
                if (!lhs || !rhs)
                    return std::nullopt;
                const auto result = FoldArithmetic(inst->operation, *lhs, *rhs);
                if (!result || !result->IsFinite())
                    return std::nullopt;
                return *result;
            }
            default:
                return std::nullopt;
            }
        }
        return depth < 4 ? fixed[reg] : std::nullopt;
    };
    // a dispatcher's state register is tested for equality against three or more distinct constants
    std::vector<std::vector<Value>> comparands(256);
    std::bitset<256> stateRegisters;
    // a register the testing block itself computes holds a fresh value, not a state carried in from elsewhere
    const auto computedIn = [&](const BasicBlock &block, uint8_t reg) {
        for (const auto *inst = block.lpHead; inst && inst < block.lpTail; ++inst) {
            if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || inst->operands[0].value.reg != reg)
                continue;
            switch (inst->operation) {
            case LiftedOperation::SETGLOBAL:
            case LiftedOperation::SETTABLE:
            case LiftedOperation::SETTABLEKS:
            case LiftedOperation::SETTABLEN:
            case LiftedOperation::SETUPVAL:
            case LiftedOperation::SETLIST:
            case LiftedOperation::CAPTURE:
            case LiftedOperation::RETURN:
                continue;
            default:
                return true;
            }
        }
        return false;
    };
    const auto note = [&](const BasicBlock &block, const LiftedOperand &operand, const std::optional<Value> &value) {
        if (operand.type != LiftedOperandType::Register || !value || stateRegisters.test(operand.value.reg) || computedIn(block, operand.value.reg))
            return;
        auto &seen = comparands[operand.value.reg];
        if (std::ranges::find(seen, *value) == seen.end())
            seen.push_back(*value);
        if (seen.size() >= 3)
            stateRegisters.set(operand.value.reg);
    };
    for (const auto &block : blocks) {
        if (!reachable[block.dwBlockId] || !block.lpTail || block.lpTail->operands.size() < 3)
            continue;
        const auto operation = block.lpTail->operation;
        if (operation != LiftedOperation::JUMPXEQK && operation != LiftedOperation::JUMPIFEQ && operation != LiftedOperation::JUMPIFNOTEQ)
            continue;
        const auto &ops = block.lpTail->operands;
        if (operation == LiftedOperation::JUMPXEQK) {
            note(block, ops[0], immediate(ops[2]));
            continue;
        }
        const auto other = [&](const LiftedOperand &operand) -> std::optional<Value> {
            if (operand.type != LiftedOperandType::Register)
                return immediate(operand);
            const auto *constant = blockConstant(block, operand.value.reg);
            return constant ? immediate(*constant) : computed(block, block.lpTail, operand.value.reg, 0);
        };
        note(block, ops[0], other(ops[2]));
        note(block, ops[2], other(ops[0]));
    }

    // a test of values its own block loads or computes, inside a dispatcher: opaque predicates over junk locals
    // (`local t = 1 t = t if t > 0`) and fresh tables (`if #{35, 37, 43} ~= 3`)
    // Outside one, the compiler folds a comparison of constant arithmetic away (and O0 keeps such sums in debug locals),
    // so a test of arithmetic its block computes from literals alone is junk
    const auto testsArithmetic = [&](const BasicBlock &block) {
        if (block.dwBlockId >= reachable.size() || !reachable[block.dwBlockId] || !block.lpTail || !isBranch(block.lpTail->operation))
            return false;
        bool computed = false;
        // std::function: Linux clang 18 crashes in codegen on capturing deducing-this lambdas
        const std::function<bool(const LiftedInstruction *, uint8_t, int)> literal = [&](const LiftedInstruction *before, uint8_t reg, int depth) -> bool {
            for (const auto *inst = before; depth < 8 && inst != block.lpHead;) {
                --inst;
                std::bitset<256> used;
                touch(*inst, used);
                if (!used.test(reg))
                    continue;
                if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || inst->operands[0].value.reg != reg)
                    return false;
                switch (inst->operation) {
                case LiftedOperation::LOAD:
                    return inst->operands.size() >= 2 && inst->operands[1].type != LiftedOperandType::Register;
                case LiftedOperation::ADD:
                case LiftedOperation::SUB:
                case LiftedOperation::MUL:
                case LiftedOperation::ADDK:
                case LiftedOperation::SUBK:
                case LiftedOperation::MULK:
                    for (size_t index = 1; index < inst->operands.size(); ++index)
                        if (inst->operands[index].type == LiftedOperandType::Register && !literal(inst, inst->operands[index].value.reg, depth + 1))
                            return false;
                    computed = true;
                    return true;
                default:
                    return false;
                }
            }
            return false;
        };
        const auto pc = static_cast<int>(block.lpTail - func.lpLiftedFunction->instructions.data());
        bool any = false;
        for (const auto &operand : block.lpTail->operands)
            if (operand.type == LiftedOperandType::Register) {
                if (!literal(block.lpTail, operand.value.reg, 0) || std::ranges::any_of(func.lpLiftedFunction->lpDeserialized->locvars, [&](const LuauLocalVar &local) {
                        return local.reg == operand.value.reg && local.startpc <= pc && pc < local.endpc;
                    }))
                    return false;
                any = true;
            }
        return any && computed;
    };
    std::bitset<256> fixedRegisters;
    for (size_t reg = 0; reg < fixed.size(); ++reg)
        if (fixed[reg] && !fixed[reg]->Lossy())
            fixedRegisters.set(reg);
    const auto testsFixed = [&](const BasicBlock &block) { return testsAmong(block, fixedRegisters); };
    const auto testsConstants = [&](const BasicBlock &block) {
        if (stateRegisters.none())
            return testsArithmetic(block);
        if (block.dwBlockId >= reachable.size() || !reachable[block.dwBlockId] || !block.lpTail || !isBranch(block.lpTail->operation))
            return false;
        // the block derives the value from a table it reads (`#t`, `t.k`, `t[1]`), possibly through arithmetic on constants
        const auto tableDerived = [&](this const auto &self, const LiftedInstruction *before, uint8_t reg, int depth) -> bool {
            for (const auto *inst = before; depth < 8 && inst != block.lpHead;) {
                --inst;
                if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || inst->operands[0].value.reg != reg)
                    continue;
                switch (inst->operation) {
                case LiftedOperation::LENGTH:
                case LiftedOperation::GETTABLEN:
                case LiftedOperation::GETTABLEKS:
                    return true;
                case LiftedOperation::LOAD:
                    return inst->operands.size() >= 2 && inst->operands[1].type != LiftedOperandType::Register;
                case LiftedOperation::ADD:
                case LiftedOperation::SUB:
                case LiftedOperation::MUL:
                case LiftedOperation::ADDK:
                case LiftedOperation::SUBK:
                case LiftedOperation::MULK: {
                    bool derived = false;
                    for (size_t index = 1; index < inst->operands.size(); ++index)
                        if (inst->operands[index].type == LiftedOperandType::Register) {
                            if (!self(inst, inst->operands[index].value.reg, depth + 1))
                                return false;
                            derived = true;
                        }
                    return derived;
                }
                default:
                    return false;
                }
            }
            return false;
        };
        bool any = false;
        for (const auto &operand : block.lpTail->operands)
            if (operand.type == LiftedOperandType::Register) {
                if (!blockConstant(block, operand.value.reg) && !tableDerived(block.lpTail, operand.value.reg, 0))
                    return false;
                any = true;
            }
        return any;
    };
    const auto testsOwnLiteral = [](const BasicBlock &block) {
        const auto *branch = block.lpTail;
        return branch && (branch->operation == LiftedOperation::JUMPIF || branch->operation == LiftedOperation::JUMPIFNOT) && branch != block.lpHead &&
               branch[-1].operation == LiftedOperation::LOAD && branch[-1].operands[0].value.reg == branch->operands[0].value.reg;
    };
    {
        const auto dominators = ImmediateDominators(func);
        const DominatorIntervals intervals(dominators);
        const auto dominates = [&](int32_t ancestor, int32_t block) { return intervals.Dominates(ancestor, block); };
        irreducible = m_settling || Irreducible(blocks, dominates) || m_oddCounters.contains(func.lpLiftedFunction);
        if (!irreducible && stateRegisters.none() && std::ranges::none_of(blocks, testsCandidates) && std::ranges::none_of(blocks, testsArithmetic) &&
            std::ranges::none_of(blocks, testsOwnLiteral))
            return false;
    }

    const auto loose = [&](const State &state, const LiftedOperand &operand) -> std::optional<Value> {
        if (operand.type != LiftedOperandType::Register)
            return immediate(operand);
        if (const auto it = state.find(operand.value.reg); it != state.end())
            return it->second;
        return (*fixedOf)[operand.value.reg];
    };
    const auto read = [&](const State &state, const LiftedOperand &operand) -> std::optional<Value> {
        auto value = loose(state, operand);
        return value && value->Lossy() ? std::nullopt : value;
    };
    // what a register still holds where paths holding `a` and `b` meet
    const auto join = [&choices](const Value &a, const Value &b) { return JoinValues(a, b, choices); };

    const auto madeOnce = [&](const LiftedInstruction *made) {
        const auto &entry = blocks.front();
        return entry.predecessors.empty() && entry.lpHead && entry.lpHead <= made && made <= entry.lpTail;
    };
    const auto tableOf = [](const State &state, const LiftedOperand &operand) -> const Value * {
        if (operand.type != LiftedOperandType::Register)
            return nullptr;
        const auto it = state.find(operand.value.reg);
        return it != state.end() && it->second.kind == Value::Kind::Table ? &it->second : nullptr;
    };
    // a value a fresh table can hold while staying fully known: no nil hole, no table that would share it
    const auto storable = [](const std::optional<Value> &value) { return value && value->kind != Value::Kind::Nil && value->kind != Value::Kind::Table && !value->Lossy(); };
    // strings and integers below 1e14 join the way the VM formats them, with no metamethod to run
    std::deque<std::string> concatenated;
    const auto concatenation = [](const LiftedInstruction &instruction, const State &state) -> std::optional<std::string> {
        const auto &ops = instruction.operands;
        if (ops.size() < 3 || ops[1].type != LiftedOperandType::Register || ops[2].type != LiftedOperandType::Register ||
            ops[1].value.reg > ops[2].value.reg)
            return std::nullopt;
        std::string text;
        for (uint32_t reg = ops[1].value.reg; reg <= ops[2].value.reg; ++reg) {
            const auto found = state.find(static_cast<uint8_t>(reg));
            if (found == state.end())
                return std::nullopt;
            const auto &value = found->second;
            if (value.kind == Value::Kind::String && value.text)
                text += *value.text;
            else if (value.kind == Value::Kind::Number && value.IsFinite() && std::abs(value.number) < 1e14 && value.number == std::trunc(value.number) &&
                     !(value.number == 0 && (value.eitherZero || std::signbit(value.number))))
                text += std::to_string(static_cast<int64_t>(value.number));
            else
                return std::nullopt;
        }
        return text;
    };
    // `(function(...) <pure code> return x end)()` (an outlined expression) runs nothing but its own arithmetic and tests,
    // so its single result follows from what it captures
    // the closure, its captures and the call of `(function(...) ... end)()` whose one result lands in the closure's register
    const auto outlinedCall = [&](const LiftedInstruction *at) -> const LiftedInstruction * {
        const auto &code = func.lpLiftedFunction->instructions;
        const auto *end = code.data() + code.size();
        if ((at->operation == LiftedOperation::CALL || at->operation == LiftedOperation::CALLFB) && at > code.data())
            --at;
        while (at->operation == LiftedOperation::CAPTURE && at > code.data())
            --at;
        if (at->operation != LiftedOperation::NEWCLOSURE || at->operands.empty())
            return nullptr;
        const auto *call = at + 1;
        while (call < end && call->operation == LiftedOperation::CAPTURE)
            ++call;
        if (call == end || (call->operation != LiftedOperation::CALL && call->operation != LiftedOperation::CALLFB) || call->operands.size() < 3 ||
            call->operands[0].type != LiftedOperandType::Register || call->operands[0].value.reg != at->operands[0].value.reg ||
            call->operands[1].value.imm.n != 1 || call->operands[2].value.imm.n != 2)
            return nullptr;
        return call;
    };
    // an outlined expression runs only its own arithmetic, junk and tests, so its result follows from what it captures
    std::function<std::optional<Value>(const LiftedInstruction *, const State &)> callClosure;
    // an operand of unknown type can run a metamethod, which reaches the cells closures share
    const auto dropCells = [&](const LiftedInstruction &instruction, State &state) {
        if (cells.none() || state.empty())
            return;
        size_t first = 0, last = instruction.operands.size();
        switch (instruction.operation) {
        case LiftedOperation::GETTABLE:
        case LiftedOperation::GETTABLEKS:
        case LiftedOperation::GETTABLEN:
        case LiftedOperation::SETTABLE:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETTABLEN:
            if (last > 1 && tableOf(state, instruction.operands[1]))
                return;
            break;
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::IDIV:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
        case LiftedOperation::MINUS:
        case LiftedOperation::LENGTH:
        case LiftedOperation::CONCAT:
        case LiftedOperation::CONDVALUE:
            first = 1;
            [[fallthrough]];
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFNOTLE: {
            bool primitive = instruction.operation != LiftedOperation::CONCAT;
            for (size_t index = first; index < last && primitive; ++index)
                if (instruction.operands[index].type == LiftedOperandType::Register) {
                    const auto value = state.find(instruction.operands[index].value.reg);
                    primitive =
                        value != state.end() && value->second.kind != Value::Kind::Truthy && std::ranges::none_of(ChoicesOf(value->second), &Value::Refers);
                }
            if (primitive)
                return;
            break;
        }
        default:
            return;
        }
        eraseIf(state, [&](const auto &entry) { return cells.test(entry.first); });
    };
    // the tables `value` may be can be reached from elsewhere from now on, and get a metatable there
    const auto release = [&](const Value &value, State &state) {
        boost::container::small_vector<const LiftedInstruction *, 4> sites;
        for (const auto &choice : ChoicesOf(value))
            if (choice.site)
                sites.push_back(choice.site);
        if (sites.empty())
            return;
        const auto among = [&](const Value &held) { return held.kind == Value::Kind::Object && held.site && std::ranges::contains(sites, held.site); };
        for (auto &[reg, held] : state) {
            if (among(held))
                held = Value{Value::Kind::Object};
            if (held.kind != Value::Kind::OneOf || std::ranges::none_of(*held.choices, among))
                continue;
            std::optional<Value> met;
            for (const auto &choice : std::vector(*held.choices))
                met = met             ? *JoinValues(*met, among(choice) ? Value{Value::Kind::Object} : choice, choices)
                      : among(choice) ? Value{Value::Kind::Object}
                                      : choice;
            held = *met;
        }
    };
    const auto step = [&](const LiftedInstruction &instruction, State &state) {
        const auto *inst = &instruction;
        const auto &ops = inst->operands;
        const auto operation = inst->operation;
        dropCells(instruction, state);
        // a fresh table read anywhere but as the subject of its own length, index or store can be reached from elsewhere
        const bool copies = operation == LiftedOperation::MOVE || IsSelection(operation);
        for (size_t index = 0; index < ops.size(); ++index) {
            if (ops[index].type != LiftedOperandType::Register || SSABuilder::GetRegisterAccess(instruction, index) == AccessType::Write)
                continue;
            const auto held = state.find(ops[index].value.reg);
            if (held == state.end())
                continue;
            const bool subject =
                (index == 1 && (operation == LiftedOperation::NOT || operation == LiftedOperation::LENGTH || operation == LiftedOperation::GETTABLEN ||
                                operation == LiftedOperation::GETTABLE || operation == LiftedOperation::GETTABLEKS || operation == LiftedOperation::SETTABLEN ||
                                operation == LiftedOperation::SETTABLEKS)) ||
                (index == 0 && operation == LiftedOperation::SETLIST) ||
                (operation == LiftedOperation::MOVE && ops.size() >= 2 && ops[0].value.reg == ops[1].value.reg);
            if (subject)
                continue;
            if (held->second.kind == Value::Kind::Table)
                held->second = Shared(held->second);
            if (!copies)
                release(Value{held->second}, state);
        }
        switch (operation) {
        case LiftedOperation::SETLIST:
        case LiftedOperation::CONCAT:
        case LiftedOperation::CALL:
        case LiftedOperation::CALLFB:
        case LiftedOperation::NAMECALL:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORGLOOP: {
            // these reach registers above the ones they name
            boost::container::small_vector<Value, 8> reached;
            uint32_t first = 256;
            for (size_t index = operation == LiftedOperation::SETLIST || operation == LiftedOperation::CONCAT ? 1 : 0; index < ops.size(); ++index)
                if (ops[index].type == LiftedOperandType::Register)
                    first = (std::min)(first, static_cast<uint32_t>(ops[index].value.reg));
            for (const auto &[reg, held] : state)
                if (reg >= first && (held.kind == Value::Kind::Object || held.kind == Value::Kind::OneOf))
                    reached.push_back(held);
            for (const auto &held : reached)
                release(held, state);
            break;
        }
        default:
            break;
        }
        const auto reshape = [&](uint8_t reg, auto &&edit) {
            auto *shape = newShape(*state[reg].table);
            if (edit(*shape))
                state[reg].table = shape;
            else
                state[reg] = Value{Value::Kind::Object};
        };
        switch (operation) {
        case LiftedOperation::SETLIST:
            if (ops.size() >= 4) {
                const auto count = ops[2].value.imm.n - 1;
                // a table stored as an element is reachable through the list from now on
                for (int32_t offset = 0; offset < count && ops[1].value.reg + offset <= 0xFF; ++offset)
                    if (const auto source = state.find(static_cast<uint8_t>(ops[1].value.reg + offset));
                        source != state.end() && source->second.kind == Value::Kind::Table && source->first != ops[0].value.reg)
                        source->second = Value{Value::Kind::Object};
                if (!tableOf(state, ops[0]))
                    return;
                reshape(ops[0].value.reg, [&](FoldTableShape &shape) {
                    if (count < 0 || ops[3].value.imm.n != static_cast<int32_t>(shape.array.size()) + 1)
                        return false;
                    for (int32_t offset = 0; offset < count; ++offset) {
                        const auto source = state.find(static_cast<uint8_t>(ops[1].value.reg + offset));
                        if (ops[1].value.reg + offset > 0xFF || source == state.end() || !storable(source->second))
                            return false;
                        shape.array.push_back(source->second);
                    }
                    return true;
                });
            }
            return;
        case LiftedOperation::SETTABLEN:
            if (ops.size() >= 3 && tableOf(state, ops[1])) {
                const auto value = read(state, ops[0]);
                reshape(ops[1].value.reg, [&](FoldTableShape &shape) {
                    const auto index = static_cast<size_t>(ops[2].value.imm.n);
                    if (!storable(value) || index > shape.array.size())
                        return false;
                    if (index == shape.array.size())
                        shape.array.push_back(*value);
                    else
                        shape.array[index] = *value;
                    return true;
                });
            }
            return;
        case LiftedOperation::SETTABLEKS:
            if (ops.size() >= 3 && tableOf(state, ops[1])) {
                const auto value = read(state, ops[0]);
                const auto key = immediate(ops[2]);
                reshape(ops[1].value.reg, [&](FoldTableShape &shape) {
                    if (!value || value->kind == Value::Kind::Table || !key || key->kind != Value::Kind::String)
                        return false;
                    const auto at = std::ranges::lower_bound(shape.fields, *key->text, {}, &std::pair<std::string, FoldValue>::first);
                    const bool present = at != shape.fields.end() && at->first == *key->text;
                    if (value->kind == Value::Kind::Nil) {
                        if (present)
                            shape.fields.erase(at);
                    } else if (present)
                        at->second = *value;
                    else
                        shape.fields.emplace(at, *key->text, *value);
                    return true;
                });
            }
            return;
        case LiftedOperation::SETTABLE:
            if (ops.size() >= 2 && tableOf(state, ops[1]))
                state[ops[1].value.reg] = Value{Value::Kind::Object};
            return;
        default:
            break;
        }
        std::optional<Value> result;
        switch (operation) {
        case LiftedOperation::NOP:
        case LiftedOperation::JUMP:
        case LiftedOperation::RETURN:
        case LiftedOperation::SETGLOBAL:
        case LiftedOperation::SETUPVAL:
        case LiftedOperation::CAPTURE:
        case LiftedOperation::PREPVARARGS:
            return;
        case LiftedOperation::LOAD:
        case LiftedOperation::LOADNJUMP:
        case LiftedOperation::MOVE:
            if (ops.size() >= 2)
                result = loose(state, ops[1]);
            break;
        case LiftedOperation::NOT:
            if (ops.size() >= 2)
                if (const auto value = loose(state, ops[1]))
                    result = Value{Value::Kind::Bool, !value->Truthy()};
            break;
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIV:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
            if (ops.size() >= 3) {
                const auto lhs = read(state, ops[1]), rhs = read(state, ops[2]);
                if (lhs && rhs)
                    result = FoldArithmetic(operation, *lhs, *rhs);
            }
            break;
        case LiftedOperation::MINUS:
            if (const auto value = ops.size() >= 2 ? read(state, ops[1]) : std::nullopt; value && value->kind == Value::Kind::Number)
                result = FoldNegate(*value);
            break;
        case LiftedOperation::NEWTABLE:
            result = Value{Value::Kind::Table, madeOnce(inst), 0, nullptr, newShape()};
            result->site = inst;
            break;
        case LiftedOperation::DUPTABLE: {
            // the template's keys start nil unless the constant carries their values
            const auto k = ops.size() >= 2 && ops[1].type == LiftedOperandType::ImmediateConstant ? ops[1].value.imm.k : -1;
            const auto *layout = k >= 0 && static_cast<size_t>(k) < pool->size() ? std::get_if<LuauTable>(&(*pool)[k].constantData) : nullptr;
            if (!layout)
                break;
            auto *shape = newShape();
            bool known = true;
            for (size_t i = 0; i < layout->valueConstantIndices.size() && known; ++i) {
                const int32_t valueIndex = layout->valueConstantIndices[i];
                if (valueIndex < 0)
                    continue;
                LiftedOperand constant{LiftedOperandType::ImmediateConstant, {}};
                constant.value.imm.k = valueIndex;
                const auto value = immediate(constant);
                known = value && i < layout->keys.size() && (i >= layout->nonStringKeyConstants.size() || layout->nonStringKeyConstants[i] < 0);
                if (known)
                    shape->fields.emplace_back(layout->keys[i], *value);
            }
            if (!known)
                break;
            std::ranges::sort(shape->fields, {}, &std::pair<std::string, FoldValue>::first);
            result = Value{Value::Kind::Table, madeOnce(inst), 0, nullptr, shape};
            result->site = inst;
            break;
        }
        case LiftedOperation::LENGTH:
            if (const auto *table = ops.size() >= 2 ? tableOf(state, ops[1]) : nullptr)
                result = Value{Value::Kind::Number, false, static_cast<double>(table->table->array.size())};
            else if (const auto value = ops.size() >= 2 ? read(state, ops[1]) : std::nullopt; value && value->kind == Value::Kind::String)
                result = Value{Value::Kind::Number, false, static_cast<double>(value->text->size())};
            break;
        case LiftedOperation::GETTABLEN:
            if (const auto *table = ops.size() >= 3 ? tableOf(state, ops[1]) : nullptr) {
                const auto index = static_cast<size_t>(ops[2].value.imm.n);
                result = index < table->table->array.size() ? table->table->array[index] : Value{Value::Kind::Nil};
            }
            break;
        case LiftedOperation::GETTABLE:
            if (const auto *table = ops.size() >= 3 ? tableOf(state, ops[1]) : nullptr)
                if (const auto key = read(state, ops[2]); key && key->kind == Value::Kind::Number && key->number >= 1 &&
                                                          key->number <= static_cast<double>(table->table->array.size()) && key->number == std::floor(key->number))
                    result = table->table->array[static_cast<size_t>(key->number) - 1];
            break;
        case LiftedOperation::GETTABLEKS:
            if (const auto *table = ops.size() >= 3 ? tableOf(state, ops[1]) : nullptr)
                if (const auto key = immediate(ops[2]); key && key->kind == Value::Kind::String) {
                    const auto &fields = table->table->fields;
                    const auto at = std::ranges::lower_bound(fields, *key->text, {}, &std::pair<std::string, FoldValue>::first);
                    result = at != fields.end() && at->first == *key->text ? at->second : Value{Value::Kind::Nil};
                }
            break;
        case LiftedOperation::GETUPVAL:
            if (ops.size() > 1)
                result = upvalue(ops[1]);
            break;
        case LiftedOperation::GETGLOBAL:
        case LiftedOperation::GETIMPORT:
            break;
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::DUPCLOSURE:
            result = Value{Value::Kind::Object};
            break;
        case LiftedOperation::CONCAT:
            if (auto text = concatenation(instruction, state))
                result = Value{Value::Kind::String, false, 0, &concatenated.emplace_back(std::move(*text))};
            break;
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
            if (const auto lhs = ops.size() >= 3 ? loose(state, ops[1]) : std::nullopt) {
                const bool keep = lhs->Truthy() == (operation == LiftedOperation::OR || operation == LiftedOperation::ORK);
                result = keep ? lhs : loose(state, ops[2]);
            }
            break;
        case LiftedOperation::FASTCALL:
        case LiftedOperation::FASTCALL1:
        case LiftedOperation::FASTCALL2:
        case LiftedOperation::FASTCALL2K:
        case LiftedOperation::FASTCALL3: {
            // a fast path skips to past its call, so it is the call's own effect when what it skips only feeds the call
            const auto &code = func.lpLiftedFunction->instructions;
            const auto *end = code.data() + code.size();
            const auto *call = inst + 1;
            while (call < end && call->operation != LiftedOperation::CALL && call->operation != LiftedOperation::CALLFB &&
                   (call->operation == LiftedOperation::NOP || ((call->operation == LiftedOperation::LOAD || call->operation == LiftedOperation::MOVE ||
                                                                call->operation == LiftedOperation::GETIMPORT || call->operation == LiftedOperation::GETGLOBAL ||
                                                                call->operation == LiftedOperation::GETUPVAL || call->operation == LiftedOperation::GETVARARGS) &&
                                                               !call->operands.empty() && call->operands[0].type == LiftedOperandType::Register)))
                ++call;
            if (call == end || (call->operation != LiftedOperation::CALL && call->operation != LiftedOperation::CALLFB) || call->operands.empty() ||
                call->operands[0].type != LiftedOperandType::Register)
                state.clear();
            else
                for (const auto *fed = inst + 1; fed < call; ++fed)
                    if (fed->operation != LiftedOperation::NOP && fed->operands[0].value.reg < call->operands[0].value.reg) {
                        state.clear();
                        break;
                    }
            return;
        }
        case LiftedOperation::GETVARARGS:
            if (ops.size() >= 2 && ops[0].type == LiftedOperandType::Register) {
                const int32_t base = ops[0].value.reg, count = ops[1].value.imm.n;
                eraseIf(state, [&](const auto &entry) { return entry.first >= base && (count == 0 || entry.first < base + count - 1); });
                return;
            }
            state.clear();
            return;
        case LiftedOperation::CALL:
        case LiftedOperation::CALLFB:
        case LiftedOperation::NAMECALL:
            // a callee reaches its own frame and the cells closures share; tracked tables never escaped to it
            if (!ops.empty() && ops[0].type == LiftedOperandType::Register) {
                const uint8_t base = ops[0].value.reg;
                const auto outlined = operation == LiftedOperation::NAMECALL ? std::nullopt : callClosure(inst, state);
                eraseIf(state, [&](const auto &entry) { return entry.first >= base || (!outlined && cells.test(entry.first)); });
                if (outlined)
                    state[base] = *outlined;
                return;
            }
            state.clear();
            return;
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
            // a numeric loop touches only its limit, step and index
            if (!ops.empty() && ops[0].type == LiftedOperandType::Register) {
                const uint8_t base = ops[0].value.reg;
                eraseIf(state, [&](const auto &entry) { return entry.first >= base && entry.first <= base + 2; });
                return;
            }
            state.clear();
            return;
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORGLOOP:
            // the iteration calls its generator or __iter, which reach only the loop's own registers and the cells
            if (!ops.empty() && ops[0].type == LiftedOperandType::Register) {
                const uint8_t base = ops[0].value.reg;
                eraseIf(state, [&](const auto &entry) { return entry.first >= base || cells.test(entry.first); });
                return;
            }
            state.clear();
            return;
        case LiftedOperation::CONDVALUE:
            break;
        default:
            // calls can reach captured registers through upvalues, and multi-register writes are not tracked
            state.clear();
            return;
        }
        if (ops.empty() || ops[0].type != LiftedOperandType::Register)
            return;
        if (result)
            state[ops[0].value.reg] = *result;
        else
            state.erase(ops[0].value.reg);
    };
    const auto transfer = [&](const BasicBlock &block, State state) {
        for (auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
            if (inst == block.lpTail && isBranch(inst->operation)) {
                dropCells(*inst, state);
                break;
            }
            step(*inst, state);
        }
        return state;
    };
    const auto decide = [&](const BasicBlock &block, const State &state, bool strings = false) -> std::optional<bool> {
        const auto *branch = block.lpTail;
        if (!branch || !isBranch(branch->operation))
            return std::nullopt;
        const auto &ops = branch->operands;
        if (branch->operation == LiftedOperation::JUMPIF || branch->operation == LiftedOperation::JUMPIFNOT) {
            const auto value = ops.empty() ? std::nullopt : loose(state, ops[0]);
            return value ? std::optional{value->Truthy() == (branch->operation == LiftedOperation::JUMPIF)} : std::nullopt;
        }
        if (branch->operation == LiftedOperation::JUMPXEQK) {
            if (ops.size() < 4 || ops[3].type != LiftedOperandType::ImmediateBool)
                return std::nullopt;
            const auto lhs = loose(state, ops[0]), rhs = immediate(ops[2]);
            const auto equal = lhs && rhs ? KnownEqual(*lhs, *rhs) : std::nullopt;
            return equal ? std::optional{*equal != ops[3].value.imm.b} : std::nullopt;
        }
        if (ops.size() < 3)
            return std::nullopt;
        const auto lhs = loose(state, ops[0]), rhs = loose(state, ops[2]);
        if (!lhs || !rhs)
            return std::nullopt;
        if (branch->operation == LiftedOperation::JUMPIFEQ || branch->operation == LiftedOperation::JUMPIFNOTEQ) {
            // a known table was never copied or passed on, so two registers hold two tables, neither with a metatable
            const auto equal =
                lhs->kind == Value::Kind::Table && rhs->kind == Value::Kind::Table ? ops[0].value.reg == ops[2].value.reg : KnownEqual(*lhs, *rhs);
            return equal ? std::optional{*equal == (branch->operation == LiftedOperation::JUMPIFEQ)} : std::nullopt;
        }
        const bool strict = branch->operation == LiftedOperation::JUMPIFLT || branch->operation == LiftedOperation::JUMPIFNOTLT;
        const bool holds = branch->operation == LiftedOperation::JUMPIFLT || branch->operation == LiftedOperation::JUMPIFLE;
        // Luau compares strings bytewise, as std::string::compare does
        if (strings && lhs->kind == Value::Kind::String && rhs->kind == Value::Kind::String) {
            const int order = lhs->text->compare(*rhs->text);
            return (strict ? order < 0 : order <= 0) == holds;
        }
        const auto ordered = KnownOrdered(*lhs, *rhs, !strict);
        return ordered ? std::optional{*ordered == holds} : std::nullopt;
    };

    // `reg == K` holds along one edge of an equality test against a constant: numbers, strings, booleans and nil compare raw
    struct EdgeFact {
        uint8_t reg;
        Value value;
        const LiftedInstruction *head;
    };
    const auto equalEdge = [&](const BasicBlock &block) -> std::optional<EdgeFact> {
        const auto *branch = block.lpTail;
        if (!branch || block.successors.size() != 2 || block.successors[0] == block.successors[1] || branch->operands.size() < 3)
            return std::nullopt;
        const auto &ops = branch->operands;
        const auto *taken = branch + GetJumpOffset(branch), *fallthrough = branch + 1;
        if (branch->operation == LiftedOperation::JUMPXEQK) {
            const auto value = immediate(ops[2]);
            if (ops[0].type != LiftedOperandType::Register || !value || ops.size() < 4 || ops[3].type != LiftedOperandType::ImmediateBool)
                return std::nullopt;
            return EdgeFact{ops[0].value.reg, *value, ops[3].value.imm.b ? fallthrough : taken};
        }
        if (branch->operation != LiftedOperation::JUMPIFEQ && branch->operation != LiftedOperation::JUMPIFNOTEQ)
            return std::nullopt;
        const auto *head = branch->operation == LiftedOperation::JUMPIFEQ ? taken : fallthrough;
        const auto constantOf = [&](const LiftedOperand &operand) -> std::optional<Value> {
            if (operand.type != LiftedOperandType::Register)
                return immediate(operand);
            const auto *constant = blockConstant(block, operand.value.reg);
            return constant ? immediate(*constant) : std::nullopt;
        };
        if (ops[0].type == LiftedOperandType::Register && !blockConstant(block, ops[0].value.reg))
            if (const auto value = constantOf(ops[2]))
                return EdgeFact{ops[0].value.reg, *value, head};
        if (ops[2].type == LiftedOperandType::Register && !blockConstant(block, ops[2].value.reg))
            if (const auto value = constantOf(ops[0]))
                return EdgeFact{ops[2].value.reg, *value, head};
        return std::nullopt;
    };

    const auto pure = [](const LiftedInstruction &inst) {
        return inst.operation == LiftedOperation::NOP || inst.operation == LiftedOperation::JUMP ||
               (inst.operation == LiftedOperation::LOAD && inst.operands.size() >= 2 && inst.operands[0].type == LiftedOperandType::Register &&
                inst.operands[1].type != LiftedOperandType::Register);
    };
    // reads and fresh-table work whose operands are known run nothing; what they write has to be dead where the walk lands
    const auto arithmetic = [](LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIV:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
        case LiftedOperation::MINUS:
            return true;
        default:
            return false;
        }
    };
    // `numbers`: registers holding a number the fold cannot model (an infinity or NaN), still no metamethod operand
    const auto effectFree = [&](const LiftedInstruction &inst, const State &state, const std::bitset<256> &numbers) {
        const auto &ops = inst.operands;
        const auto known = [&](size_t index) {
            if (index < ops.size() && ops[index].type == LiftedOperandType::Register && numbers.test(ops[index].value.reg))
                return true;
            const auto value = index < ops.size() ? read(state, ops[index]) : std::nullopt;
            return value && value->kind == Value::Kind::Number;
        };
        switch (inst.operation) {
        case LiftedOperation::NOP:
        case LiftedOperation::JUMP:
        case LiftedOperation::MOVE:
        case LiftedOperation::NOT:
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
        case LiftedOperation::NEWTABLE:
        case LiftedOperation::DUPTABLE:
            return true;
        case LiftedOperation::LOAD:
            return pure(inst);
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIV:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
            return known(1) && known(2);
        case LiftedOperation::MINUS:
            return known(1);
        case LiftedOperation::LENGTH: {
            const auto value = ops.size() >= 2 ? read(state, ops[1]) : std::nullopt;
            return value && (value->kind == Value::Kind::Table || value->kind == Value::Kind::String);
        }
        case LiftedOperation::GETTABLEN:
        case LiftedOperation::GETTABLE:
        case LiftedOperation::GETTABLEKS:
        case LiftedOperation::SETTABLEN:
        case LiftedOperation::SETTABLEKS:
            return ops.size() >= 2 && tableOf(state, ops[1]);
        case LiftedOperation::SETLIST:
            return !ops.empty() && tableOf(state, ops[0]);
        case LiftedOperation::GETUPVAL:
            return true;
        case LiftedOperation::CONCAT:
            return concatenation(inst, state).has_value();
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::CAPTURE:
            return outlinedCall(&inst) != nullptr;
        case LiftedOperation::CALL:
        case LiftedOperation::CALLFB:
            return callClosure(&inst, state).has_value();
        default:
            return false;
        }
    };
    // an instruction a dispatch walk may pass when its operands turn out known: effectFree has the last word
    const auto passable = [&](const LiftedInstruction *inst) {
        switch (inst->operation) {
        case LiftedOperation::NOP:
        case LiftedOperation::JUMP:
        case LiftedOperation::MOVE:
        case LiftedOperation::NOT:
        case LiftedOperation::NEWTABLE:
        case LiftedOperation::DUPTABLE:
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIV:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
        case LiftedOperation::MINUS:
        case LiftedOperation::LENGTH:
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
        case LiftedOperation::GETTABLE:
        case LiftedOperation::GETTABLEN:
        case LiftedOperation::GETTABLEKS:
        case LiftedOperation::SETTABLEN:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETLIST:
        case LiftedOperation::GETUPVAL:
        case LiftedOperation::CONCAT:
            return true;
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::CAPTURE:
        case LiftedOperation::CALL:
        case LiftedOperation::CALLFB:
            return outlinedCall(inst) != nullptr;
        case LiftedOperation::LOAD:
            return pure(*inst);
        default:
            return false;
        }
    };
    callClosure = [&](const LiftedInstruction *call, const State &state) -> std::optional<Value> {
        if (outlinedCall(call) != call)
            return std::nullopt;
        const auto *closure = call - 1;
        while (closure->operation == LiftedOperation::CAPTURE)
            --closure;
        const auto *proto = ClosureProto(*func.lpLiftedFunction, *closure);
        if (!proto || !proto->lpDeserialized || proto->lpDeserialized->numparams != 0)
            return std::nullopt;
        std::vector<std::optional<Value>> upvalues;
        for (const auto *capture = closure + 1; capture < call; ++capture) {
            const auto &ops = capture->operands;
            if (ops.size() < 2)
                return std::nullopt;
            if (ops[0].value.imm.n == LCT_UPVAL) {
                LiftedOperand index{};
                index.type = LiftedOperandType::ImmediateInteger;
                index.value.imm.n = ops[1].value.reg;
                upvalues.push_back(upvalue(index));
            } else {
                const auto found = state.find(ops[1].value.reg);
                upvalues.push_back(found == state.end() || found->second.Lossy() || found->second.kind == Value::Kind::Table ? std::nullopt
                                                                                                                              : std::optional{found->second});
            }
        }
        // the child's operands name its own constants and registers while it runs
        static const std::array<std::optional<Value>, 256> unfixed{};
        const auto *outer = std::exchange(pool, &proto->lpDeserialized->constants);
        const auto *outerFixed = std::exchange(fixedOf, &unfixed);
        const auto result = [&]() -> std::optional<Value> {
            State frame;
            std::bitset<256> numbers;
            const auto &body = proto->instructions;
            BasicBlock test;
            for (size_t pc = 0, steps = 0; pc < body.size() && steps < 1024; ++steps) {
                const auto &inst = body[pc];
                const auto &ops = inst.operands;
                const auto target = [&] { return static_cast<size_t>(static_cast<int64_t>(pc) + GetJumpOffset(&inst)); };
                switch (inst.operation) {
                case LiftedOperation::NOP:
                case LiftedOperation::PREPVARARGS:
                    ++pc;
                    continue;
                case LiftedOperation::JUMP:
                    pc = target();
                    continue;
                case LiftedOperation::LOADNJUMP:
                    step(inst, frame);
                    pc = target();
                    continue;
                case LiftedOperation::GETUPVAL: {
                    const auto index = ops.size() > 1 ? ops[1].value.imm.n : -1;
                    if (index < 0 || static_cast<size_t>(index) >= upvalues.size() || ops[0].type != LiftedOperandType::Register)
                        return std::nullopt;
                    if (upvalues[index])
                        frame[ops[0].value.reg] = *upvalues[index];
                    else
                        frame.erase(ops[0].value.reg);
                    ++pc;
                    continue;
                }
                case LiftedOperation::FORNPREP:
                case LiftedOperation::FORNLOOP: {
                    if (ops.empty() || ops[0].type != LiftedOperandType::Register || ops[0].value.reg > 253)
                        return std::nullopt;
                    const uint8_t base = ops[0].value.reg;
                    const auto counter = [&](uint8_t reg) -> std::optional<double> {
                        const auto found = frame.find(reg);
                        return found != frame.end() && found->second.kind == Value::Kind::Number && !found->second.IsNaN()
                                   ? std::optional{found->second.number}
                                   : std::nullopt;
                    };
                    const auto limit = counter(base), increment = counter(base + 1);
                    auto index = counter(base + 2);
                    if (!limit || !increment || !index || *increment == 0)
                        return std::nullopt;
                    if (inst.operation == LiftedOperation::FORNLOOP) {
                        *index += *increment;
                        frame[base + 2] = Value{Value::Kind::Number, false, *index};
                    }
                    const bool runs = *increment > 0 ? *index <= *limit : *limit <= *index;
                    // the latch's operand names the prep, whose next word starts the body
                    if (inst.operation == LiftedOperation::FORNPREP)
                        pc = runs ? pc + 1 : target();
                    else
                        pc = runs ? target() + 1 : pc + 1;
                    continue;
                }
                case LiftedOperation::RETURN: {
                    if (ops.size() < 2 || ops[1].value.imm.n != 2)
                        return std::nullopt;
                    const auto value = read(frame, ops[0]);
                    if (!value || value->Lossy() || value->kind == Value::Kind::Table ||
                        (value->kind == Value::Kind::Number && !value->IsFinite()))
                        return std::nullopt;
                    return value;
                }
                // closures and calls of its own would be resolved against the caller's code
                case LiftedOperation::NEWCLOSURE:
                case LiftedOperation::DUPCLOSURE:
                case LiftedOperation::CAPTURE:
                case LiftedOperation::CALL:
                case LiftedOperation::CALLFB:
                case LiftedOperation::NAMECALL:
                    return std::nullopt;
                default:
                    break;
                }
                if (isBranch(inst.operation)) {
                    test.lpHead = test.lpTail = const_cast<LiftedInstruction *>(&inst);
                    const auto decision = decide(test, frame, true);
                    if (!decision)
                        return std::nullopt;
                    pc = *decision ? target() : pc + 1;
                    continue;
                }
                if (!effectFree(inst, frame, numbers))
                    return std::nullopt;
                step(inst, frame);
                if (!ops.empty() && ops[0].type == LiftedOperandType::Register)
                    numbers.set(ops[0].value.reg, arithmetic(inst.operation) && !frame.contains(ops[0].value.reg));
                ++pc;
            }
            return std::nullopt;
        }();
        pool = outer;
        fixedOf = outerFixed;
        return result;
    };
    // whether a numeric for whose limit, step and index are known runs its body (next): from its prep, or again from its latch
    const auto entersLoop = [&](const BasicBlock &block, const State &atEntry) -> std::optional<bool> {
        const auto *tail = block.lpTail;
        if (!tail || (tail->operation != LiftedOperation::FORNPREP && tail->operation != LiftedOperation::FORNLOOP) || tail->operands.empty() ||
            tail->operands[0].type != LiftedOperandType::Register || tail->operands[0].value.reg > 253)
            return std::nullopt;
        State state = atEntry;
        for (const auto *inst = block.lpHead; inst < tail; ++inst)
            step(*inst, state);
        const uint8_t base = tail->operands[0].value.reg;
        const auto number = [&](uint8_t reg) -> std::optional<double> {
            const auto found = state.find(reg);
            return found != state.end() && found->second.kind == Value::Kind::Number && !found->second.IsNaN() ? std::optional{found->second.number}
                                                                                                                       : std::nullopt;
        };
        const auto limit = number(base), increment = number(base + 1);
        auto index = number(base + 2);
        if (!limit || !increment || !index || *increment == 0)
            return std::nullopt;
        if (tail->operation == LiftedOperation::FORNLOOP)
            *index += *increment;
        return *increment > 0 ? *index <= *limit : *limit <= *index;
    };
    std::vector<std::optional<State>> in(blocks.size());
    // the fact an equality edge carries is a property of the block alone, which nothing in the fixpoint rewrites
    std::vector<std::optional<EdgeFact>> edgeFacts(blocks.size());
    std::vector<uint8_t> edgeFactKnown(blocks.size(), 0);
    State entry;
    for (uint32_t reg = func.lpLiftedFunction->numparams; reg < deserialized->maxstacksize && reg <= 0xFF; ++reg)
        entry[static_cast<uint8_t>(reg)] = Value{Value::Kind::Nil};
    in[0] = std::move(entry);
    // reverse postorder sees a block after its forward predecessors, so each sweep settles all but loop-carried facts
    std::vector<uint32_t> order;
    std::vector<uint32_t> rank(blocks.size(), UINT32_MAX);
    {
        std::vector<uint8_t> seen(blocks.size(), 0);
        std::vector<std::pair<uint32_t, size_t>> stack{{0, 0}};
        seen[0] = 1;
        while (!stack.empty()) {
            auto &[at, next] = stack.back();
            if (next == blocks[at].successors.size()) {
                order.push_back(at);
                stack.pop_back();
                continue;
            }
            const uint32_t succ = blocks[at].successors[next++];
            if (succ < blocks.size() && !seen[succ]) {
                seen[succ] = 1;
                stack.emplace_back(succ, 0);
            }
        }
        std::ranges::reverse(order);
        for (uint32_t i = 0; i < order.size(); ++i)
            rank[order[i]] = i;
    }
    // a loop entered from one block ahead of it in the order and closed from behind it
    std::vector<uint8_t> soleEntry(blocks.size(), 0);
    for (uint32_t id = 0; id < blocks.size(); ++id) {
        const auto &preds = blocks[id].predecessors;
        soleEntry[id] = preds.size() >= 2 &&
                        std::ranges::count_if(preds, [&](uint32_t pred) { return pred < blocks.size() && rank[pred] < rank[id]; }) == 1 &&
                        std::ranges::any_of(preds, [&](uint32_t pred) { return pred < blocks.size() && rank[pred] != UINT32_MAX && rank[pred] >= rank[id]; });
    }
    // the blocks of the loop a header heads: those that come back to it without passing it again
    boost::unordered_flat_map<uint32_t, std::vector<uint64_t>> loopBlocks;
    const auto loopOf = [&](uint32_t header) -> const std::vector<uint64_t> & {
        auto [it, fresh] = loopBlocks.try_emplace(header);
        auto &body = it->second;
        if (fresh) {
            body.assign((blocks.size() + 63) / 64, 0);
            body[header / 64] |= uint64_t{1} << (header % 64);
            std::vector<uint32_t> stack;
            for (const uint32_t pred : blocks[header].predecessors)
                if (pred < blocks.size() && rank[pred] != UINT32_MAX && rank[pred] >= rank[header] && !(body[pred / 64] >> (pred % 64) & 1)) {
                    body[pred / 64] |= uint64_t{1} << (pred % 64);
                    stack.push_back(pred);
                }
            while (!stack.empty()) {
                const uint32_t at = stack.back();
                stack.pop_back();
                for (const uint32_t pred : blocks[at].predecessors)
                    if (pred < blocks.size() && !(body[pred / 64] >> (pred % 64) & 1)) {
                        body[pred / 64] |= uint64_t{1} << (pred % 64);
                        stack.push_back(pred);
                    }
            }
        }
        return body;
    };
    const auto inLoop = [](const std::vector<uint64_t> &body, uint32_t id) { return id / 64 < body.size() && (body[id / 64] >> (id % 64) & 1) != 0; };
    // a loop entered on known values whose laps run only junk ends in one state: its exit takes that, not the join of every lap
    struct Summary {
        uint32_t exit;
        State state;
    };
    boost::unordered_flat_map<uint32_t, bool> singleEntry;
    const auto summarize = [&](uint32_t header, const State &atEntry) -> std::optional<Summary> {
        const auto &body = loopOf(header);
        // a way into the middle of the loop would leave it unsummarized; walked back over, one from ahead takes the function's entry in
        auto [entry, fresh] = singleEntry.try_emplace(header, header == 0 || !inLoop(body, 0));
        if (fresh)
            for (uint32_t member = 0; member < blocks.size() && entry->second; ++member)
                if (member != header && inLoop(body, member))
                    entry->second = std::ranges::all_of(blocks[member].predecessors, [&](uint32_t pred) { return inLoop(body, pred); });
        if (!entry->second)
            return std::nullopt;
        State state = atEntry;
        std::bitset<256> numbers;
        uint32_t at = header;
        for (size_t budget = 4096;;) {
            if (!inLoop(body, at))
                return Summary{at, std::move(state)};
            const auto &block = blocks[at];
            if (!block.lpHead)
                return std::nullopt;
            const auto *last = block.lpTail;
            const bool loop = last->operation == LiftedOperation::FORNPREP || last->operation == LiftedOperation::FORNLOOP;
            const bool branch = isBranch(last->operation);
            std::optional<bool> fallthrough;
            if (loop)
                if (const auto runs = entersLoop(block, state))
                    fallthrough = last->operation == LiftedOperation::FORNPREP ? *runs : !*runs;
            for (const auto *inst = block.lpHead; inst <= last; ++inst) {
                if (budget-- == 0)
                    return std::nullopt;
                if (inst == last && (loop || branch))
                    break;
                if (!passable(inst) || !effectFree(*inst, state, numbers))
                    return std::nullopt;
                step(*inst, state);
                if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register)
                    numbers.set(inst->operands[0].value.reg, arithmetic(inst->operation) && !state.contains(inst->operands[0].value.reg));
            }
            if (loop) {
                if (!fallthrough)
                    return std::nullopt;
                const uint8_t base = last->operands[0].value.reg;
                if (last->operation == LiftedOperation::FORNLOOP)
                    if (const auto found = state.find(base + 2); found != state.end())
                        if (const auto increment = state.find(base + 1); increment != state.end())
                            found->second.number += increment->second.number;
            } else if (branch) {
                const auto decision = decide(block, state);
                if (!decision)
                    return std::nullopt;
                fallthrough = !*decision;
            } else {
                if (block.successors.size() != 1 || block.successors[0] >= blocks.size())
                    return std::nullopt;
                at = block.successors[0];
                continue;
            }
            const auto next = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                return succ < blocks.size() && EdgeTaken(blocks, block, succ, last + 1, *fallthrough);
            });
            if (next == block.successors.end())
                return std::nullopt;
            at = *next;
        }
    };
    std::vector<uint8_t> dirty(blocks.size(), 0);
    // per header of a summarized loop: the exit its summary feeds; no other way out of that loop carries anything
    boost::unordered_flat_map<uint32_t, uint32_t> summarized;
    const auto suppressed = [&](uint32_t from, uint32_t to) {
        for (const auto &[header, exit] : summarized) {
            const auto &body = loopOf(header);
            if (inLoop(body, from) && !inLoop(body, to))
                return true;
        }
        return false;
    };
    dirty[0] = 1;
    for (bool again = true; again;) {
        again = false;
        // `spare`: the edge's own storage, when nothing reads it after this
        const auto merge = [&](uint32_t id, uint32_t succ, const State &edge, State *spare = nullptr) {
            auto &target = in[succ];
            bool changed = false;
            bool joinedAny = false;
            if (!target) {
                if (spare)
                    target = std::move(*spare);
                else
                    target = edge;
                changed = true;
            } else {
                // both run in register order, so one pass over each pairs them up
                auto cursor = edge.begin();
                changed = eraseIf(*target, [&](auto &entry) {
                    while (cursor != edge.end() && cursor->first < entry.first)
                        ++cursor;
                    const auto it = cursor != edge.end() && cursor->first == entry.first ? cursor : edge.end();
                    if (it == edge.end())
                        return true;
                    if (stateRegisters.test(entry.first) ? it->second == entry.second : SameValue(it->second, entry.second))
                        return false;
                    // a dispatcher's state keeps exact values only: threading reads a known state as the one it carries
                    auto joined = stateRegisters.test(entry.first) ? std::nullopt : join(entry.second, it->second);
                    if (joined && !SameValue(*joined, entry.second)) {
                        entry.second = std::move(*joined);
                        joinedAny = true;
                    }
                    return !joined;
                }) != 0;
                changed |= std::exchange(joinedAny, false);
            }
            if (changed) {
                dirty[succ] = 1;
                again |= rank[succ] <= rank[id];
            }
        };
        for (const uint32_t id : order) {
            if (!dirty[id])
                continue;
            dirty[id] = 0;
            Fission::CheckDecompileDeadline();
            const auto &block = blocks[id];
            State out = transfer(block, *in[id]);
            const bool counted = block.lpTail && block.lpTail->operation == LiftedOperation::FORNPREP;
            // a prep falls into the body when the loop runs
            const auto decision = counted ? entersLoop(block, *in[id]) : decide(block, out);
            const LiftedInstruction *takenHead = !decision ? nullptr : counted ? block.lpTail + 1 : block.lpTail + GetJumpOffset(block.lpTail);
            if (!edgeFactKnown[id]) {
                edgeFacts[id] = equalEdge(block);
                edgeFactKnown[id] = 1;
            }
            auto fact = edgeFacts[id];
            // a register equal to one the block computed holds that value on the equal edge (`s == 57475 - k`)
            if (!fact && block.lpTail && (block.lpTail->operation == LiftedOperation::JUMPIFEQ || block.lpTail->operation == LiftedOperation::JUMPIFNOTEQ) &&
                block.successors.size() == 2 && block.successors[0] != block.successors[1] && block.lpTail->operands.size() >= 3) {
                const auto &ops = block.lpTail->operands;
                const auto *head = block.lpTail->operation == LiftedOperation::JUMPIFEQ ? block.lpTail + GetJumpOffset(block.lpTail) : block.lpTail + 1;
                const auto exact = [&](const LiftedOperand &operand) -> std::optional<Value> {
                    const auto found = operand.type == LiftedOperandType::Register ? out.find(operand.value.reg) : out.end();
                    if (found == out.end() || found->second.Lossy() || found->second.kind == Value::Kind::Table ||
                        (found->second.kind == Value::Kind::Number && found->second.IsNaN()))
                        return std::nullopt;
                    return found->second;
                };
                if (ops[0].type == LiftedOperandType::Register && ops[2].type == LiftedOperandType::Register) {
                    if (const auto value = exact(ops[2]); value && !exact(ops[0]))
                        fact = EdgeFact{ops[0].value.reg, *value, head};
                    else if (const auto other = exact(ops[0]); other && !exact(ops[2]))
                        fact = EdgeFact{ops[2].value.reg, *other, head};
                }
            }
            for (const uint32_t succ : block.successors) {
                if (succ >= blocks.size() || (!summarized.empty() && suppressed(id, succ)))
                    continue;
                if (decision && !EdgeTaken(blocks, block, succ, takenHead, *decision))
                    continue;
                State withFact;
                if (fact && blocks[succ].lpHead == fact->head) {
                    withFact = out;
                    if (const auto known = withFact.find(fact->reg); known == withFact.end() || !(known->second == fact->value))
                        withFact[fact->reg] = fact->value.kind == Value::Kind::Number && fact->value.number == 0 ? EitherZero() : fact->value;
                }
                const bool carriesFact = fact && blocks[succ].lpHead == fact->head;
                const State &edge = carriesFact ? withFact : out;
                // the one way into a loop: run it out when its laps are junk on known values
                if (rank[succ] > rank[id] && soleEntry[succ]) {
                    const auto summary = summarize(succ, edge);
                    if (summary) {
                        summarized[succ] = summary->exit;
                        merge(id, summary->exit, summary->state);
                    } else if (summarized.erase(succ)) {
                        const auto &body = loopOf(succ);
                        for (uint32_t member = 0; member < blocks.size(); ++member)
                            if (inLoop(body, member) && in[member])
                                dirty[member] = 1;
                        again = true;
                    }
                }
                merge(id, succ, edge, carriesFact ? &withFact : nullptr);
            }
        }
    }

    std::vector<std::bitset<256>> liveIn;
    const auto definesFirst = [](const LiftedInstruction &inst) {
        if (inst.operands.empty() || inst.operands[0].type != LiftedOperandType::Register)
            return false;
        switch (inst.operation) {
        case LiftedOperation::NEWCLOSURE:
            return true;
        case LiftedOperation::LOAD:
        case LiftedOperation::MOVE:
        case LiftedOperation::GETGLOBAL:
        case LiftedOperation::GETUPVAL:
        case LiftedOperation::GETIMPORT:
        case LiftedOperation::GETTABLE:
        case LiftedOperation::GETTABLEKS:
        case LiftedOperation::GETTABLEN:
        case LiftedOperation::NEWTABLE:
        case LiftedOperation::DUPTABLE:
        case LiftedOperation::DUPCLOSURE:
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::DIV:
        case LiftedOperation::MOD:
        case LiftedOperation::POW:
        case LiftedOperation::IDIV:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::DIVK:
        case LiftedOperation::MODK:
        case LiftedOperation::POWK:
        case LiftedOperation::IDIVK:
        case LiftedOperation::SUBRK:
        case LiftedOperation::DIVRK:
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
        case LiftedOperation::NOT:
        case LiftedOperation::MINUS:
        case LiftedOperation::LENGTH:
            return true;
        default:
            return false;
        }
    };
    // a concatenation reads its operand span and writes its target, which may lie outside the span
    const auto concatenates = [](const LiftedInstruction &inst) {
        return inst.operation == LiftedOperation::CONCAT && inst.operands.size() >= 3 && inst.operands[0].type == LiftedOperandType::Register &&
               inst.operands[1].type == LiftedOperandType::Register && inst.operands[2].type == LiftedOperandType::Register &&
               inst.operands[1].value.reg <= inst.operands[2].value.reg;
    };
    // conservative: unknown effects read, only single-register definitions kill; `effective` stands in for the CFG's edges
    const auto readsOf = [&](const LiftedInstruction &inst) {
        std::bitset<256> reads;
        const bool fastcall = inst.operation == LiftedOperation::FASTCALL || inst.operation == LiftedOperation::FASTCALL1 ||
                              inst.operation == LiftedOperation::FASTCALL2 || inst.operation == LiftedOperation::FASTCALL2K ||
                              inst.operation == LiftedOperation::FASTCALL3;
        if (concatenates(inst)) {
            for (uint32_t reg = inst.operands[1].value.reg; reg <= inst.operands[2].value.reg; ++reg)
                reads.set(reg);
        } else if (fastcall || definesFirst(inst)) {
            for (size_t i = fastcall ? 0 : 1; i < inst.operands.size(); ++i)
                if (inst.operands[i].type == LiftedOperandType::Register)
                    reads.set(inst.operands[i].value.reg);
        } else
            touch(inst, reads);
        return reads;
    };
    const auto computeLiveness = [&](const std::vector<std::vector<uint32_t>> *effective) {
        std::vector<std::bitset<256>> use(blocks.size()), def(blocks.size());
        for (const auto &block : blocks) {
            if (!block.lpHead)
                continue;
            for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                const auto reads = readsOf(*inst);
                use[block.dwBlockId] |= reads & ~def[block.dwBlockId];
                if (definesFirst(*inst) || concatenates(*inst))
                    def[block.dwBlockId].set(inst->operands[0].value.reg);
            }
        }
        liveIn.assign(blocks.size(), {});
        for (bool moved = true; moved;) {
            moved = false;
            for (size_t id = blocks.size(); id-- > 0;) {
                std::bitset<256> out;
                for (const uint32_t succ : effective ? (*effective)[id] : blocks[id].successors)
                    if (succ < blocks.size())
                        out |= liveIn[succ];
                // a closure may read a shared cell at any call
                const auto next = use[id] | (out & ~def[id]) | captured;
                if (next != liveIn[id]) {
                    liveIn[id] = next;
                    moved = true;
                }
            }
        }
    };

    // a flattened state machine whose transitions were threaded past its dispatcher: a JUMP whose known state decides
    // every dispatch test ahead goes straight to where the dispatch lands, so the dispatcher's own entry folds later
    bool changed = false;
    // threaded jumps no dispatch walk can stand in for; each gets a copy of the state body it enters once nothing else changes
    std::vector<std::pair<uint32_t, uint32_t>> splits;
    bool fallsIntoBody = false;
    {
        // a run of blocks that each only test one state register against a number, each missing into the next: a known
        // state misses every test up to the first with its number, so the walk below steps over the misses at once
        struct TestRun {
            std::vector<uint32_t> blocks;
            uint32_t exit = UINT32_MAX;
        };
        std::vector<TestRun> runs;
        std::vector<uint32_t> runOf, posInRun;
        boost::unordered_flat_map<std::pair<uint32_t, double>, std::vector<uint32_t>> hitsInRun;
        std::vector<uint8_t> runRegister;
        const auto edgeFor = [&](const BasicBlock &block, bool decision) {
            const auto *takenHead = block.lpTail + GetJumpOffset(block.lpTail);
            const auto it = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                return succ < blocks.size() && EdgeTaken(blocks, block, succ, takenHead, decision);
            });
            return it == block.successors.end() ? UINT32_MAX : *it;
        };
        if (m_threadingAllowed && stateRegisters.any()) {
            std::vector<uint32_t> missOf(blocks.size(), UINT32_MAX), missPreds(blocks.size(), 0);
            std::vector<double> numberOf(blocks.size(), 0);
            for (const auto &block : blocks) {
                const auto *tail = block.lpTail;
                if (!block.lpHead || block.lpHead != tail || tail->operation != LiftedOperation::JUMPXEQK || tail->operands.size() < 4 ||
                    tail->operands[0].type != LiftedOperandType::Register || tail->operands[3].type != LiftedOperandType::ImmediateBool ||
                    !testsAmong(block, stateRegisters))
                    continue;
                const auto number = immediate(tail->operands[2]);
                if (!number || number->kind != Value::Kind::Number || edgeFor(block, !tail->operands[3].value.imm.b) == UINT32_MAX)
                    continue;
                missOf[block.dwBlockId] = edgeFor(block, tail->operands[3].value.imm.b);
                numberOf[block.dwBlockId] = number->number == 0 ? 0.0 : number->number;
            }
            const auto linked = [&](uint32_t id) {
                const uint32_t next = missOf[id];
                return next < blocks.size() && missOf[next] != UINT32_MAX &&
                       blocks[next].lpTail->operands[0].value.reg == blocks[id].lpTail->operands[0].value.reg;
            };
            for (uint32_t id = 0; id < blocks.size(); ++id)
                if (missOf[id] != UINT32_MAX && linked(id))
                    ++missPreds[missOf[id]];
            runOf.assign(blocks.size(), UINT32_MAX);
            posInRun.assign(blocks.size(), 0);
            for (uint32_t id = 0; id < blocks.size(); ++id) {
                if (missOf[id] == UINT32_MAX || missPreds[id] == 1)
                    continue;
                const auto run = static_cast<uint32_t>(runs.size());
                auto &current = runs.emplace_back();
                runRegister.push_back(blocks[id].lpTail->operands[0].value.reg);
                for (uint32_t at = id;;) {
                    runOf[at] = run;
                    posInRun[at] = static_cast<uint32_t>(current.blocks.size());
                    hitsInRun[{run, numberOf[at]}].push_back(posInRun[at]);
                    current.blocks.push_back(at);
                    if (!linked(at) || missPreds[missOf[at]] != 1 || runOf[missOf[at]] != UINT32_MAX)
                        break;
                    at = missOf[at];
                }
                current.exit = missOf[current.blocks.back()];
            }
        }
        // a state compared with a constant, or with what its own block computes (`s == 57475 - k`)
        const auto testsState = [&](const BasicBlock &block) {
            if (testsAmong(block, stateRegisters))
                return true;
            if (block.dwBlockId >= reachable.size() || !reachable[block.dwBlockId] || !block.lpTail || !isBranch(block.lpTail->operation))
                return false;
            bool any = false;
            for (const auto &operand : block.lpTail->operands)
                if (operand.type == LiftedOperandType::Register) {
                    if (stateRegisters.test(operand.value.reg))
                        any = true;
                    else if (!computedIn(block, operand.value.reg))
                        return false;
                }
            return any;
        };
        // a jump landing partway round a loop it is not in would rotate that loop; only a dispatcher's own loop, whose state the
        // walk matched there and which goes away with the threading, may be entered there
        std::vector<uint32_t> headers;
        bool headersFound = false;
        const auto entersMidLoop = [&](uint32_t source, uint32_t landing, const std::vector<uint32_t> &dispatch) {
            if (!std::exchange(headersFound, true))
                for (uint32_t id = 0; id < blocks.size(); ++id)
                    if (rank[id] != UINT32_MAX && std::ranges::any_of(blocks[id].predecessors, [&](uint32_t pred) {
                            return pred < blocks.size() && rank[pred] != UINT32_MAX && rank[pred] >= rank[id];
                        }))
                        headers.push_back(id);
            for (const uint32_t header : headers) {
                if (header == landing)
                    continue;
                const auto &body = loopOf(header);
                if (inLoop(body, landing) && !inLoop(body, source) && std::ranges::none_of(dispatch, [&](uint32_t id) { return inLoop(body, id); }))
                    return true;
            }
            return false;
        };
        auto &closes = func.lpLiftedFunction->upvalueCloses;
        const auto closedIn = [&](const BasicBlock &block) {
            std::optional<uint8_t> lowest;
            const auto *start = func.lpLiftedFunction->instructions.data();
            const auto head = static_cast<int32_t>(block.lpHead - start), tail = static_cast<int32_t>(block.lpTail - start);
            for (auto close = std::ranges::lower_bound(closes, head, {}, &std::pair<int32_t, uint8_t>::first); close != closes.end() && close->first <= tail; ++close)
                lowest = std::min(lowest.value_or(close->second), close->second);
            return lowest;
        };
        for (auto &from : blocks) {
            auto *jump = from.lpTail;
            if (!m_threadingAllowed || stateRegisters.none() || !in[from.dwBlockId] || !jump || jump->operation != LiftedOperation::JUMP || jump->operands.empty() ||
                from.successors.size() != 1 || from.successors[0] >= blocks.size())
                continue;
            const uint32_t entry = from.successors[0];
            if (const auto &first = blocks[entry];
                !first.lpHead || !std::all_of(first.lpHead, first.lpTail, [&](const LiftedInstruction &inst) { return &inst == first.lpTail || passable(&inst); }) ||
                (!isBranch(first.lpTail->operation) && first.lpTail->operation != LiftedOperation::FORNPREP &&
                 (!passable(first.lpTail) || first.successors.size() != 1 || first.successors[0] >= blocks.size())))
                continue;
            State state = transfer(from, *in[from.dwBlockId]);
            std::bitset<256> written, numbers, tested;
            uint32_t at = entry;
            size_t decided = 0, steps = 0;
            struct Stop {
                uint32_t block;
                std::bitset<256> written;
                std::optional<uint8_t> closed;
            };
            std::optional<uint8_t> closed;
            std::vector<Stop> path;
            // the first of them past every test of a state
            size_t body = 0;
            boost::unordered_flat_set<uint32_t> walked{from.dwBlockId};
            std::vector<uint32_t> matched;
            for (; steps < blocks.size(); ++steps) {
                if (!runs.empty() && runOf[at] != UINT32_MAX && written.none()) {
                    const auto &run = runs[runOf[at]];
                    const uint32_t pos = posInRun[at];
                    auto hit = static_cast<uint32_t>(run.blocks.size());
                    if (const auto known = state.find(runRegister[runOf[at]]); known != state.end() && !known->second.Lossy()) {
                        if (known->second.kind == Value::Kind::Number)
                            if (const auto found = hitsInRun.find(std::pair{runOf[at], known->second.number == 0 ? 0.0 : known->second.number});
                                found != hitsInRun.end())
                                if (const auto first = std::ranges::lower_bound(found->second, pos); first != found->second.end())
                                    hit = *first;
                        const uint32_t missed = hit - pos;
                        const uint32_t arrival = hit < run.blocks.size() ? run.blocks[hit] : run.exit;
                        const bool passesEntry = arrival == entry || (runOf[entry] == runOf[at] && posInRun[entry] > pos && posInRun[entry] <= hit);
                        if (missed >= 2 && steps + missed <= blocks.size() && !passesEntry) {
                            decided += missed;
                            tested.set(runRegister[runOf[at]]);
                            walked.insert(run.blocks.begin() + pos, run.blocks.begin() + std::min<size_t>(hit + 1, run.blocks.size()));
                            at = arrival;
                            body = path.size();
                            path.push_back({at, written, closed});
                            steps += missed - 1;
                            continue;
                        }
                    }
                }
                const auto &block = blocks[at];
                if (!block.lpHead)
                    break;
                walked.insert(at);
                const auto *tail = block.lpTail;
                const bool branch = isBranch(tail->operation);
                const bool counted = tail->operation == LiftedOperation::FORNPREP || tail->operation == LiftedOperation::FORNLOOP;
                State out = state;
                std::bitset<256> writes;
                bool clean = true;
                for (const auto *inst = block.lpHead; inst <= tail; ++inst) {
                    if (inst == tail && (branch || counted))
                        break;
                    if (!passable(inst) || !effectFree(*inst, out, numbers)) {
                        clean = false;
                        break;
                    }
                    if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register)
                        writes.set(inst->operands[0].value.reg);
                    if (inst->operands.size() >= 2 && inst->operands[1].type == LiftedOperandType::Register &&
                        (inst->operation == LiftedOperation::SETTABLEN || inst->operation == LiftedOperation::SETTABLEKS))
                        writes.set(inst->operands[1].value.reg);
                    step(*inst, out);
                    if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register)
                        numbers.set(inst->operands[0].value.reg, arithmetic(inst->operation) && !out.contains(inst->operands[0].value.reg));
                }
                if (!clean)
                    break;
                uint32_t next = 0;
                if (counted) {
                    // junk loops ahead of a dispatch run their count when the bounds are known
                    if (tail->operands.empty() || tail->operands[0].type != LiftedOperandType::Register || tail->operands[0].value.reg > 253)
                        break;
                    const uint8_t base = tail->operands[0].value.reg;
                    const auto number = [&](uint8_t reg) -> std::optional<double> {
                        const auto found = out.find(reg);
                        return found != out.end() && found->second.kind == Value::Kind::Number && !found->second.IsNaN() ? std::optional{found->second.number}
                                                                                                                                 : std::nullopt;
                    };
                    const auto limit = number(base), increment = number(base + 1);
                    auto index = number(base + 2);
                    if (!limit || !increment || !index || *increment == 0)
                        break;
                    if (tail->operation == LiftedOperation::FORNLOOP) {
                        *index += *increment;
                        out[base + 2] = Value{Value::Kind::Number, false, *index};
                        writes.set(base + 2);
                    }
                    const bool runs = *increment > 0 ? *index <= *limit : *limit <= *index;
                    const bool fallthrough = tail->operation == LiftedOperation::FORNPREP ? runs : !runs;
                    const auto it = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                        return succ < blocks.size() && (blocks[succ].lpHead == tail + 1) == fallthrough;
                    });
                    if (it == block.successors.end())
                        break;
                    next = *it;
                } else if (branch) {
                    const bool stateTest = testsState(block);
                    const auto decision = decide(block, out);
                    if (!decision)
                        break;
                    const auto *takenHead = tail + GetJumpOffset(tail);
                    const auto it = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                        return succ < blocks.size() && EdgeTaken(blocks, block, succ, takenHead, *decision);
                    });
                    if (it == block.successors.end())
                        break;
                    next = *it;
                    if (stateTest) {
                        ++decided;
                        body = path.size();
                        if (tail->operation == LiftedOperation::JUMPXEQK || tail->operation == LiftedOperation::JUMPIFEQ ||
                            tail->operation == LiftedOperation::JUMPIFNOTEQ)
                            matched.push_back(block.dwBlockId);
                        for (const auto &operand : tail->operands)
                            if (operand.type == LiftedOperandType::Register && stateRegisters.test(operand.value.reg))
                                tested.set(operand.value.reg);
                    }
                } else if (block.successors.size() == 1 && block.successors[0] < blocks.size())
                    next = block.successors[0];
                else
                    break;
                state = std::move(out);
                written |= writes;
                if (const auto lowest = closedIn(block))
                    closed = std::min(closed.value_or(*lowest), *lowest);
                at = next;
                if (decided)
                    path.push_back({at, written, closed});
                if (at == entry)
                    break;
            }
            if (steps == blocks.size())
                continue;
            // everything skipped is to be dead
            const auto lands = [&](const Stop &stop) {
                if (entersMidLoop(from.dwBlockId, stop.block, matched))
                    return false;
                if (stop.written.none())
                    return true;
                if (liveIn.empty())
                    computeLiveness(nullptr);
                return (stop.written & liveIn[stop.block]).none();
            };
            // the walk can run on through a state body made of constant stores, but not past where another way into that state comes in
            const auto shared = std::ranges::find_if(std::span(path).subspan(std::min(body, path.size())), [&](const Stop &stop) {
                return std::ranges::any_of(blocks[stop.block].predecessors, [&](uint32_t pred) { return pred < blocks.size() && in[pred] && !walked.contains(pred); });
            });
            const Stop *landing = nullptr;
            if (shared != std::span(path).end() && lands(*shared))
                landing = &*shared;
            else if (const auto last = std::ranges::find_if(path.rbegin(), path.rend(), lands); last != path.rend())
                landing = &*last;
            if (!landing || landing->block == entry)
                continue;
            at = landing->block;
            // the jump leaves the scopes the skipped blocks close
            if (landing->closed) {
                const std::pair close{static_cast<int32_t>(jump - func.lpLiftedFunction->instructions.data()), *landing->closed};
                closes.insert(std::ranges::upper_bound(closes, close), close);
            }
            jump->operands[0].value.imm.n = static_cast<int32_t>(blocks[at].lpHead - jump);
            Explain(from, "optimize: the state this JUMP carries decides the dispatch ahead; threaded to B{}", at);
            changed = true;
            m_flattened = true;
            m_dispatchStates[func.lpLiftedFunction] |= tested;
        }
        // the reverse, for a dispatcher that stays: a JUMP that skips into one state's body (pre-threaded bytecode) goes back
        // through the dispatch, whose tests land there for the state it carries, so every state body keeps a single entry
        // the state test the last walk decided last
        uint32_t lastTest = UINT32_MAX;
        const auto walkFrom = [&](uint32_t head, const State &state, std::bitset<256> &written, uint32_t stopAt, uint32_t avoid) -> std::optional<uint32_t> {
            size_t decided = 0;
            lastTest = UINT32_MAX;
            // most walk heads die on their first instruction, so the copy the walk mutates is taken on first use
            State stepped;
            bool running = false;
            const auto liveState = [&]() -> const State & { return running ? stepped : state; };
            const auto landed = [&](uint32_t at) { return decided ? std::optional{at} : std::nullopt; };
            std::bitset<256> numbers;
            // the walk is a function of its block and state, so meeting a checkpoint again means it circles until the bound (Brent)
            State checkpoint;
            uint32_t checkpointHead = UINT32_MAX;
            bool checkpointRunning = false;
            size_t power = 1, sinceCheckpoint = 0;
            for (size_t steps = 0; steps < blocks.size(); ++steps) {
                if (head == checkpointHead && running == checkpointRunning && (!running || stepped == checkpoint))
                    return std::nullopt;
                if (++sinceCheckpoint == power) {
                    power *= 2;
                    sinceCheckpoint = 0;
                    checkpointHead = head;
                    checkpointRunning = running;
                    if (running)
                        checkpoint = stepped;
                }
                if (head == stopAt)
                    return landed(head);
                // a walk through the jump being rerouted would loop on itself
                if (head == avoid)
                    return std::nullopt;
                const auto &block = blocks[head];
                const auto *tail = block.lpTail;
                if (!block.lpHead)
                    return std::nullopt;
                const bool counted = tail->operation == LiftedOperation::FORNPREP || tail->operation == LiftedOperation::FORNLOOP;
                const bool branch = isBranch(tail->operation) || counted;
                std::bitset<256> writes;
                bool clean = !closedIn(block);
                for (const auto *inst = block.lpHead; inst <= tail && clean; ++inst) {
                    if (inst == tail && branch)
                        break;
                    if (!effectFree(*inst, liveState(), numbers)) {
                        clean = false;
                        break;
                    }
                    if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register)
                        writes.set(inst->operands[0].value.reg);
                    if (inst->operands.size() >= 2 && inst->operands[1].type == LiftedOperandType::Register &&
                        (inst->operation == LiftedOperation::SETTABLEN || inst->operation == LiftedOperation::SETTABLEKS))
                        writes.set(inst->operands[1].value.reg);
                    if (!running) {
                        stepped = state;
                        running = true;
                    }
                    step(*inst, stepped);
                    if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register)
                        numbers.set(inst->operands[0].value.reg, arithmetic(inst->operation) && !stepped.contains(inst->operands[0].value.reg));
                }
                if (!clean)
                    return landed(head);
                uint32_t next = 0;
                if (counted) {
                    // a numeric for whose bounds are known runs its count: the junk loops ahead of a dispatch are walked through
                    if (tail->operands.empty() || tail->operands[0].type != LiftedOperandType::Register || tail->operands[0].value.reg > 253 ||
                        block.successors.size() != 2)
                        return landed(head);
                    const uint8_t base = tail->operands[0].value.reg;
                    const auto number = [&](uint8_t reg) -> std::optional<double> {
                        const auto &live = liveState();
                        const auto found = live.find(reg);
                        return found != live.end() && found->second.kind == Value::Kind::Number ? std::optional{found->second.number} : std::nullopt;
                    };
                    const auto limit = number(base), increment = number(base + 1);
                    auto index = number(base + 2);
                    if (!limit || !increment || !index)
                        return landed(head);
                    if (tail->operation == LiftedOperation::FORNLOOP) {
                        *index += *increment;
                        if (!running) {
                            stepped = state;
                            running = true;
                        }
                        stepped[base + 2] = Value{Value::Kind::Number, false, *index};
                        writes.set(base + 2);
                    }
                    const bool runs = *increment > 0 ? *index <= *limit : *limit <= *index;
                    // the prep falls into the body when the loop runs; the latch falls out when it ends
                    const bool fallthrough = tail->operation == LiftedOperation::FORNPREP ? runs : !runs;
                    const auto it = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                        return succ < blocks.size() && (blocks[succ].lpHead == tail + 1) == fallthrough;
                    });
                    if (it == block.successors.end())
                        return std::nullopt;
                    next = *it;
                } else if (branch) {
                    const auto decision = decide(block, liveState(), true);
                    if (!decision)
                        return testsAmong(block, stateRegisters) ? std::nullopt : landed(head);
                    const auto *takenHead = tail + GetJumpOffset(tail);
                    const auto it = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                        return succ < blocks.size() && EdgeTaken(blocks, block, succ, takenHead, *decision);
                    });
                    if (it == block.successors.end())
                        return std::nullopt;
                    next = *it;
                    if (testsAmong(block, stateRegisters)) {
                        ++decided;
                        lastTest = head;
                    }
                } else if (block.successors.size() == 1 && block.successors[0] < blocks.size())
                    next = block.successors[0];
                else
                    return landed(head);
                written |= writes;
                head = next;
            }
            return std::nullopt;
        };
        // a transition stores its state itself on the straight-line way into the jump, as `s = K`; a test that merely
        // left the register known is no transition
        const auto storesState = [&](const BasicBlock &start, uint8_t reg) {
            const BasicBlock *block = &start;
            for (size_t hops = 0; hops < blocks.size(); ++hops) {
                for (const auto *inst = block->lpTail; inst && inst >= block->lpHead; --inst) {
                    if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || inst->operands[0].value.reg != reg ||
                        !definesFirst(*inst))
                        continue;
                    return inst->operation == LiftedOperation::LOAD && inst->operands.size() >= 2 && inst->operands[1].type != LiftedOperandType::Register;
                }
                if (block->predecessors.size() != 1 || block->predecessors[0] >= blocks.size() || blocks[block->predecessors[0]].successors.size() != 1)
                    return false;
                block = &blocks[block->predecessors[0]];
            }
            return false;
        };
        std::optional<std::vector<uint32_t>> dispatchHeads;
        // where a walk from a dispatch head can get whatever its state: it only passes blocks whose every instruction is one
        // effectFree may accept
        const auto walkable = [&](const BasicBlock &block) {
            if (!block.lpHead)
                return false;
            const auto operation = block.lpTail->operation;
            const bool branch = isBranch(operation) || operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORNLOOP;
            for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                if (inst == block.lpTail && branch)
                    break;
                if (!passable(inst))
                    return false;
            }
            return branch || block.successors.size() == 1;
        };
        boost::unordered_flat_map<uint32_t, std::vector<uint64_t>> headReach;
        const auto headReaches = [&](uint32_t head, uint32_t target) {
            auto [it, fresh] = headReach.try_emplace(head);
            auto &seen = it->second;
            if (fresh) {
                seen.assign((blocks.size() + 63) / 64, 0);
                std::vector<uint32_t> stack{head};
                seen[head / 64] |= uint64_t{1} << (head % 64);
                while (!stack.empty()) {
                    const uint32_t at = stack.back();
                    stack.pop_back();
                    if (!walkable(blocks[at]))
                        continue;
                    for (const uint32_t next : blocks[at].successors)
                        if (next < blocks.size() && !(seen[next / 64] >> (next % 64) & 1)) {
                            seen[next / 64] |= uint64_t{1} << (next % 64);
                            stack.push_back(next);
                        }
                }
            }
            return target < blocks.size() && (seen[target / 64] >> (target % 64) & 1) != 0;
        };
        // the blocks that come back to a head before passing it again: the loop it dispatches
        boost::unordered_flat_map<uint32_t, std::vector<uint64_t>> headLoop;
        const auto loopOf = [&](uint32_t head, uint32_t block) {
            auto [it, fresh] = headLoop.try_emplace(head);
            auto &body = it->second;
            if (fresh) {
                body.assign((blocks.size() + 63) / 64, 0);
                body[head / 64] |= uint64_t{1} << (head % 64);
                std::vector<uint32_t> stack;
                for (const uint32_t pred : blocks[head].predecessors)
                    if (pred < blocks.size() && blocks[pred].lpHead > blocks[head].lpHead && !(body[pred / 64] >> (pred % 64) & 1)) {
                        body[pred / 64] |= uint64_t{1} << (pred % 64);
                        stack.push_back(pred);
                    }
                while (!stack.empty()) {
                    const uint32_t at = stack.back();
                    stack.pop_back();
                    for (const uint32_t pred : blocks[at].predecessors)
                        if (pred < blocks.size() && !(body[pred / 64] >> (pred % 64) & 1)) {
                            body[pred / 64] |= uint64_t{1} << (pred % 64);
                            stack.push_back(pred);
                        }
                }
            }
            return block < blocks.size() && (body[block / 64] >> (block % 64) & 1) != 0;
        };
        // a run of NOP-only blocks with a single predecessor is the same above every body it feeds, and only jump
        // offsets change while this loop runs, so resolve each block's run once
        const auto nopRun = [&](uint32_t id) {
            const BasicBlock &block = blocks[id];
            if (!block.lpHead || block.predecessors.size() != 1 || block.predecessors[0] >= blocks.size())
                return false;
            for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst)
                if (inst->operation != LiftedOperation::NOP)
                    return false;
            return true;
        };
        std::vector<uint32_t> armTops(blocks.size(), UINT32_MAX);
        const auto armTop = [&](uint32_t id) {
            size_t steps = 0;
            uint32_t top = id;
            for (; steps < blocks.size() && armTops[top] == UINT32_MAX && nopRun(top); ++steps)
                top = blocks[top].predecessors[0];
            if (armTops[top] != UINT32_MAX)
                top = armTops[top];
            // a walk the hop bound cut short says nothing about the blocks it left behind
            if (steps < blocks.size())
                for (uint32_t at = id; at != top; at = blocks[at].predecessors[0])
                    armTops[at] = top;
            return top;
        };
        // per body, the predecessors whose dispatch arm settles a state register and falls into it past NOPs only
        boost::unordered_flat_map<uint32_t, std::vector<std::tuple<uint32_t, uint32_t, EdgeFact>>> armsInto;
        const auto armsOf = [&](uint32_t target) -> const std::vector<std::tuple<uint32_t, uint32_t, EdgeFact>> & {
            const auto [it, fresh] = armsInto.try_emplace(target);
            if (fresh)
                for (const uint32_t pred : blocks[target].predecessors) {
                    if (pred >= blocks.size())
                        continue;
                    const uint32_t armId = armTop(pred);
                    const auto fact = equalEdge(blocks[armId]);
                    if (!fact || fact->head > blocks[target].lpHead || !stateRegisters.test(fact->reg) ||
                        !std::all_of<const LiftedInstruction *>(fact->head, blocks[target].lpHead, [](const LiftedInstruction &skipped) { return skipped.operation == LiftedOperation::NOP; }))
                        continue;
                    it->second.emplace_back(pred, armId, *fact);
                }
            return it->second;
        };
        for (auto &from : blocks) {
            auto *jump = from.lpTail;
            if (m_threadingAllowed || m_dispatchStates.contains(func.lpLiftedFunction) || stateRegisters.none() || !in[from.dwBlockId] || !jump ||
                isBranch(jump->operation) || jump->operation == LiftedOperation::RETURN || from.successors.size() != 1 || from.successors[0] >= blocks.size())
                continue;
            const bool jumps = jump->operation == LiftedOperation::JUMP && !jump->operands.empty();
            const uint32_t target = from.successors[0];
            if (blocks[target].predecessors.size() < 2 ||
                (testsAmong(blocks[target], stateRegisters) && std::all_of<const LiftedInstruction *>(blocks[target].lpHead, blocks[target].lpTail, pure)))
                continue;
            const State state = transfer(from, *in[from.dwBlockId]);
            std::optional<uint32_t> via;
            // rerouting a jump changes no test or edge, so the dispatch heads are the same for every jump
            if (!dispatchHeads) {
                dispatchHeads.emplace();
                for (const auto &head : blocks)
                    if (head.lpHead && testsAmong(head, stateRegisters) &&
                        std::ranges::any_of(head.predecessors, [&](uint32_t pred) { return pred < blocks.size() && blocks[pred].lpHead > head.lpHead; }))
                        dispatchHeads->push_back(head.dwBlockId);
                // of the heads that land, the one latest in the code wins, so the first landing in this order settles it
                std::ranges::sort(*dispatchHeads, std::greater{}, [&](uint32_t id) { return blocks[id].lpHead; });
            }
            static const std::vector<uint32_t> noHeads;
            for (const uint32_t headId : jumps || jump->operation != LiftedOperation::JUMP ? *dispatchHeads : noHeads) {
                const auto &head = blocks[headId];
                // a head whose loop the jump sits outside would gain a second loop around the state bodies
                if (head.dwBlockId == target || !headReaches(headId, target) || !loopOf(headId, from.dwBlockId))
                    continue;
                std::bitset<256> written;
                // the dispatch enters a state body through its arm; a test landing elsewhere is the program's own branch
                // and the arm decides on the state the jump carries, not on a value the walk computed on its way
                if (walkFrom(head.dwBlockId, state, written, target, from.dwBlockId) != target || std::ranges::none_of(armsOf(target), [&](const auto &arm) {
                        return std::get<1>(arm) == lastTest && !written.test(std::get<2>(arm).reg);
                    }))
                    continue;
                if (written.any()) {
                    if (liveIn.empty())
                        computeLiveness(nullptr);
                    if ((written & liveIn[target]).any())
                        continue;
                }
                via = head.dwBlockId;
                break;
            }
            // falling into the body its state selects, it needs a jump of its own to be routed back
            if (via && !jumps) {
                fallsIntoBody = true;
                continue;
            }
            if (!via) {
                const auto &body = blocks[target];
                const auto *code = std::find_if(body.lpHead, body.lpTail + 1, [](const LiftedInstruction &inst) { return inst.operation != LiftedOperation::NOP; });
                // a body that only jumps back is the loop's latch, which any number of arms may share; a copy adds a second one
                if (code == body.lpTail && code->operation == LiftedOperation::JUMP && GetJumpOffset(code) < 0)
                    continue;
                // it still carries the state whose dispatch arm enters the same body; the jump takes the copy, or the
                // arm does when the threaded way in is a fallthrough
                for (const auto &[pred, armId, fact] : armsOf(target)) {
                    if (pred == from.dwBlockId)
                        continue;
                    const auto carried = state.find(fact.reg);
                    if (carried == state.end() || !(carried->second == fact.value) || !storesState(from, fact.reg))
                        continue;
                    const auto *arm = blocks[armId].lpTail;
                    if (jumps)
                        splits.emplace_back(from.dwBlockId, target);
                    else if (arm + GetJumpOffset(arm) == blocks[target].lpHead)
                        splits.emplace_back(pred, target);
                    break;
                }
                continue;
            }
            jump->operands[0].value.imm.n = static_cast<int32_t>(blocks[*via].lpHead - jump);
            Explain(from, "optimize: this JUMP skips the dispatch into the body its state selects; routed back through B{}", *via);
            changed = true;
            m_flattened = true;
        }
    }
    if (!changed && fallsIntoBody && NormalizeLayout(func, true)) {
        Explain(func.basicBlocks.front(), "optimize: a state store falls into the body its state selects; laid out with a jump to route back");
        threaded = true;
        return true;
    }
    threaded = changed;
    std::bitset<256> liveScratch;
    scratchOver(liveScratch, [&](size_t id) { return in[id].has_value(); }, true);
    // the edges the code still has once the tests below are folded, for the dead state stores
    std::vector<std::vector<uint32_t>> effective;
    if (m_dispatchStates.contains(func.lpLiftedFunction) && stateRegisters.any() && !threaded)
        for (const auto &block : blocks)
            effective.push_back(block.successors);
    bool stateFolded = false;
    // `(a or b) and 1 or 2` compiled word for word tests the 1, shared by both ways in; the 2 is reached without that test
    const auto handsLiteralOn = [&](const BasicBlock &block) {
        if (block.predecessors.size() < 2 || !testsOwnLiteral(block) || block.successors.size() != 2)
            return false;
        const auto *taken = block.lpTail + GetJumpOffset(block.lpTail);
        const auto other = std::ranges::find_if(block.successors, [&](const uint32_t succ) { return succ < blocks.size() && blocks[succ].lpHead != taken; });
        const auto end = std::ranges::find_if(block.successors, [&](const uint32_t succ) { return succ < blocks.size() && blocks[succ].lpHead == taken; });
        if (other == block.successors.end() || end == block.successors.end() || blocks[*other].predecessors.size() < 2)
            return false;
        if (liveIn.empty())
            computeLiveness(nullptr);
        const uint8_t reg = block.lpTail->operands[0].value.reg;
        // `x or 1` tests its own `x` the same way first
        const bool closesChain = std::ranges::any_of(block.predecessors, [&](const uint32_t pred) {
            const auto *test = pred < blocks.size() ? blocks[pred].lpTail : nullptr;
            return test && test->operation == block.lpTail->operation && test->operands[0].value.reg == reg && test + GetJumpOffset(test) == taken;
        });
        return !closesChain && liveIn[*end].test(reg) && !liveIn[*other].test(reg);
    };
    for (size_t id = 0; id < blocks.size(); ++id) {
        auto &block = blocks[id];
        // a block the dataflow never enters still settles a test on its own constants; left standing, it reads as a live
        // latch of a loop its header always leaves
        if (!in[id] && !testsConstants(block) && !testsFixed(block))
            continue;
        const bool stateTest = in[id] && m_dispatchStates.contains(func.lpLiftedFunction) && testsAmong(block, stateRegisters);
        // a branch constants settle is still code the program holds: unasked, only one that keeps the graph from having a structure goes
        const bool gated = irreducible || stateTest ||
                           (m_optimizing && (testsScratch(block) || (in[id] && testsAmong(block, liveScratch)) || testsConstants(block) || testsFixed(block)));
        const bool handsOn = !gated && in[id] && handsLiteralOn(block);
        if (!gated && !handsOn)
            continue;
        // the compiler never folds a string comparison, so outside a threaded dispatcher's junk one is the source's own test
        const auto decision = decide(block, transfer(block, in[id] ? *in[id] : State{}), m_dispatchStates.contains(func.lpLiftedFunction));
        if (!decision || !(gated || (handsOn && *decision)))
            continue;
        if (!effective.empty())
            std::erase_if(effective[id], [&](const uint32_t succ) {
                return succ < blocks.size() && !EdgeTaken(blocks, block, succ, block.lpTail + GetJumpOffset(block.lpTail), *decision);
            });
        stateFolded |= stateTest;
        auto *branch = block.lpTail;
        if (!testsOwnLiteral(block))
            m_opaqueTests.insert(func.lpLiftedFunction);
        m_foldedTests[func.lpLiftedFunction] |= readsOf(*branch);
        if (*decision) {
            const auto jump = *JumpOperand(branch->operation);
            LiftedOperand offset = branch->operands[jump.first];
            offset.value.imm.n += jump.second;
            branch->operation = LiftedOperation::JUMP;
            branch->operands = {offset};
        } else {
            branch->operation = LiftedOperation::NOP;
            branch->operands.clear();
        }
        Explain(block, "optimize: branch operands are known constants on every path here; always {}", *decision ? "taken" : "falls through");
        changed = true;
    }

    // a loop that never runs inside a dispatcher being threaded is junk ahead of a dispatch; as a jump, the walk passes it
    if (m_threadingAllowed && stateRegisters.any())
        for (auto &block : blocks) {
            if (!in[block.dwBlockId] || !block.lpTail || block.lpTail->operation != LiftedOperation::FORNPREP)
                continue;
            auto runs = entersLoop(block, *in[block.dwBlockId]);
            // the latch's back edge feeds the prep the bounds it erased; whether the loop starts is up to the ways in
            if (!runs)
                for (const uint32_t pred : block.predecessors) {
                    if (pred >= blocks.size() || !in[pred])
                        continue;
                    if (const auto *tail = blocks[pred].lpTail; tail && tail->operation == LiftedOperation::FORNLOOP && tail + GetJumpOffset(tail) == block.lpTail)
                        continue;
                    const auto from = entersLoop(block, transfer(blocks[pred], *in[pred]));
                    if (!from || (runs && *runs != *from)) {
                        runs.reset();
                        break;
                    }
                    runs = from;
                }
            if (!runs)
                continue;
            auto *prep = block.lpTail;
            const auto [index, bias] = *JumpOperand(prep->operation);
            const auto *skip = prep + GetJumpOffset(prep);
            // a loop that always runs leaves only through its latch; a skip threaded elsewhere is a way out no run takes
            if (*runs) {
                const auto latch = std::ranges::find_if(blocks, [&](const BasicBlock &other) {
                    const auto *tail = other.lpTail;
                    return tail && tail->operation == LiftedOperation::FORNLOOP && !tail->operands.empty() && tail->operands[0].value.reg == prep->operands[0].value.reg &&
                           tail + GetJumpOffset(tail) == prep;
                });
                if (latch == blocks.end() || skip == latch->lpTail)
                    continue;
                prep->operands[index].value.imm.n = static_cast<int32_t>(latch->lpTail - prep) - bias;
                Explain(block, "optimize: this numeric for always runs on every path here; its skip lands on its own latch");
                changed = true;
                continue;
            }
            // a skip onto a latch of these registers stands for the word past it; another loop's latch is a real target
            const auto *past = skip->operation == LiftedOperation::FORNLOOP && !skip->operands.empty() && skip->operands[0].value.reg == prep->operands[0].value.reg
                                   ? skip + 1
                                   : skip;
            if (!std::ranges::any_of(blocks, [&](const BasicBlock &other) { return other.lpHead == past; }))
                continue;
            LiftedOperand offset = prep->operands[index];
            offset.value.imm.n = static_cast<int32_t>(past - prep);
            prep->operation = LiftedOperation::JUMP;
            prep->operands = {offset};
            Explain(block, "optimize: this numeric for never runs on any path here; jumps past it");
            changed = true;
        }

    // a folded dispatcher leaves its state stores dead
    if (stateFolded && !effective.empty()) {
        computeLiveness(&effective);
        for (size_t id = 0; id < blocks.size(); ++id) {
            if (!in[id] || !blocks[id].lpHead)
                continue;
            std::bitset<256> live;
            for (const uint32_t succ : effective[id])
                live |= liveIn[succ];
            for (auto *inst = blocks[id].lpTail;; --inst) {
                if (inst->operation == LiftedOperation::LOAD && definesFirst(*inst) && stateRegisters.test(inst->operands[0].value.reg) &&
                    !live.test(inst->operands[0].value.reg) && !captured.test(inst->operands[0].value.reg)) {
                    Explain(blocks[id], "optimize: R{} is a folded dispatcher's state, never read past this store", inst->operands[0].value.reg);
                    inst->operation = LiftedOperation::NOP;
                    inst->operands.clear();
                } else {
                    if (definesFirst(*inst))
                        live.reset(inst->operands[0].value.reg);
                    live |= readsOf(*inst);
                }
                if (inst == blocks[id].lpHead)
                    break;
            }
        }
    }

    threaded |= stateFolded;

    // with every test of the scratch registers gone, what computed them is dead; with some left, what the folded ones read
    if (changed && scratch.any()) {
        const bool testsLeft = std::ranges::any_of(blocks, [&](const BasicBlock &block) { return in[block.dwBlockId] && testsScratch(block); });
        const auto computed = testsLeft ? scratch & m_foldedTests[func.lpLiftedFunction] : scratch;
        // a block the constants rule out may still be laid out: what it reads before writing keeps its producers
        std::bitset<256> kept;
        const auto &code = func.lpLiftedFunction->instructions;
        const auto run = ReachedCode(code.data(), static_cast<int32_t>(code.size()));
        for (const auto &block : blocks) {
            if (in[block.dwBlockId] || !block.lpHead || !run[block.lpHead - code.data()])
                continue;
            std::bitset<256> written;
            for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                kept |= readsOf(*inst) & scratch & ~written;
                if (definesFirst(*inst))
                    written.set(inst->operands[0].value.reg);
            }
        }
        std::vector<LiftedInstruction *> reached;
        for (const auto &block : blocks)
            if (in[block.dwBlockId] && block.lpHead) {
                for (auto *cursor = block.lpHead; cursor <= block.lpTail; ++cursor) {
                    reached.push_back(cursor);
                    // these stay: what they ask may be no table
                    if (asksTable(cursor->operation))
                        kept |= readsOf(*cursor) & scratch;
                }
                if (isBranch(block.lpTail->operation))
                    kept |= readsOf(*block.lpTail) & scratch;
            }
        // the registers something other than a number is ever put in: arithmetic on one can fail
        std::bitset<256> mixed;
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto *cursor : reached) {
                const auto &ops = cursor->operands;
                if (cursor->operation == LiftedOperation::NOP || !definesFirst(*cursor) || mixed.test(ops[0].value.reg) || IsArithmetic(cursor->operation))
                    continue;
                const auto value = cursor->operation == LiftedOperation::LOAD && ops.size() > 1 ? immediate(ops[1]) : std::nullopt;
                if (cursor->operation == LiftedOperation::MOVE ? mixed.test(ops[1].value.reg) : !value || value->kind != Value::Kind::Number) {
                    mixed.set(ops[0].value.reg);
                    grew = true;
                }
            }
        }
        boost::unordered_flat_set<const LiftedInstruction *> failing;
        for (const auto &block : blocks) {
            if (!in[block.dwBlockId] || !block.lpHead)
                continue;
            State state = *in[block.dwBlockId];
            for (const auto *cursor = block.lpHead; cursor <= block.lpTail; ++cursor) {
                const auto counts = [&](const LiftedOperand &operand) {
                    if (operand.type == LiftedOperandType::Register && !mixed.test(operand.value.reg))
                        return true;
                    const auto value = read(state, operand);
                    return value && value->kind == Value::Kind::Number;
                };
                if (IsArithmetic(cursor->operation) && !std::all_of(cursor->operands.begin() + 1, cursor->operands.end(), counts)) {
                    failing.insert(cursor);
                    kept |= readsOf(*cursor) & scratch;
                }
                step(*cursor, state);
            }
        }
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto *cursor : reached)
                if (cursor->operation != LiftedOperation::NOP && definesFirst(*cursor) &&
                    (kept.test(cursor->operands[0].value.reg) || !computed.test(cursor->operands[0].value.reg))) {
                    const auto sources = readsOf(*cursor) & scratch & ~kept;
                    grew |= sources.any();
                    kept |= sources;
                }
        }
        for (auto *cursor : reached) {
            auto &instruction = *cursor;
            const bool plain = instruction.operation == LiftedOperation::LOAD || instruction.operation == LiftedOperation::MOVE ||
                               instruction.operation == LiftedOperation::NOT || IsSelection(instruction.operation);
            if ((plain || IsArithmetic(instruction.operation)) && definesFirst(instruction) && computed.test(instruction.operands[0].value.reg) &&
                !kept.test(instruction.operands[0].value.reg) && !failing.contains(cursor) &&
                std::ranges::all_of(instruction.operands, [&](const LiftedOperand &operand) {
                    return operand.type != LiftedOperandType::Register || scratch.test(operand.value.reg);
                })) {
                instruction.operation = LiftedOperation::NOP;
                instruction.operands.clear();
                changed = true;
            }
        }
    }
    // a definition nothing reads but tests and other such definitions, and which cannot fail, is dead once no remaining test reads it
    {
        auto &code = func.lpLiftedFunction->instructions;
        const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
        // an open operand range runs up to the top its multret producer just set, so it reads below that producer only
        const auto openFrom = [&](int32_t at) -> int32_t {
            for (int32_t pc = at - 1; pc >= 0; --pc) {
                const auto &previous = code[pc];
                if (previous.operation == LiftedOperation::NOP)
                    continue;
                const bool call = (previous.operation == LiftedOperation::CALL || previous.operation == LiftedOperation::CALLFB) && previous.operands.size() >= 3 &&
                                  previous.operands[2].value.imm.n == 0;
                const bool varargs = previous.operation == LiftedOperation::GETVARARGS && previous.operands.size() >= 2 && previous.operands[1].value.imm.n == 0;
                if ((call || varargs) && previous.operands[0].type == LiftedOperandType::Register)
                    return previous.operands[0].value.reg;
                return 256;
            }
            return 256;
        };
        const auto readsAt = [&](const LiftedInstruction &instruction) {
            std::bitset<256> reads;
            if (instruction.operands.empty() || instruction.operands[0].type != LiftedOperandType::Register)
                return readsOf(instruction);
            const int32_t base = instruction.operands[0].value.reg;
            const auto count = [&](size_t index) { return index < instruction.operands.size() ? instruction.operands[index].value.imm.n : -1; };
            const auto span = [&](int32_t from, int32_t to) {
                for (int32_t reg = (std::max)(from, 0); reg < to && reg < 256; ++reg)
                    reads.set(reg);
            };
            switch (instruction.operation) {
            case LiftedOperation::CALL:
            case LiftedOperation::CALLFB:
                span(base, count(1) > 0 ? base + count(1) : (std::max)(base + 1, openFrom(pcOf(&instruction))));
                return reads;
            case LiftedOperation::RETURN:
                span(base, count(1) > 0 ? base + count(1) - 1 : openFrom(pcOf(&instruction)));
                return reads;
            default:
                return readsOf(instruction);
            }
        };
        std::bitset<256> junk, live;
        junk.set();
        // a captured register is read whenever its closure runs
        junk &= ~captured;
        for (uint32_t reg = 0; reg < func.lpLiftedFunction->numparams && reg < 256; ++reg)
            junk.reset(reg);
        struct Definition {
            LiftedInstruction *instruction;
            std::bitset<256> reads;
        };
        std::vector<Definition> droppable;
        for (auto &block : blocks) {
            if (!block.lpHead)
                continue;
            if (!in[block.dwBlockId]) {
                // a block the constants rule out may still be laid out: what it reads before writing stays
                std::bitset<256> written;
                for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                    live |= readsAt(*inst) & ~written;
                    if (definesFirst(*inst))
                        written.set(inst->operands[0].value.reg);
                }
                continue;
            }
            State state = *in[block.dwBlockId];
            for (auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                const auto reads = readsAt(*inst);
                if (inst == block.lpTail && isBranch(inst->operation)) {
                    live |= reads;
                    break;
                }
                const auto &ops = inst->operands;
                bool safe = false;
                if (definesFirst(*inst)) {
                    switch (inst->operation) {
                    case LiftedOperation::LOAD:
                        safe = ops.size() >= 2 && ops[1].type != LiftedOperandType::Register;
                        break;
                    case LiftedOperation::MOVE:
                    case LiftedOperation::NOT:
                    case LiftedOperation::NEWTABLE:
                    case LiftedOperation::DUPTABLE:
                        safe = true;
                        break;
                    case LiftedOperation::LENGTH:
                    case LiftedOperation::GETTABLEN:
                        safe = ops.size() >= 2 && tableOf(state, ops[1]);
                        break;
                    default:
                        safe = IsSelection(inst->operation) ||
                               (IsArithmetic(inst->operation) && std::all_of(ops.begin() + 1, ops.end(), [&](const LiftedOperand &operand) {
                                    const auto value = read(state, operand);
                                    return value && value->kind == Value::Kind::Number;
                                }));
                        break;
                    }
                }
                if (safe)
                    droppable.push_back({inst, reads});
                else
                    junk &= ~reads;
                step(*inst, state);
            }
        }
        auto seeds = m_foldedTests[func.lpLiftedFunction];
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto &[instruction, reads] : droppable)
                if (seeds.test(instruction->operands[0].value.reg) && (reads & ~seeds).any()) {
                    seeds |= reads;
                    grew = true;
                }
        }
        const auto dropped = seeds & junk;
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto &[instruction, reads] : droppable) {
                const uint8_t reg = instruction->operands[0].value.reg;
                if ((live.test(reg) || !dropped.test(reg)) && (reads & ~live).any()) {
                    live |= reads;
                    grew = true;
                }
            }
        }
        for (const auto &[instruction, reads] : droppable) {
            const uint8_t reg = instruction->operands[0].value.reg;
            if (dropped.test(reg) && !live.test(reg)) {
                instruction->operation = LiftedOperation::NOP;
                instruction->operands.clear();
                changed = true;
            }
        }
    }
    if (!changed && !splits.empty() && SplitStateBodies(func, splits)) {
        m_flattened = threaded = true;
        return true;
    }
    return changed;
}

// Appends a copy of `region` whose jumps between copied blocks stay inside the copy; returns where each copied word went.
static std::unordered_map<int32_t, int32_t>
AppendRegionCopy(const std::vector<BasicBlock> &blocks, const LiftedInstruction *stream, int32_t size, std::vector<uint32_t> region, AppendedCopies &copies) {
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - stream); };
    const auto fallsThrough = [](LiftedOperation operation) {
        return operation != LiftedOperation::JUMP && operation != LiftedOperation::LOADNJUMP && operation != LiftedOperation::RETURN;
    };
    auto &appended = copies.instructions;
    auto &origin = copies.origin;
    std::ranges::sort(region, {}, [&](uint32_t id) { return blocks[id].lpHead; });
    std::unordered_map<int32_t, int32_t> copyOf;
    const size_t first = appended.size();
    std::vector<std::pair<size_t, int32_t>> glue; // appended index, original target
    for (size_t index = 0; index < region.size(); ++index) {
        const auto &block = blocks[region[index]];
        if (!block.lpHead)
            continue;
        for (auto *instruction = block.lpHead; instruction <= block.lpTail; ++instruction) {
            copyOf[pcOf(instruction)] = size + static_cast<int32_t>(appended.size());
            appended.push_back(*instruction);
            origin.push_back(pcOf(instruction));
        }
        const int32_t next = pcOf(block.lpTail) + 1;
        const bool adjacent = index + 1 < region.size() && blocks[region[index + 1]].lpHead && pcOf(blocks[region[index + 1]].lpHead) == next;
        if (fallsThrough(block.lpTail->operation) && !adjacent) {
            LiftedOperand offset{};
            offset.type = LiftedOperandType::ImmediateInteger;
            glue.emplace_back(appended.size(), next);
            appended.push_back(LiftedInstruction{LiftedOperation::JUMP, 0, {offset}});
            origin.push_back(-1);
        }
    }
    const auto mapped = [&](int32_t target) {
        const auto it = copyOf.find(target);
        return it == copyOf.end() ? target : it->second;
    };
    for (size_t index = first; index < appended.size(); ++index) {
        auto &instruction = appended[index];
        const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        if (!jump || instruction.operands.size() <= jump->first)
            continue;
        const auto at = size + static_cast<int32_t>(index);
        const auto glued = std::ranges::find(glue, index, &std::pair<size_t, int32_t>::first);
        PointJumpAt(instruction, at, mapped(glued != glue.end() ? glued->second : JumpTargetOf(instruction, origin[index])));
    }
    return copyOf;
}

// Moves appended copies into the stream, carrying each copied word's line, inline origin, recovered call and closes.
static void CommitRegionCopies(LiftedFunction &lifted, int32_t size, AppendedCopies &copies) {
    auto &origin = copies.origin;
    const auto extend = [&](std::vector<int32_t> &table) {
        if (table.size() != static_cast<size_t>(size))
            return;
        for (const int32_t source : origin)
            table.push_back(source < 0 ? -1 : table[source]);
    };
    extend(lifted.inlineOrigin);
    extend(lifted.recoveredCallAt);
    std::vector<int32_t> lineOrigin(static_cast<size_t>(size));
    std::iota(lineOrigin.begin(), lineOrigin.end(), 0);
    lineOrigin.insert(lineOrigin.end(), origin.begin(), origin.end());
    ReencodeLines(*lifted.lpDeserialized, lineOrigin, size);
    auto closes = lifted.upvalueCloses;
    std::ranges::stable_sort(closes, {}, [](const auto &close) { return close.first; });
    for (size_t index = 0; index < origin.size(); ++index)
        for (const auto &[pc, reg] : std::ranges::equal_range(closes, origin[index], {}, [](const auto &close) { return close.first; }))
            lifted.upvalueCloses.emplace_back(size + static_cast<int32_t>(index), reg);
    std::ranges::sort(lifted.upvalueCloses);
    for (size_t index = 0; index < copies.instructions.size(); ++index)
        copies.instructions[index].instructionIndex = size + static_cast<int32_t>(index);
    lifted.instructions.insert(lifted.instructions.end(), std::make_move_iterator(copies.instructions.begin()), std::make_move_iterator(copies.instructions.end()));
}

// A state body entered both by its dispatch arm and by a threaded jump has no structured form. The jump gets a copy of
// everything the body reaches inside the dispatch loop, appended past the end, so every copy has a single entry.
bool ControlFlowAnalyzer::SplitStateBodies(AnalyzedFunction &func, const std::vector<std::pair<uint32_t, uint32_t>> &splits) {
    auto *lifted = func.lpLiftedFunction;
    auto &instructions = lifted->instructions;
    auto &blocks = func.basicBlocks;
    const auto size = static_cast<int32_t>(instructions.size());
    const size_t budget = lifted->lpDeserialized->instructions.size() * 3 / 2 + 256;
    constexpr size_t regionBudget = 128;
    const auto dominators = ImmediateDominators(func);
    const auto idom = [&](int32_t block) { return DominatorOf(dominators, block); };
    const DominatorIntervals intervals(dominators);
    const auto dominates = [&](int32_t ancestor, int32_t block) { return intervals.Dominates(ancestor, block); };
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - instructions.data()); };

    AppendedCopies copies;
    std::vector<std::pair<int32_t, int32_t>> redirects;
    boost::unordered_flat_set<uint32_t> rerouted;
    std::vector<uint32_t> inRegion(blocks.size(), 0);
    uint32_t regionEpoch = 0;
    for (const auto &[fromId, targetId] : splits) {
        if (!rerouted.insert(fromId).second || !DominatorReached(dominators, static_cast<int32_t>(targetId)))
            continue;
        std::vector<uint32_t> region;
        std::vector<uint32_t> pending;
        size_t words = 0;
        bool loopsBack = false;
        // the dispatch loop's head: the nearest dominator of body and jump whose back edge the body runs into; a loop
        // nested above the body in the same arm (a dead `for`) does not hold it
        for (int32_t head = idom(static_cast<int32_t>(targetId)); head != -1 && !loopsBack; head = idom(head)) {
            if (!dominates(head, static_cast<int32_t>(fromId)) ||
                std::ranges::none_of(blocks[head].predecessors, [&](uint32_t pred) { return dominates(head, static_cast<int32_t>(pred)); }))
                continue;
            // a counted loop ends its passes in one place, which every copy shares
            const auto endsPass = [&](uint32_t id) {
                const auto *tail = blocks[id].lpTail;
                return tail && (tail->operation == LiftedOperation::FORNLOOP || tail->operation == LiftedOperation::FORGLOOP) &&
                       std::ranges::contains(blocks[id].successors, static_cast<uint32_t>(head));
            };
            if (endsPass(targetId))
                break;
            ++regionEpoch;
            region.clear();
            pending.assign(1, targetId);
            inRegion[targetId] = regionEpoch;
            words = 0;
            while (!pending.empty() && words <= regionBudget) {
                const uint32_t id = pending.back();
                pending.pop_back();
                region.push_back(id);
                if (blocks[id].lpHead)
                    words += static_cast<size_t>(blocks[id].lpTail - blocks[id].lpHead) + 2;
                for (const uint32_t succ : blocks[id].successors)
                    if (static_cast<int32_t>(succ) == head || (succ < blocks.size() && endsPass(succ)))
                        loopsBack = true;
                    else if (succ < blocks.size() && inRegion[succ] != regionEpoch && dominates(head, static_cast<int32_t>(succ))) {
                        inRegion[succ] = regionEpoch;
                        pending.push_back(succ);
                    }
            }
        }
        // a state body runs back into the dispatch; a block the loop only leaves through is its exit, shared on purpose
        if (!loopsBack || !pending.empty() || words > regionBudget || static_cast<size_t>(size) + copies.instructions.size() + words > budget)
            continue;
        if (!JumpOperand(blocks[fromId].lpTail->operation))
            continue;
        const auto copyOf = AppendRegionCopy(blocks, instructions.data(), size, std::move(region), copies);
        redirects.emplace_back(pcOf(blocks[fromId].lpTail), copyOf.at(pcOf(blocks[targetId].lpHead)));
        Explain(blocks[fromId], "optimize: this threaded JUMP enters a state body its dispatch arm also enters; given a copy of its own");
    }
    if (redirects.empty())
        return false;
    ProvenEdit edit(func);
    edit.Begin();
    for (const auto &[jumpAt, copy] : redirects)
        PointJumpAt(instructions[jumpAt], jumpAt, copy);
    CommitRegionCopies(*lifted, size, copies);
    return edit.Holds();
}

// Whether running from `a` and from `b` executes the same instructions down equivalent paths, however the code is laid out.
static bool RunsAlike(const LiftedFunction &lifted, int32_t a, int32_t b) {
    const Fission::ProgramComparison::Program program{lifted.instructions, lifted.upvalueCloses, lifted.lpDeserialized->constants};
    return Fission::ProgramComparison{program, program}.RunsAlike(a, b);
}

// A loop can hold copies of its own header, or be entered through one: a test peeled or unrolled out of it. A copy that
// runs exactly what the header runs becomes a jump there, so each pass starts at one block. Returns where the copy was; the
// copies in `apart` stay. In a graph with `tangled` loops, two copies of one test become one: a loop entered at both arms of
// its own first test, peeled, has that test for a header again.
static std::optional<int32_t> JoinHeaderCopies(AnalyzedFunction &func, const boost::unordered_flat_set<int32_t> &apart, bool tangled) {
    auto &code = func.lpLiftedFunction->instructions;
    const auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return std::nullopt;
    const auto size = static_cast<int32_t>(code.size());
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    const auto loopOp = [](LiftedOperation operation) {
        return operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT ||
               operation == LiftedOperation::FORGPREP_NEXT || operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP;
    };
    std::vector<uint8_t> state(blocks.size(), 0), counted(blocks.size(), 0); // state: 0 unseen, 1 on the DFS stack, 2 done
    std::vector<uint32_t> headers;
    std::vector<std::vector<uint32_t>> latches(blocks.size());
    std::vector<std::pair<uint32_t, size_t>> stack{{0, 0}};
    state[0] = 1;
    while (!stack.empty()) {
        auto &[id, next] = stack.back();
        if (next == blocks[id].successors.size()) {
            state[id] = 2;
            stack.pop_back();
            continue;
        }
        const uint32_t succ = blocks[id].successors[next++];
        if (succ >= blocks.size() || !blocks[succ].lpHead)
            continue;
        // the block after a loop instruction belongs to that loop's own shape
        if (blocks[id].lpTail && loopOp(blocks[id].lpTail->operation))
            counted[succ] = 1;
        if (state[succ] == 1) {
            if (latches[succ].empty())
                headers.push_back(succ);
            latches[succ].push_back(id);
        }
        if (state[succ] == 0) {
            state[succ] = 1;
            stack.emplace_back(succ, 0);
        }
    }
    if (headers.empty())
        return std::nullopt;
    // equal for an instruction and its copy; a test and its negation differ in the operation alone, so that is left out
    const auto key = [&](const LiftedInstruction &instruction) {
        const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        size_t hash = jump ? 0 : static_cast<size_t>(instruction.operation) + 1;
        for (size_t index = 0; index < instruction.operands.size(); ++index)
            if (const auto &operand = instruction.operands[index]; !jump || (index != jump->first && operand.type != LiftedOperandType::ImmediateBool)) {
                boost::hash_combine(hash, static_cast<int>(operand.type));
                boost::hash_combine(hash, operand.Payload());
            }
        return hash;
    };
    const auto runs = [](const LiftedInstruction &instruction) {
        return instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::JUMP;
    };
    boost::unordered_flat_map<size_t, std::vector<int32_t>> places;
    for (const auto &block : blocks)
        if (state[block.dwBlockId] && block.lpHead)
            for (int32_t pc = pcOf(block.lpHead); pc <= pcOf(block.lpTail); ++pc)
                if (runs(code[pc]) && !apart.contains(pc) && !(counted[block.dwBlockId] && pc == pcOf(block.lpHead)))
                    places[key(code[pc])].push_back(pc);
    constexpr size_t kPlaces = 64;
    for (const uint32_t id : headers) {
        int32_t head = pcOf(blocks[id].lpHead);
        while (head < pcOf(blocks[id].lpTail) && code[head].operation == LiftedOperation::NOP)
            ++head;
        // a loop entered again by an outer one is prepared ahead of each way in; the outer loop starts at the setup they share
        const bool prepared = code[head].operation == LiftedOperation::FORNPREP || code[head].operation == LiftedOperation::FORGPREP ||
                              code[head].operation == LiftedOperation::FORGPREP_INEXT || code[head].operation == LiftedOperation::FORGPREP_NEXT;
        if (prepared || latches[id].size() > 1) {
            const LiftedInstruction *first = nullptr;
            const LiftedInstruction *firstHead = nullptr;
            auto ways = blocks[id].predecessors;
            const auto back = std::ranges::stable_partition(ways, [&](uint32_t pred) { return !std::ranges::contains(latches[id], pred); });
            if (!prepared && (back.begin() == ways.begin() || std::ranges::distance(ways.begin(), back.begin()) > 1))
                ways.clear();
            for (uint32_t pred : ways) {
                for (int hops = 0; hops < 8 && pred < blocks.size() && blocks[pred].lpHead == blocks[pred].lpTail && blocks[pred].lpTail &&
                                   blocks[pred].lpTail->operation == LiftedOperation::JUMP && blocks[pred].predecessors.size() == 1;
                     ++hops)
                    pred = blocks[pred].predecessors.front();
                if (pred >= blocks.size() || !state[pred] || blocks[pred].successors.size() != 1 || !blocks[pred].lpTail)
                    continue;
                const auto *tail = blocks[pred].lpTail - (blocks[pred].lpTail->operation == LiftedOperation::JUMP ? 1 : 0);
                if (!first) {
                    first = tail;
                    firstHead = blocks[pred].lpHead;
                    continue;
                }
                const auto *shared = first, *own = tail;
                int32_t from = -1, to = -1;
                while (shared >= firstHead && own >= blocks[pred].lpHead) {
                    if (shared->operation == LiftedOperation::NOP)
                        --shared;
                    else if (own->operation == LiftedOperation::NOP)
                        --own;
                    else if (SameInstruction(*shared, *own)) {
                        from = pcOf(own--);
                        to = pcOf(shared--);
                    } else
                        break;
                }
                if (from < 0 || apart.contains(from))
                    continue;
                code[from].operation = LiftedOperation::JUMP;
                code[from].operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
                PointJumpAt(code[from], from, to);
                return from;
            }
        }
        if (counted[id] || !runs(code[head]))
            continue;
        for (const int32_t copy : places[key(code[head])] | std::views::take(kPlaces)) {
            if (copy == head || copy >= size || !RunsAlike(*func.lpLiftedFunction, head, copy))
                continue;
            code[copy].operation = LiftedOperation::JUMP;
            code[copy].operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
            PointJumpAt(code[copy], copy, head);
            return copy;
        }
    }
    // likewise the tests a pass ends with, which only choose between another pass and leaving
    for (const uint32_t id : headers) {
        std::vector<uint8_t> body(blocks.size(), 0);
        body[id] = 1;
        std::vector<uint32_t> order, pending = latches[id];
        while (!pending.empty()) {
            const uint32_t current = pending.back();
            pending.pop_back();
            if (std::exchange(body[current], 1))
                continue;
            order.push_back(current);
            for (const uint32_t pred : blocks[current].predecessors)
                if (pred < blocks.size() && state[pred])
                    pending.push_back(pred);
        }
        if (body[0] && id != 0)
            continue;
        std::vector<uint8_t> decides(blocks.size(), 0);
        for (bool grew = true; grew;) {
            grew = false;
            for (const uint32_t current : order) {
                const auto &block = blocks[current];
                if (decides[current] || !block.lpTail || loopOp(block.lpTail->operation) ||
                    (block.successors.size() != 2 && std::any_of(block.lpHead, block.lpTail + 1, runs)) ||
                    !std::ranges::all_of(block.successors, [&](uint32_t succ) { return succ == id || !body[succ] || decides[succ]; }))
                    continue;
                decides[current] = 1;
                grew = true;
            }
        }
        for (const uint32_t current : order) {
            if (!decides[current] || blocks[current].successors.size() != 2)
                continue;
            int32_t head = pcOf(blocks[current].lpHead);
            while (head < pcOf(blocks[current].lpTail) && !runs(code[head]))
                ++head;
            for (const int32_t copy : places[key(code[head])] | std::views::take(kPlaces)) {
                const auto within = std::ranges::find_if(order, [&](uint32_t other) { return pcOf(blocks[other].lpHead) <= copy && copy <= pcOf(blocks[other].lpTail); });
                if (copy == head || within == order.end() || *within == current || !RunsAlike(*func.lpLiftedFunction, head, copy))
                    continue;
                code[copy].operation = LiftedOperation::JUMP;
                code[copy].operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
                PointJumpAt(code[copy], copy, head);
                return copy;
            }
        }
    }
    if (!tangled)
        return std::nullopt;
    const auto lands = [&](uint32_t id) {
        for (int hops = 0; hops < 8 && id < blocks.size() && blocks[id].lpHead && blocks[id].successors.size() == 1 &&
                           std::none_of(blocks[id].lpHead, blocks[id].lpTail + 1, runs);
             ++hops)
            id = blocks[id].successors.front();
        return id;
    };
    boost::unordered_flat_map<uint64_t, std::vector<uint32_t>> tests;
    for (const auto &block : blocks) {
        if (!state[block.dwBlockId] || !block.lpTail || block.successors.size() != 2 || loopOp(block.lpTail->operation))
            continue;
        const auto [low, high] = std::minmax({lands(block.successors[0]), lands(block.successors[1])});
        auto &alike = tests[static_cast<uint64_t>(low) << 32 | high];
        const int32_t tail = pcOf(block.lpTail);
        for (const uint32_t other : alike) {
            int32_t to = pcOf(blocks[other].lpTail), from = tail;
            if (!RunsAlike(*func.lpLiftedFunction, to, from))
                continue;
            for (int32_t x = to - 1, y = from - 1; x >= pcOf(blocks[other].lpHead) && y >= pcOf(block.lpHead);) {
                if (!runs(code[x]))
                    --x;
                else if (!runs(code[y]))
                    --y;
                else if (SameInstruction(code[x], code[y])) {
                    to = x--;
                    from = y--;
                } else
                    break;
            }
            if (apart.contains(from))
                continue;
            code[from].operation = LiftedOperation::JUMP;
            code[from].operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
            PointJumpAt(code[from], from, to);
            return from;
        }
        if (alike.size() < kPlaces)
            alike.push_back(block.dwBlockId);
    }
    return std::nullopt;
}

struct FlagLanding {
    int32_t landing;
    uint32_t test;
    std::optional<uint32_t> chooser;
};

// A jump to a block that only tests a flag, ending a chain that sets the flag to a constant, lands where the test
// sends that constant; `chooser` is the block whose branch picked the chain.
static std::optional<FlagLanding> LandingPastFlagTest(const AnalyzedFunction &func, const std::vector<int32_t> &blockAt, const BasicBlock &from) {
    const auto &code = func.lpLiftedFunction->instructions;
    const auto &blocks = func.basicBlocks;
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    if (!from.lpTail || from.lpTail->operation != LiftedOperation::JUMP)
        return std::nullopt;
    const int32_t target = JumpTargetOf(*from.lpTail, pcOf(from.lpTail));
    if (target < 0 || target >= static_cast<int32_t>(blockAt.size()) || blockAt[target] < 0 || blocks[blockAt[target]].lpHead != &code[target])
        return std::nullopt;
    const auto &header = blocks[blockAt[target]];
    const auto &test = *header.lpTail;
    if ((test.operation != LiftedOperation::JUMPIF && test.operation != LiftedOperation::JUMPIFNOT) || test.operands.empty() ||
        test.operands[0].type != LiftedOperandType::Register ||
        std::any_of<const LiftedInstruction *>(header.lpHead, header.lpTail, [](const LiftedInstruction &inst) { return inst.operation != LiftedOperation::NOP; }))
        return std::nullopt;
    const uint8_t flag = test.operands[0].value.reg;
    const auto writes = [&](const LiftedInstruction &instruction) {
        const auto &ops = instruction.operands;
        if (((instruction.operation == LiftedOperation::CALL || instruction.operation == LiftedOperation::CALLFB) && ops.size() > 2 && ops[2].value.imm.n == 0) ||
            (instruction.operation == LiftedOperation::GETVARARGS && ops.size() > 1 && ops[1].value.imm.n == 0))
            return ops[0].value.reg <= flag;
        for (size_t index = 0; index < ops.size(); ++index)
            if (const AccessType access = SSABuilder::GetRegisterAccess(instruction, index);
                ops[index].type == LiftedOperandType::Register && ops[index].value.reg == flag && (access == AccessType::Write || access == AccessType::ReadWrite))
                return true;
        return std::ranges::contains(SSABuilder::GetImplicitDefinitions(instruction), static_cast<int>(flag));
    };
    std::optional<bool> truthy;
    const BasicBlock *walk = &from;
    for (int depth = 0; depth < 8; ++depth) {
        bool stop = false;
        for (const auto *inst = walk->lpTail; !stop && inst >= walk->lpHead; --inst) {
            if (!writes(*inst))
                continue;
            stop = true;
            if (inst->operation == LiftedOperation::LOAD && inst->operands.size() >= 2) {
                if (inst->operands[1].type == LiftedOperandType::ImmediateBool)
                    truthy = inst->operands[1].value.imm.b;
                else if (inst->operands[1].type == LiftedOperandType::ImmediateNil)
                    truthy = false;
            }
        }
        if (stop || walk->predecessors.size() != 1 || walk->predecessors.front() >= blocks.size() || blocks[walk->predecessors.front()].successors.size() != 1)
            break;
        walk = &blocks[walk->predecessors.front()];
    }
    if (!truthy || walk == &header || SharedCells(func.lpLiftedFunction->instructions).test(flag))
        return std::nullopt;
    const int32_t testAt = pcOf(&test);
    return FlagLanding{*truthy == (test.operation == LiftedOperation::JUMPIF) ? JumpTargetOf(test, testAt) : testAt + 1, header.dwBlockId,
                       walk->predecessors.size() == 1 ? std::optional{walk->predecessors.front()} : std::nullopt};
}

// A header entered again by several back edges, some conditional, has no `repeat` form: a `continue` there would run
// the one `until` test. Each conditional back edge branches to an appended jump back instead, so every latch is plain.
static bool RouteConditionalLatches(AnalyzedFunction &func) {
    auto *lifted = func.lpLiftedFunction;
    auto &code = lifted->instructions;
    const auto &blocks = func.basicBlocks;
    const auto size = static_cast<int32_t>(code.size());
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    const auto conditional = [](LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPXEQK:
            return true;
        default:
            return false;
        }
    };
    AppendedCopies copies;
    ProvenEdit edit(func);
    for (const auto &header : blocks) {
        if (!header.lpHead || !DominatorReached(dominators, header.dwBlockId))
            continue;
        const int32_t head = pcOf(header.lpHead);
        std::vector<int32_t> routed;
        size_t backEdges = 0;
        for (const uint32_t pred : header.predecessors) {
            if (pred >= blocks.size() || !blocks[pred].lpTail || !intervals.Dominates(static_cast<int32_t>(header.dwBlockId), static_cast<int32_t>(pred)))
                continue;
            ++backEdges;
            const auto *tail = blocks[pred].lpTail;
            if (!conditional(tail->operation) || JumpTargetOf(*tail, pcOf(tail)) != head)
                continue;
            // a repeat nested in a loop that shares its header leaves into the outer latch; only a latch whose other way
            // never comes back is one of several latches of the same loop
            std::vector<bool> seen(blocks.size(), false);
            std::vector<uint32_t> pending;
            for (const uint32_t succ : blocks[pred].successors)
                if (succ != header.dwBlockId && succ < blocks.size())
                    pending.push_back(succ);
            bool returns = false;
            while (!pending.empty() && !returns) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (seen[id])
                    continue;
                seen[id] = true;
                for (const uint32_t succ : blocks[id].successors)
                    if (succ == header.dwBlockId)
                        returns = true;
                    else if (succ < blocks.size() && !seen[succ])
                        pending.push_back(succ);
            }
            if (!returns)
                routed.push_back(pcOf(tail));
        }
        if (backEdges < 2)
            continue;
        for (const int32_t at : routed) {
            LiftedOperand offset{};
            offset.type = LiftedOperandType::ImmediateInteger;
            LiftedOperand back{};
            back.type = LiftedOperandType::ImmediateBool;
            back.value.imm.b = true;
            const int32_t stub = size + static_cast<int32_t>(copies.instructions.size());
            auto &jump = copies.instructions.emplace_back(LiftedInstruction{LiftedOperation::JUMP, 0, {offset, back}});
            copies.origin.push_back(-1);
            PointJumpAt(jump, stub, head);
            edit.Begin();
            PointJumpAt(code[at], at, stub);
        }
    }
    if (copies.instructions.empty())
        return false;
    CommitRegionCopies(*lifted, size, copies);
    return edit.Holds();
}

// An inner loop left by setting a flag and jumping back to the outer header that tests it: the jump goes where that
// test sends the flag's value, so the inner loop breaks out instead of continuing the outer one through the flag.
static bool ThreadFlagLatches(AnalyzedFunction &func) {
    auto &code = func.lpLiftedFunction->instructions;
    const auto &blocks = func.basicBlocks;
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    const auto dominates = [&](uint32_t ancestor, uint32_t block) { return intervals.Dominates(static_cast<int32_t>(ancestor), static_cast<int32_t>(block)); };
    std::vector<int32_t> blockAt(code.size(), -1);
    for (const auto &block : blocks)
        if (block.lpHead && DominatorReached(dominators, block.dwBlockId))
            blockAt[pcOf(block.lpHead)] = static_cast<int32_t>(block.dwBlockId);
    // whether `from` gets back to `header` without passing `avoid`
    const auto loopsTo = [&](uint32_t from, uint32_t header, uint32_t avoid) {
        std::vector<bool> seen(blocks.size(), false);
        std::vector<uint32_t> pending{from};
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            for (const uint32_t succ : blocks[id].successors) {
                if (succ == header)
                    return true;
                if (succ < blocks.size() && succ != avoid && !seen[succ] && dominates(header, succ)) {
                    seen[succ] = true;
                    pending.push_back(succ);
                }
            }
        }
        return false;
    };

    bool changed = false;
    for (const auto &from : blocks) {
        if (!DominatorReached(dominators, from.dwBlockId))
            continue;
        const auto landing = LandingPastFlagTest(func, blockAt, from);
        if (!landing || !landing->chooser || !dominates(landing->test, from.dwBlockId))
            continue;
        // the block that chose this path sits in a loop nested inside the header's
        bool nested = false;
        for (int32_t inner = DominatorOf(dominators, *landing->chooser); inner >= 0 && static_cast<uint32_t>(inner) != landing->test && !nested;
             inner = DominatorOf(dominators, inner))
            nested = dominates(landing->test, static_cast<uint32_t>(inner)) && loopsTo(*landing->chooser, static_cast<uint32_t>(inner), landing->test);
        if (!nested)
            continue;
        ProvenEdit edit(func);
        edit.Begin();
        PointJumpAt(*from.lpTail, pcOf(from.lpTail), landing->landing);
        changed |= edit.Holds();
    }
    return changed;
}

// A conditional branch often materialises its condition into a boolean register that a later block tests:
// `test -> arm sets flag true/false -> test flag`. Thread known flag values through those test blocks so
// the surrounding loops and branches see the original condition directly. With `held`, a flag an inlined body hands
// its caller stays tested there, and `held` says so. Without `written`, only such flags thread: any other is a variable
// the program tests, and threading it copies what follows the test into every arm that sets it.
static bool ThreadConstantFlagTests(AnalyzedFunction &func, bool written, bool *held) {
    auto &code = func.lpLiftedFunction->instructions;
    auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return false;
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    std::vector<int32_t> blockAt(code.size() + 1, -1);
    for (const auto &block : blocks)
        if (block.lpHead && block.bType != BlockType::Dead)
            blockAt[static_cast<size_t>(pcOf(block.lpHead))] = static_cast<int32_t>(block.dwBlockId);

    const auto writesRegister = [](const LiftedInstruction &instruction, uint8_t reg) {
        const auto &operands = instruction.operands;
        if (((instruction.operation == LiftedOperation::CALL || instruction.operation == LiftedOperation::CALLFB) && operands.size() > 2 &&
             operands[2].value.imm.n == 0) ||
            (instruction.operation == LiftedOperation::GETVARARGS && operands.size() > 1 && operands[1].value.imm.n == 0))
            return operands[0].value.reg <= reg;
        for (size_t index = 0; index < operands.size(); ++index)
            if (operands[index].type == LiftedOperandType::Register && operands[index].value.reg == reg) {
                const auto access = SSABuilder::GetRegisterAccess(instruction, index);
                if (access == AccessType::Write || access == AccessType::ReadWrite)
                    return true;
            }
        return std::ranges::contains(SSABuilder::GetImplicitDefinitions(instruction), static_cast<int>(reg));
    };
    const auto constantBoolWrite = [](const LiftedInstruction &instruction, uint8_t reg) -> std::optional<bool> {
        if ((instruction.operation != LiftedOperation::LOAD && instruction.operation != LiftedOperation::LOADNJUMP) || instruction.operands.size() < 2 ||
            instruction.operands[0].type != LiftedOperandType::Register || instruction.operands[0].value.reg != reg ||
            instruction.operands[1].type != LiftedOperandType::ImmediateBool)
            return std::nullopt;
        return instruction.operands[1].value.imm.b;
    };
    // Value of `reg` just before control leaves `predId`: scan its block, then walk a unique-predecessor chain
    // through blocks that do not write it.
    const auto valueAtPred = [&](uint32_t predId, uint8_t reg) -> std::optional<bool> {
        uint32_t currentId = predId;
        for (int hops = 0; hops < 16; ++hops) {
            if (currentId >= blocks.size())
                return std::nullopt;
            const auto &block = blocks[currentId];
            if (!block.lpHead || !block.lpTail)
                return std::nullopt;
            for (const LiftedInstruction *inst = block.lpTail; inst >= block.lpHead; --inst)
                if (writesRegister(*inst, reg))
                    return constantBoolWrite(*inst, reg);
            if (block.predecessors.size() != 1)
                return std::nullopt;
            const uint32_t next = block.predecessors.front();
            if (next >= blocks.size() || next == currentId)
                return std::nullopt;
            currentId = next;
        }
        return std::nullopt;
    };

    // each loop's blocks, by header
    std::optional<std::vector<std::vector<bool>>> loops;
    const auto findLoops = [&] {
        loops.emplace();
        const auto dominators = ImmediateDominators(func);
        const DominatorIntervals intervals(dominators);
        for (const auto &header : blocks) {
            std::vector<uint32_t> pending;
            for (const uint32_t pred : header.predecessors)
                if (pred < blocks.size() && intervals.Dominates(static_cast<int32_t>(header.dwBlockId), static_cast<int32_t>(pred)))
                    pending.push_back(pred);
            if (pending.empty())
                continue;
            std::vector<bool> body(blocks.size(), false);
            body[header.dwBlockId] = true;
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (id >= blocks.size() || body[id])
                    continue;
                body[id] = true;
                pending.insert(pending.end(), blocks[id].predecessors.begin(), blocks[id].predecessors.end());
            }
            loops->push_back(std::move(body));
        }
    };
    // a flag set on some ways out of a loop and tested behind it: jumping over the test leaves the loop to two places
    const auto splitsExit = [&](uint32_t predId, const BasicBlock &test, uint8_t reg, bool value) {
        if (!loops)
            findLoops();
        // the edges out of the loop that lead to `id` ahead of the test
        const auto exitsTo = [&](uint32_t id, const std::vector<bool> &body) {
            std::set<std::pair<uint32_t, uint32_t>> exits;
            if (body[id])
                exits.emplace(id, test.dwBlockId);
            std::vector<uint32_t> pending{id}, seen{id, test.dwBlockId};
            while (!body[id] && !pending.empty() && seen.size() < 64) {
                const uint32_t at = pending.back();
                pending.pop_back();
                for (const uint32_t from : blocks[at].predecessors) {
                    if (from >= blocks.size())
                        continue;
                    if (body[from]) {
                        exits.emplace(from, at);
                    } else if (!std::ranges::contains(seen, from)) {
                        seen.push_back(from);
                        pending.push_back(from);
                    }
                }
            }
            return exits;
        };
        return std::ranges::any_of(*loops, [&](const std::vector<bool> &body) {
            if (body[test.dwBlockId])
                return false;
            const auto exits = exitsTo(predId, body);
            return !exits.empty() && std::ranges::any_of(test.predecessors, [&](uint32_t other) {
                if (other == predId || other >= blocks.size() || valueAtPred(other, reg) == value)
                    return false;
                const auto others = exitsTo(other, body);
                return !others.empty() && others != exits;
            });
        });
    };

    std::array<size_t, 256> registerReads{};
    for (const auto &instruction : code)
        for (size_t index = 0; index < instruction.operands.size(); ++index) {
            const auto &operand = instruction.operands[index];
            if (operand.type != LiftedOperandType::Register)
                continue;
            const auto access = SSABuilder::GetRegisterAccess(instruction, index);
            if (access == AccessType::Read || access == AccessType::ReadWrite)
                ++registerReads[operand.value.reg];
        }
    const auto harmlessPrefix = [&](const LiftedInstruction &instruction) {
        switch (instruction.operation) {
        case LiftedOperation::NOP:
            return true;
        case LiftedOperation::LOAD:
        case LiftedOperation::MOVE:
        case LiftedOperation::NOT:
            return !instruction.operands.empty() && instruction.operands[0].type == LiftedOperandType::Register &&
                   registerReads[instruction.operands[0].value.reg] == 0;
        default:
            return false;
        }
    };

    const auto cells = SharedCells(func.lpLiftedFunction->instructions);
    const auto listed = [](const std::vector<int32_t> &list, int32_t pc) { return static_cast<size_t>(pc) < list.size() ? list[static_cast<size_t>(pc)] : -1; };
    // the caller's test of a call's value carries the inlined body's last line; what follows it is the caller's, or the next body's first line
    const auto testsResult = [&](int32_t pc, int32_t origin) {
        const auto &lines = func.lpLiftedFunction->inlineLine;
        int32_t next = pc + 1;
        while (next < static_cast<int32_t>(code.size()) && code[next].operation == LiftedOperation::NOP)
            ++next;
        return listed(func.lpLiftedFunction->inlineOrigin, next) != origin || listed(lines, next) < listed(lines, pc);
    };
    const auto leavesInlinedBody = [&](uint32_t predId, const LiftedInstruction *branch) {
        const auto &origins = func.lpLiftedFunction->inlineOrigin;
        const int32_t origin = predId < blocks.size() && blocks[predId].lpTail ? listed(origins, pcOf(blocks[predId].lpTail)) : -1;
        return origin >= 0 && (origin != listed(origins, pcOf(branch)) || testsResult(pcOf(branch), origin));
    };
    for (const auto &test : blocks) {
        if (!test.lpHead || !test.lpTail || test.bType == BlockType::Dead || test.bTerminator != BlockTerminator::Conditional)
            continue;
        auto *branch = test.lpTail;
        if ((branch->operation != LiftedOperation::JUMPIF && branch->operation != LiftedOperation::JUMPIFNOT) || branch->operands.empty() ||
            branch->operands[0].type != LiftedOperandType::Register)
            continue;
        bool pure = true;
        for (const LiftedInstruction *inst = test.lpHead; inst < branch; ++inst)
            if (!harmlessPrefix(*inst)) {
                pure = false;
                break;
            }
        const uint8_t reg = branch->operands[0].value.reg;
        if (!pure || test.predecessors.empty() || cells.test(reg))
            continue;
        const int32_t branchPc = pcOf(branch);
        const int32_t targetPc = JumpTargetOf(*branch, branchPc);
        if (branchPc < 0 || targetPc < 0 || targetPc >= static_cast<int32_t>(code.size()) || branchPc + 1 >= static_cast<int32_t>(code.size()))
            continue;
        const int32_t truePc = branch->operation == LiftedOperation::JUMPIF ? targetPc : branchPc + 1;
        const int32_t falsePc = branch->operation == LiftedOperation::JUMPIF ? branchPc + 1 : targetPc;
        if (blockAt[static_cast<size_t>(truePc)] < 0 || blockAt[static_cast<size_t>(falsePc)] < 0)
            continue;
        const uint32_t trueBlock = static_cast<uint32_t>(blockAt[static_cast<size_t>(truePc)]);
        const uint32_t falseBlock = static_cast<uint32_t>(blockAt[static_cast<size_t>(falsePc)]);
        const uint32_t testHeadPc = static_cast<uint32_t>(pcOf(test.lpHead));

        // A predecessor that ends in an unconditional jump to the test can jump straight to the arm its flag
        // value selects; the test block has no effects of its own.
        const auto landsOnTest = [&](int32_t pc) {
            while (pc >= 0 && pc < static_cast<int32_t>(testHeadPc) && code[pc].operation == LiftedOperation::NOP)
                ++pc;
            return pc == static_cast<int32_t>(testHeadPc);
        };
        ProvenEdit edit(func);
        for (const uint32_t predId : test.predecessors) {
            if (predId >= blocks.size())
                continue;
            const auto &pred = blocks[predId];
            if (!pred.lpTail || pred.lpTail->operation != LiftedOperation::JUMP)
                continue;
            const int32_t predPc = pcOf(pred.lpTail);
            if (predPc < 0 || !landsOnTest(JumpTargetOf(*pred.lpTail, predPc)))
                continue;
            const auto value = valueAtPred(predId, reg);
            if (!value)
                continue;
            const uint32_t destination = *value ? trueBlock : falseBlock;
            if (destination == test.dwBlockId || destination >= blocks.size() || !blocks[destination].lpHead || splitsExit(predId, test, reg, *value))
                continue;
            const bool handed = leavesInlinedBody(predId, branch);
            if (held && handed)
                *held = true;
            if (handed ? held != nullptr : !written)
                continue;
            edit.Begin();
            PointJumpAt(*pred.lpTail, predPc, pcOf(blocks[destination].lpHead));
        }
        if (edit.Begun()) {
            if (edit.Holds())
                return true;
            continue;
        }

        // When every way into the test has the same constant flag value the test itself is an unconditional
        // jump to that arm.
        std::optional<bool> known;
        bool uniform = true;
        for (const uint32_t predId : test.predecessors) {
            const auto value = valueAtPred(predId, reg);
            if (!value || (known && *known != *value)) {
                uniform = false;
                continue;
            }
            known = value;
        }
        if (!uniform || !known)
            continue;
        const uint32_t destination = *known ? trueBlock : falseBlock;
        if (destination == test.dwBlockId || destination >= blocks.size() || !blocks[destination].lpHead)
            continue;
        const bool handed = std::ranges::any_of(test.predecessors, [&](uint32_t predId) { return leavesInlinedBody(predId, branch); });
        if (held && handed)
            *held = true;
        if (handed ? held != nullptr : !written)
            continue;
        edit.Begin();
        branch->operation = LiftedOperation::JUMP;
        branch->operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
        PointJumpAt(*branch, branchPc, pcOf(blocks[destination].lpHead));
        if (edit.Holds())
            return true;
    }
    return false;
}

// Luau has no goto, so a loop entered at two blocks has no structured form. Every entry but one gets its own copy of
// what it runs before reaching the kept entry, leaving the loop entered only there.
bool ControlFlowAnalyzer::SplitIrreducibleEntries(AnalyzedFunction &func) {
    auto *lifted = func.lpLiftedFunction;
    const size_t budget = std::max<size_t>(lifted->instructions.size() * 4, 4096);
    const auto isLoopOp = [](LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGLOOP:
            return true;
        default:
            return false;
        }
    };
    const auto isLatch = [](LiftedOperation operation) { return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP; };
    // a jump back to a block that does not dominate it enters a loop somewhere other than its header
    const auto entersMidLoop = [&](const std::vector<int32_t> &dominators, std::pair<uint32_t, uint32_t> &edge) {
        const auto &blocks = func.basicBlocks;
        const DominatorIntervals intervals(dominators);
        std::vector<uint8_t> state(blocks.size(), 0);
        std::vector<std::pair<uint32_t, size_t>> stack{{0, 0}};
        state[0] = 1;
        while (!stack.empty()) {
            auto &[id, next] = stack.back();
            if (next == blocks[id].successors.size()) {
                state[id] = 2;
                stack.pop_back();
                continue;
            }
            const uint32_t succ = blocks[id].successors[next++];
            if (succ >= blocks.size())
                continue;
            if (state[succ] == 1 && !intervals.Dominates(static_cast<int32_t>(succ), static_cast<int32_t>(id))) {
                edge = {id, succ};
                return true;
            }
            if (state[succ] == 0) {
                state[succ] = 1;
                stack.emplace_back(succ, 0);
            }
        }
        return false;
    };

    std::pair<uint32_t, uint32_t> edge;
    if (func.basicBlocks.empty() || !entersMidLoop(ImmediateDominators(func), edge))
        return false;
    m_relaid.insert(lifted);
    func.basicBlocks = PartitionBlocks(lifted);
    LinkBasicBlocks(func.basicBlocks);
    // laid out with a jump into every join, each way into an entry is a jump the dispatch can point at its stub
    if (NormalizeLayout(func, true)) {
        func.basicBlocks = PartitionBlocks(lifted);
        LinkBasicBlocks(func.basicBlocks);
    }
    bool split = false;
    // the copies made here run what an entry runs, and stay apart from it
    const auto original = static_cast<int32_t>(lifted->instructions.size());
    for (int round = 0; round < 64; ++round) {
        auto &blocks = func.basicBlocks;
        auto &instructions = lifted->instructions;
        const auto dominators = ImmediateDominators(func);
        if (!entersMidLoop(dominators, edge))
            break;
        const DominatorIntervals intervals(dominators);
        const auto [from, to] = edge;
        int32_t common = DominatorOf(dominators, to);
        while (common != -1 && !intervals.Dominates(common, static_cast<int32_t>(from)))
            common = DominatorOf(dominators, common);
        if (common == -1)
            break;
        // the loop: blocks under the common dominator that the entered block both reaches and is reached from
        const auto inside = [&](uint32_t id) {
            return id < blocks.size() && static_cast<int32_t>(id) != common && intervals.Dominates(common, static_cast<int32_t>(id));
        };
        const auto sweep = [&](bool forward) {
            std::vector<uint8_t> seen(blocks.size(), 0);
            std::vector<uint32_t> pending{to};
            seen[to] = 1;
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                for (const uint32_t next : forward ? blocks[id].successors : blocks[id].predecessors)
                    if (inside(next) && !seen[next]) {
                        seen[next] = 1;
                        pending.push_back(next);
                    }
            }
            return seen;
        };
        const auto reached = sweep(true), reaching = sweep(false);
        std::vector<uint8_t> loop(blocks.size(), 0);
        std::vector<uint32_t> entries;
        for (uint32_t id = 0; id < blocks.size(); ++id)
            loop[id] = reached[id] && reaching[id];
        for (uint32_t id = 0; id < blocks.size(); ++id)
            if (loop[id] && std::ranges::any_of(blocks[id].predecessors, [&](uint32_t pred) { return !loop[pred] && DominatorReached(dominators, pred); }))
                entries.push_back(id);
        if (entries.size() < 2)
            break;

        ProvenEdit edit(func);
        // a jump in the loop to a block that only tests a flag the jump's way sets lands past the test
        bool rejoined = false;
        {
            std::vector<int32_t> headAt(instructions.size(), -1);
            for (const auto &block : blocks)
                if (block.lpHead && DominatorReached(dominators, block.dwBlockId))
                    headAt[block.lpHead - instructions.data()] = static_cast<int32_t>(block.dwBlockId);
            for (const auto &block : blocks)
                if (loop[block.dwBlockId] && DominatorReached(dominators, block.dwBlockId))
                    if (const auto landing = LandingPastFlagTest(func, headAt, block); landing && loop[landing->test]) {
                        edit.Begin();
                        PointJumpAt(*block.lpTail, static_cast<int32_t>(block.lpTail - instructions.data()), landing->landing);
                        Explain(blocks[block.dwBlockId], "structure: the flag this way sets decides B{}; jumps past its test", landing->test);
                        rejoined = true;
                    }
        }
        // a way in that runs a copy of an entry (a peeled header) is that entry: it jumps there instead
        std::vector<uint32_t> ahead;
        {
            std::vector<uint8_t> seen(blocks.size(), 0);
            std::vector<uint32_t> ring(entries.begin(), entries.end());
            for (int depth = 0; depth < 4 && !ring.empty(); ++depth) {
                std::vector<uint32_t> next;
                for (const uint32_t id : ring)
                    for (const uint32_t pred : blocks[id].predecessors)
                        if (pred < blocks.size() && !loop[pred] && !seen[pred] && blocks[pred].lpHead && DominatorReached(dominators, pred)) {
                            seen[pred] = 1;
                            next.push_back(pred);
                        }
                ahead.insert(ahead.begin(), next.begin(), next.end());
                ring = std::move(next);
            }
        }
        // the farthest copy first, so a peeled header rejoins its header rather than only its body rejoining
        for (const uint32_t id : ahead) {
            auto &head = *blocks[id].lpHead;
            const auto pc = static_cast<int32_t>(&head - instructions.data());
            if (pc >= original || head.operation == LiftedOperation::JUMP || head.operation == LiftedOperation::NOP)
                continue;
            for (const auto &block : blocks) {
                if (!loop[block.dwBlockId] || !block.lpHead)
                    continue;
                const auto at = static_cast<int32_t>(block.lpHead - instructions.data());
                if (!RunsAlike(*lifted, pc, at))
                    continue;
                edit.Begin();
                head.operation = LiftedOperation::JUMP;
                head.operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
                PointJumpAt(head, pc, at);
                Explain(blocks[id], "structure: a copy of loop block B{} runs ahead of the loop; jumps there instead", block.dwBlockId);
                rejoined = true;
                break;
            }
            if (rejoined)
                break;
        }
        if (rejoined) {
            if (!edit.Holds())
                break;
            func.basicBlocks = PartitionBlocks(lifted);
            LinkBasicBlocks(func.basicBlocks);
            split = true;
            continue;
        }

        std::vector<int32_t> blockAt(instructions.size(), -1);
        for (const auto &block : blocks)
            if (block.lpHead)
                for (const auto *instruction = block.lpHead; instruction <= block.lpTail; ++instruction)
                    blockAt[instruction - instructions.data()] = static_cast<int32_t>(block.dwBlockId);
        const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - instructions.data()); };
        const auto blockOf = [&](int32_t pc) { return pc >= 0 && static_cast<size_t>(pc) < blockAt.size() ? blockAt[pc] : -1; };
        struct Copy {
            uint32_t entry;
            std::vector<uint32_t> region;
            std::vector<int32_t> jumps;
        };
        std::optional<std::vector<Copy>> best;
        size_t bestWords = 0;
        for (const uint32_t header : entries) {
            std::vector<Copy> plan;
            size_t words = 0;
            bool feasible = true;
            for (const uint32_t entry : entries) {
                if (entry == header || !feasible)
                    continue;
                Copy copy{entry, {}, {}};
                // every way in from outside must be a jump the copy can take over
                for (const uint32_t pred : blocks[entry].predecessors) {
                    if (loop[pred] || !DominatorReached(dominators, pred))
                        continue;
                    const auto *tail = blocks[pred].lpTail;
                    const auto jump = tail ? JumpOperand(tail->operation) : std::nullopt;
                    const bool fallsIn = tail && tail->operation != LiftedOperation::JUMP && tail->operation != LiftedOperation::LOADNJUMP &&
                                         tail + 1 == blocks[entry].lpHead;
                    if (!jump || isLoopOp(tail->operation) || fallsIn || JumpTargetOf(*tail, pcOf(tail)) != pcOf(blocks[entry].lpHead)) {
                        feasible = false;
                        break;
                    }
                    copy.jumps.push_back(pcOf(tail));
                }
                std::vector<uint8_t> taken(blocks.size(), 0);
                std::vector<uint32_t> pending{entry};
                taken[entry] = 1;
                while (feasible && !pending.empty()) {
                    const uint32_t id = pending.back();
                    pending.pop_back();
                    copy.region.push_back(id);
                    if (blocks[id].lpHead)
                        words += static_cast<size_t>(blocks[id].lpTail - blocks[id].lpHead) + 2;
                    for (const uint32_t succ : blocks[id].successors)
                        if (succ != header && succ < blocks.size() && loop[succ] && !taken[succ]) {
                            taken[succ] = 1;
                            pending.push_back(succ);
                        }
                }
                // a numeric or generic for is copied whole or not at all
                for (const uint32_t id : copy.region) {
                    const auto *tail = blocks[id].lpTail;
                    if (!feasible || !tail || !isLoopOp(tail->operation))
                        continue;
                    const int32_t target = JumpTargetOf(*tail, pcOf(tail));
                    const auto copied = [&](int32_t pc) { return blockOf(pc) >= 0 && taken[blockOf(pc)]; };
                    if (isLatch(tail->operation))
                        feasible = copied(target) && copied(target - 1);
                    else
                        feasible = copied(pcOf(tail) + 1) &&
                                   ((blockOf(target) >= 0 && isLatch(instructions[target].operation) && copied(target)) ||
                                    (target > 0 && isLatch(instructions[target - 1].operation) && copied(target - 1)));
                }
                plan.push_back(std::move(copy));
            }
            if (feasible && (!best || words < bestWords)) {
                best = std::move(plan);
                bestWords = words;
            }
        }
        const auto size = static_cast<int32_t>(instructions.size());
        AppendedCopies copies;
        edit.Begin();
        if (best && instructions.size() + bestWords <= budget) {
            std::vector<std::pair<int32_t, int32_t>> redirects;
            for (auto &copy : *best) {
                const int32_t head = pcOf(blocks[copy.entry].lpHead);
                const auto copyOf = AppendRegionCopy(blocks, instructions.data(), size, std::move(copy.region), copies);
                for (const int32_t jump : copy.jumps)
                    redirects.emplace_back(jump, copyOf.at(head));
                Explain(blocks[copy.entry], "structure: a second entry into a loop; the jumps from outside get a copy of what it runs");
            }
            for (const auto &[jumpAt, copy] : redirects)
                PointJumpAt(instructions[jumpAt], jumpAt, copy);
        } else if (!DispatchLoopEntries(func, loop, entries, size, copies, blockAt)) {
            break;
        }
        CommitRegionCopies(*lifted, size, copies);
        if (!edit.Holds())
            break;
        func.basicBlocks = PartitionBlocks(lifted);
        LinkBasicBlocks(func.basicBlocks);
        split = true;
    }
    return split;
}

// The loop gets one header: a test of a fresh state register choosing the entry, which every way into an entry sets
// before jumping there. Ways from outside and from inside the loop set it in separate stubs, so only the header is shared.
bool ControlFlowAnalyzer::DispatchLoopEntries(
    AnalyzedFunction &func, const std::vector<uint8_t> &loop, const std::vector<uint32_t> &entries, int32_t size, AppendedCopies &copies,
    const std::vector<int32_t> &blockAt
) {
    auto *lifted = func.lpLiftedFunction;
    auto *deserialized = lifted->lpDeserialized;
    auto &instructions = lifted->instructions;
    auto &blocks = func.basicBlocks;
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - instructions.data()); };
    const auto isLoopOp = [](LiftedOperation operation) {
        switch (operation) {
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGLOOP:
            return true;
        default:
            return false;
        }
    };
    const auto fallsThrough = [](LiftedOperation operation) {
        return operation != LiftedOperation::JUMP && operation != LiftedOperation::LOADNJUMP && operation != LiftedOperation::RETURN;
    };
    const size_t count = entries.size();
    std::vector<uint8_t> reached(blocks.size(), 0);
    {
        std::vector<uint32_t> pending{0};
        reached[0] = 1;
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            for (const uint32_t succ : blocks[id].successors)
                if (succ < blocks.size() && !reached[succ]) {
                    reached[succ] = 1;
                    pending.push_back(succ);
                }
        }
    }
    // ways into an entry that cannot be pointed elsewhere, a fallthrough or a for's own jump, keep landing on the entry's first
    // word; that word becomes their stub, so they must all come from the same side of the loop
    std::vector<int32_t> pinned(count, -1);
    for (size_t index = 0; index < count; ++index) {
        const auto &entry = blocks[entries[index]];
        if (!entry.lpHead)
            return false;
        for (const uint32_t pred : entry.predecessors) {
            const auto *tail = blocks[pred].lpTail;
            if (!reached[pred])
                continue;
            if (!tail)
                return false;
            const bool fall = fallsThrough(tail->operation) && tail + 1 == entry.lpHead;
            const bool jumps = JumpOperand(tail->operation) && JumpTargetOf(*tail, pcOf(tail)) == pcOf(entry.lpHead);
            // a latch jumps back into its own body, which stays where its prep falls into it
            if (isLoopOp(tail->operation) && jumps && (tail->operation == LiftedOperation::FORNLOOP || tail->operation == LiftedOperation::FORGLOOP)) {
                return false;
            }
            if (!fall && !isLoopOp(tail->operation))
                continue;
            const int32_t side = loop[pred] ? 1 : 0;
            if (pinned[index] != -1 && pinned[index] != side) {
                return false;
            }
            pinned[index] = side;
        }
        if (pinned[index] != -1 && isLoopOp(entry.lpTail->operation)) {
            return false;
        }
    }
    int32_t state;
    if (const auto known = m_entryStates.find(lifted); known != m_entryStates.end())
        state = known->second;
    else if (deserialized->maxstacksize < 255)
        m_entryStates.emplace(lifted, state = deserialized->maxstacksize++);
    else
        return false;
    const auto constantOf = [&](double value) {
        for (size_t index = 0; index < deserialized->constants.size(); ++index)
            if (const auto &constant = deserialized->constants[index];
                constant.kType == LUA_TNUMBER && std::holds_alternative<LuauNumber>(constant.constantData) && std::get<LuauNumber>(constant.constantData) == value)
                return static_cast<int32_t>(index);
        LuauConstant constant(LUA_TNUMBER);
        constant.constantData = LuauNumber{value};
        deserialized->constants.push_back(std::move(constant));
        return static_cast<int32_t>(deserialized->constants.size() - 1);
    };
    const auto operand = [](LiftedOperandType type) {
        LiftedOperand value{};
        value.type = type;
        return value;
    };

    // an entry falling in from its predecessor moves to a copy; its first word becomes that predecessor's stub
    std::vector<int32_t> enter(count);
    const size_t copied = copies.instructions.size();
    for (size_t index = 0; index < count; ++index) {
        const int32_t head = pcOf(blocks[entries[index]].lpHead);
        enter[index] = pinned[index] == -1 ? head : AppendRegionCopy(blocks, instructions.data(), size, {entries[index]}, copies).at(head);
    }
    const size_t stubs = copies.instructions.size();
    const auto at = [&] { return size + static_cast<int32_t>(copies.instructions.size()); };
    // stubs: [entry][0 outside, 1 inside]
    std::vector<std::array<int32_t, 2>> stubAt(count);
    std::vector<int32_t> headerJumps;
    for (size_t index = 0; index < count; ++index)
        for (int side = 0; side < 2; ++side) {
            stubAt[index][side] = at();
            auto load = LiftedInstruction{LiftedOperation::LOAD, 0, {operand(LiftedOperandType::Register), operand(LiftedOperandType::ImmediateInteger)}};
            load.operands[0].value.reg = static_cast<uint8_t>(state);
            load.operands[1].value.imm.n = static_cast<int32_t>(index);
            copies.instructions.push_back(std::move(load));
            copies.origin.push_back(-1);
            headerJumps.push_back(at());
            copies.instructions.push_back(LiftedInstruction{LiftedOperation::JUMP, 0, {operand(LiftedOperandType::ImmediateInteger)}});
            copies.origin.push_back(-1);
        }
    const int32_t header = at();
    for (size_t index = 0; index + 1 < count; ++index) {
        auto test = LiftedInstruction{
            LiftedOperation::JUMPXEQK, 0,
            {operand(LiftedOperandType::Register), operand(LiftedOperandType::ImmediateInteger), operand(LiftedOperandType::ImmediateConstant),
             operand(LiftedOperandType::ImmediateBool)}
        };
        test.operands[0].value.reg = static_cast<uint8_t>(state);
        test.operands[2].value.imm.k = constantOf(static_cast<double>(index));
        test.operands[3].value.imm.b = false;
        PointJumpAt(test, at(), enter[index]);
        copies.instructions.push_back(std::move(test));
        copies.origin.push_back(-1);
        copies.instructions.push_back(LiftedInstruction{LiftedOperation::NOP, 0, {}});
        copies.origin.push_back(-1);
    }
    {
        auto last = LiftedInstruction{LiftedOperation::JUMP, 0, {operand(LiftedOperandType::ImmediateInteger)}};
        PointJumpAt(last, at(), enter[count - 1]);
        copies.instructions.push_back(std::move(last));
        copies.origin.push_back(-1);
    }
    for (const int32_t jump : headerJumps)
        PointJumpAt(copies.instructions[jump - size], jump, header);

    const auto entryAt = [&](int32_t pc) -> int32_t {
        for (size_t index = 0; index < count; ++index)
            if (pc == pcOf(blocks[entries[index]].lpHead))
                return static_cast<int32_t>(index);
        return -1;
    };
    const auto moved = [&](int32_t pc) {
        const int32_t block = pc >= 0 && pc < size ? blockAt[pc] : -1;
        return block >= 0 && std::ranges::any_of(std::views::iota(size_t{0}, count), [&](size_t index) {
                   return pinned[index] != -1 && entries[index] == static_cast<uint32_t>(block);
               });
    };
    // every jump into an entry goes through the stub of its side; the copies run inside the loop
    for (int32_t pc = 0; pc < size; ++pc) {
        auto &instruction = instructions[pc];
        const auto jump = JumpOperand(instruction.operation);
        if (!jump || instruction.operands.size() <= jump->first || moved(pc) || isLoopOp(instruction.operation))
            continue;
        if (const int32_t index = entryAt(JumpTargetOf(instruction, pc)); index != -1)
            PointJumpAt(instruction, pc, stubAt[index][blockAt[pc] >= 0 && loop[blockAt[pc]] ? 1 : 0]);
    }
    for (size_t index = copied; index < stubs; ++index) {
        auto &instruction = copies.instructions[index];
        const int32_t pc = size + static_cast<int32_t>(index);
        const auto jump = JumpOperand(instruction.operation);
        if (!jump || instruction.operands.size() <= jump->first)
            continue;
        if (const int32_t entry = entryAt(JumpTargetOf(instruction, pc)); entry != -1)
            PointJumpAt(instruction, pc, stubAt[entry][1]);
    }
    for (size_t index = 0; index < count; ++index) {
        if (pinned[index] == -1)
            continue;
        auto &entry = blocks[entries[index]];
        for (auto *instruction = entry.lpHead; instruction <= entry.lpTail; ++instruction) {
            instruction->operation = LiftedOperation::NOP;
            instruction->operands.clear();
        }
        auto *first = entry.lpHead;
        first->operation = LiftedOperation::JUMP;
        first->operands = {operand(LiftedOperandType::ImmediateInteger)};
        PointJumpAt(*first, pcOf(first), stubAt[index][pinned[index]]);
        Explain(entry, "structure: a second entry into a loop; entered through a dispatch on a state register of its own");
    }
    m_threadingUndone.insert(lifted);
    return true;
}

// `c and K1 or K2`: the fallthrough loads one constant and jumps over the taken arm, which loads another into
// the same register; nothing else enters either arm, and both meet at the instruction after the taken load.
bool ControlFlowAnalyzer::ConstantSelect(
    AnalyzedFunction &func, const BasicBlock &header, LiftedInstruction *&fallLoad, LiftedInstruction *&fallJump, LiftedInstruction *&takenLoad
) {
    auto &blocks = func.basicBlocks;
    auto *const branch = header.lpTail;
    const auto &taken = blocks[*header.ifStatementTrue];
    if (!taken.lpHead || taken.lpHead <= branch)
        return false;
    // a constant, or a copy of another register (`if c then a else b`)
    const auto constantLoad = [](const LiftedInstruction *inst) {
        if (!inst || inst->operands.size() < 2 || inst->operands[0].type != LiftedOperandType::Register)
            return false;
        const auto type = inst->operands[1].type;
        if (inst->operation == LiftedOperation::MOVE)
            return type == LiftedOperandType::Register && inst->operands[1].value.reg != inst->operands[0].value.reg;
        return inst->operation == LiftedOperation::LOAD && (type == LiftedOperandType::ImmediateNil || type == LiftedOperandType::ImmediateBool ||
                                                            type == LiftedOperandType::ImmediateInteger || type == LiftedOperandType::ImmediateConstant);
    };
    std::vector<LiftedInstruction *> fall;
    for (auto *inst = branch + 1; inst < taken.lpHead; ++inst)
        if (inst->operation != LiftedOperation::NOP)
            fall.push_back(inst);
    if (fall.size() != 2 || !constantLoad(fall[0]) || fall[1]->operation != LiftedOperation::JUMP || fall[1]->operands.empty())
        return false;
    LiftedInstruction *takenValue = nullptr;
    auto *const instructions = func.lpLiftedFunction->instructions.data();
    auto *const end = instructions + func.lpLiftedFunction->instructions.size();
    auto *joinHead = taken.lpHead;
    for (; joinHead < end; ++joinHead) {
        if (joinHead->operation == LiftedOperation::NOP)
            continue;
        if (takenValue)
            break;
        takenValue = joinHead;
    }
    if (!constantLoad(takenValue) || takenValue->operands[0].value.reg != fall[0]->operands[0].value.reg ||
        fall[1] + fall[1]->operands[0].value.imm.n != joinHead || joinHead >= end)
        return false;
    // a boolean pair is a condition's value and stays with the condition lifting; equal arms are one constant
    const auto &one = fall[0]->operands[1], &other = takenValue->operands[1];
    if ((one.type == LiftedOperandType::ImmediateBool && other.type == LiftedOperandType::ImmediateBool) ||
        (one.type == other.type && (one.type == LiftedOperandType::ImmediateNil ||
                                    (one.type == LiftedOperandType::ImmediateBool && one.value.imm.b == other.value.imm.b) ||
                                    (one.type == LiftedOperandType::ImmediateInteger && one.value.imm.n == other.value.imm.n) ||
                                    (one.type == LiftedOperandType::Register && one.value.reg == other.value.reg) ||
                                    (one.type == LiftedOperandType::ImmediateConstant && one.value.imm.k == other.value.imm.k))))
        return false;
    // only the branch and the fallthrough jump may enter the region or the join; a join that loops back is a
    // loop's exit test, whose shape the loop recovery reads
    for (const auto &block : blocks) {
        if (!block.lpHead || block.lpHead <= branch || block.lpHead > joinHead)
            continue;
        const size_t expected = block.lpHead == joinHead ? 2 : 1;
        if (block.predecessors.size() != expected)
            return false;
        const auto loopsBack = [&](uint32_t succ) {
            const auto &next = blocks[succ];
            if (next.lpHead && next.lpHead <= branch)
                return true;
            // the back edge can sit in a block of its own
            return next.lpHead == next.lpTail && next.lpTail && next.lpTail->operation == LiftedOperation::JUMP && next.successors.size() == 1 &&
                   blocks[next.successors[0]].lpHead && blocks[next.successors[0]].lpHead <= branch;
        };
        if (block.lpHead == joinHead && std::ranges::any_of(block.successors, loopsBack))
            return false;
    }
    fallLoad = fall[0];
    fallJump = fall[1];
    takenLoad = takenValue;
    return true;
}

// `b ~= nil or false` leaves the folded `false` as `JUMPXEQK b, nil, T; JUMP else; T:`, a test the
// compiler otherwise emits as one inverted branch to `else`.
bool ControlFlowAnalyzer::ThreadSkippedJumps(AnalyzedFunction &func) {
    auto &instructions = func.lpLiftedFunction->instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    const auto targetOf = [&](int32_t at) -> std::optional<int32_t> {
        const auto jump = JumpOperand(instructions[at].operation);
        if (!jump || instructions[at].operands.size() <= jump->first)
            return std::nullopt;
        const int32_t target = at + instructions[at].operands[jump->first].value.imm.n + jump->second;
        return target >= 0 && target < size ? std::optional{target} : std::nullopt;
    };
    std::vector<bool> targeted(instructions.size(), false);
    for (int32_t at = 0; at < size; ++at)
        if (const auto target = targetOf(at))
            targeted[*target] = true;
    // a CLOSEUPVALS lifts to a NOP, yet threading past it would strand the close on the other arm
    for (const auto &[index, lowest] : func.lpLiftedFunction->upvalueCloses)
        if (index >= 0 && index < size)
            targeted[index] = true;
    const auto inverse = [](LiftedOperation operation) -> std::optional<LiftedOperation> {
        switch (operation) {
        case LiftedOperation::JUMPIF:
            return LiftedOperation::JUMPIFNOT;
        case LiftedOperation::JUMPIFNOT:
            return LiftedOperation::JUMPIF;
        case LiftedOperation::JUMPIFEQ:
            return LiftedOperation::JUMPIFNOTEQ;
        case LiftedOperation::JUMPIFNOTEQ:
            return LiftedOperation::JUMPIFEQ;
        case LiftedOperation::JUMPIFLE:
            return LiftedOperation::JUMPIFNOTLE;
        case LiftedOperation::JUMPIFNOTLE:
            return LiftedOperation::JUMPIFLE;
        case LiftedOperation::JUMPIFLT:
            return LiftedOperation::JUMPIFNOTLT;
        case LiftedOperation::JUMPIFNOTLT:
            return LiftedOperation::JUMPIFLT;
        case LiftedOperation::JUMPXEQK:
            return LiftedOperation::JUMPXEQK;
        default:
            return std::nullopt;
        }
    };

    ProvenEdit edit(func);
    for (int32_t at = 0; at < size; ++at) {
        auto &branch = instructions[at];
        const auto flipped = inverse(branch.operation);
        const auto taken = flipped ? targetOf(at) : std::nullopt;
        if (!taken || *taken <= at)
            continue;
        int32_t skip = at + 1;
        while (skip < size && instructions[skip].operation == LiftedOperation::NOP && !targeted[skip])
            ++skip;
        if (skip >= size || targeted[skip] || instructions[skip].operation != LiftedOperation::JUMP)
            continue;
        const auto away = targetOf(skip);
        int32_t next = skip + 1;
        while (next < *taken && instructions[next].operation == LiftedOperation::NOP && !targeted[next])
            ++next;
        if (!away || *away <= skip || next != *taken)
            continue;
        const auto bias = JumpOperand(branch.operation)->second;
        if (branch.operation == LiftedOperation::JUMPXEQK && (branch.operands.size() < 4 || branch.operands[3].type != LiftedOperandType::ImmediateBool))
            continue;
        edit.Begin();
        if (branch.operation == LiftedOperation::JUMPXEQK) {
            branch.operands[3].value.imm.b = !branch.operands[3].value.imm.b;
        }
        branch.operation = *flipped;
        branch.operands[JumpOperand(branch.operation)->first].value.imm.n = *away - at - bias;
        // the compiler's own jump keeps its operand: an empty arm ahead of an `elseif` left through it
        instructions[skip].operation = LiftedOperation::NOP;
        if (instructions[skip].operands.size() > 1)
            instructions[skip].operands.clear();
        targeted[*away] = true;
    }
    return edit.Holds();
}

void ControlFlowAnalyzer::NoteDispatchStates(AnalyzedFunction &func) const {
    for (auto &inner : func.innerFunctions)
        NoteDispatchStates(inner);
    if (const auto found = m_dispatchStates.find(func.lpLiftedFunction); found != m_dispatchStates.end())
        func.dispatchStates = found->second;
}

std::vector<int32_t> AnalyzedFunction::IdleStates() const {
    std::vector<int32_t> idle;
    if (dispatchStates.none())
        return idle;
    auto states = dispatchStates;
    const auto &code = lpLiftedFunction->instructions;
    for (const auto &inst : code)
        if (inst.operation == LiftedOperation::CAPTURE && inst.operands.size() > 1 && inst.operands[0].value.imm.n != LCT_UPVAL)
            states.reset(inst.operands[1].value.reg);
    for (const auto &inst : code)
        if (inst.operation == LiftedOperation::LOAD && inst.operands.size() > 1 && inst.operands[1].type != LiftedOperandType::Register &&
            states.test(inst.operands[0].value.reg) && UseCount({static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion}) == 0 &&
            !IsConsumedByPhi(inst.operands[0]))
            idle.push_back(inst.instructionIndex);
    // steps from one state to the next: numbers, sums and merges of them, read by nothing but one another
    boost::unordered_flat_map<SSARef, const LiftedInstruction *, std::hash<SSARef>> steps;
    for (const auto &[made, definition] : definitionMap)
        if (states.test(made.regIndex) && definition &&
            ((definition->operation == LiftedOperation::LOAD && definition->operands.size() > 1 &&
              definition->operands[1].type != LiftedOperandType::Register) ||
             definition->operation == LiftedOperation::PHI || Arithmetic(definition->operation)))
            steps.emplace(made, definition);
    const auto isStep = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register ? steps.contains({static_cast<uint8_t>(operand.value.reg), operand.ssaVersion})
                                                           : !NonNumberConstant(*this, operand);
    };
    const auto refOf = [](const LiftedOperand &operand) { return SSARef{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}; };
    const auto readersOf = [&](const SSARef &value) {
        const auto found = users.find(value);
        return found == users.end() ? std::span<LiftedInstruction *const>{} : std::span<LiftedInstruction *const>{found->second};
    };
    const auto keep = [&](const auto &holds, const auto &onward) {
        std::vector<SSARef> gone;
        for (const auto &step : steps)
            if (!holds(step))
                gone.push_back(step.first);
        while (!gone.empty()) {
            const auto value = gone.back();
            gone.pop_back();
            const auto found = steps.find(value);
            if (found == steps.end())
                continue;
            const auto *definition = found->second;
            steps.erase(found);
            onward(value, definition, gone);
        }
    };
    keep(
        [&](const auto &step) { return std::all_of(step.second->operands.begin() + 1, step.second->operands.end(), isStep); },
        [&](const SSARef &value, const LiftedInstruction *, std::vector<SSARef> &gone) {
            for (const auto *reader : readersOf(value))
                if (!reader->operands.empty() && reader->operands[0].type == LiftedOperandType::Register)
                    gone.push_back(refOf(reader->operands[0]));
        }
    );
    keep(
        [&](const auto &step) {
            return std::ranges::all_of(readersOf(step.first), [&](const LiftedInstruction *reader) {
                return (reader->operation == LiftedOperation::PHI || Arithmetic(reader->operation)) &&
                       reader->operands[0].type == LiftedOperandType::Register && isStep(reader->operands[0]);
            });
        },
        [&](const SSARef &, const LiftedInstruction *definition, std::vector<SSARef> &gone) {
            for (size_t at = 1; at < definition->operands.size(); ++at)
                if (definition->operands[at].type == LiftedOperandType::Register)
                    gone.push_back(refOf(definition->operands[at]));
        }
    );
    for (const auto &[made, definition] : steps)
        if (definition->operation != LiftedOperation::PHI)
            idle.push_back(definition->instructionIndex);
    return idle;
}

void ControlFlowAnalyzer::OptimizeGraph(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
    if (this->ThreadSkippedJumps(func)) {
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    bool threaded = false;
    for (int round = 0; round < 64 && (round == 0 || threaded); ++round) {
        threaded = false;
        if (!this->FoldConstantBranches(func, threaded))
            break;
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    if (!m_flattened && this->ReviveConstantTerms(func)) {
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    if (this->FoldConditionValues(func)) {
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    for (int round = 0; round < 64 && this->ConvergeReturns(func); ++round) {
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    this->OptimiseGraphInternal(func.basicBlocks);
    for (auto &f : func.innerFunctions)
        this->OptimizeGraph(f);
}

bool ControlFlowAnalyzer::ReviveConstantTerms(AnalyzedFunction &func) {
    auto &instructions = func.lpLiftedFunction->instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    const auto targetOf = [&](int32_t pc) -> std::optional<int32_t> {
        const auto jump = JumpOperand(instructions[pc].operation);
        if (!jump || instructions[pc].operands.size() <= jump->first)
            return std::nullopt;
        return pc + instructions[pc].operands[jump->first].value.imm.n + jump->second;
    };
    const auto test = [](const LiftedInstruction &instruction) -> std::optional<bool> {
        switch (instruction.operation) {
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
            return false;
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
            return true;
        case LiftedOperation::JUMPXEQK:
            return instruction.operands.size() > 3 ? std::optional<bool>{!instruction.operands[3].value.imm.b} : std::nullopt;
        default:
            return std::nullopt;
        }
    };
    std::vector<int32_t> entries(size + 1, 0);
    for (int32_t pc = 0; pc < size; ++pc)
        if (const auto target = targetOf(pc); target && *target >= 0 && *target <= size)
            ++entries[*target];
    // a jump to a return is compiled as that return
    const auto leavesFor = [&](int32_t pc, int32_t target) {
        const auto &leave = instructions[pc];
        if (leave.operation != LiftedOperation::RETURN || target >= size || instructions[target].operation != LiftedOperation::RETURN)
            return leave.operation == LiftedOperation::JUMP && targetOf(pc) == target;
        return std::ranges::equal(leave.operands, instructions[target].operands, [](const LiftedOperand &a, const LiftedOperand &b) { return a.Matches(b); });
    };
    bool revived = false;
    for (int32_t pc = 1; pc + 1 < size; ++pc) {
        if (instructions[pc].operation != LiftedOperation::JUMP && instructions[pc].operation != LiftedOperation::RETURN)
            continue;
        int32_t before = pc - 1;
        while (before > 0 && instructions[before].operation == LiftedOperation::NOP)
            --before;
        const auto kind = test(instructions[before]);
        const auto target = kind ? targetOf(before) : std::nullopt;
        if (!target || *target <= pc + 1 || *target > size || !leavesFor(pc, *target))
            continue;
        // the rest of the expression is only ever reached through the constant: nothing enters it, and it leaves only to the
        // false target, or as a value past the straight code that target loads instead
        int32_t last = *target - 1;
        while (last > pc && instructions[last].operation == LiftedOperation::NOP)
            --last;
        bool closed = last > pc;
        std::optional<int32_t> beyond;
        std::vector<int32_t> internal(*target - pc, 0);
        for (int32_t at = pc + 1; at <= last && closed; ++at) {
            const auto inner = targetOf(at);
            const bool unentered = entries[at] == internal[at - pc];
            if (inner && *inner > at && *inner < *target)
                ++internal[*inner - pc];
            closed = unentered && (!inner || (*inner > at && *inner <= *target));
            if (!closed && unentered && inner && *inner > *target && *inner <= size && (!beyond || *beyond == *inner) &&
                (test(instructions[at]) || (at == last && instructions[at].operation == LiftedOperation::JUMP)))
                closed = (beyond = *inner).has_value();
        }
        if (closed && beyond)
            closed = std::ranges::none_of(std::views::iota(*target, *beyond), [&](int32_t between) {
                return targetOf(between).has_value() || instructions[between].operation == LiftedOperation::RETURN || (between > *target && entries[between] != 0);
            });
        // `if (x and false) then ... end`: statements, which can also loop and leave for anywhere
        if (!closed && !m_optimizing && last > pc) {
            std::ranges::fill(internal, 0);
            for (int32_t at = pc + 1; at < *target; ++at)
                if (const auto inner = targetOf(at); inner && *inner > pc && *inner < *target)
                    ++internal[*inner - pc];
            closed = std::ranges::all_of(std::views::iota(pc + 1, *target), [&](int32_t at) { return entries[at] == internal[at - pc]; });
        }
        if (!closed)
            continue;
        auto &jump = instructions[pc];
        jump.operation = *kind ? LiftedOperation::JUMPIF : LiftedOperation::JUMPIFNOT;
        jump.operands.resize(2);
        jump.operands[0] = {};
        jump.operands[0].type = LiftedOperandType::ImmediateBool;
        jump.operands[0].value.imm.b = *kind;
        jump.operands[1] = {};
        jump.operands[1].type = LiftedOperandType::ImmediateInteger;
        jump.operands[1].value.imm.n = *target - pc - 1;
        revived = true;
    }
    return revived;
}

void ControlFlowAnalyzer::PruneUnreachable(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
    if (this->ClearDeadJumpsIntoStraightCode(func)) {
        func.basicBlocks = this->PartitionBlocks(func.lpLiftedFunction);
        this->LinkBasicBlocks(func.basicBlocks);
    }
    this->PruneUnreachableBlocks(func.basicBlocks);
    for (auto &f : func.innerFunctions)
        this->PruneUnreachable(f);
}

// Inserts an unconditional jump after `tailIndex`, shifting later instructions and every jump target that crosses it.
static bool InsertJumpAfter(LiftedFunction &lifted, int32_t tailIndex, int32_t targetIndex) {
    auto &instructions = lifted.instructions;
    const int32_t oldSize = static_cast<int32_t>(instructions.size());
    if (tailIndex < 0 || tailIndex >= oldSize || targetIndex < 0 || targetIndex >= oldSize)
        return false;
    struct JumpSite {
        int32_t pc;
        int32_t target;
    };
    std::vector<JumpSite> sites;
    for (int32_t pc = 0; pc < oldSize; ++pc) {
        const auto &instruction = instructions[pc];
        const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
        if (!jump || instruction.operands.size() <= jump->first)
            continue;
        const int32_t target = JumpTargetOf(instruction, pc);
        if (target >= 0 && target < oldSize)
            sites.push_back({pc, target});
    }
    const int32_t at = tailIndex + 1;
    const int32_t newTarget = targetIndex + (targetIndex >= at ? 1 : 0);
    std::vector<int32_t> origin(static_cast<size_t>(oldSize) + 1);
    for (int32_t i = 0; i <= oldSize; ++i)
        origin[i] = i < at ? i : (i == at ? -1 : i - 1);
    LiftedInstruction jump{};
    jump.operation = LiftedOperation::JUMP;
    jump.instructionIndex = at;
    LiftedOperand offset{};
    offset.type = LiftedOperandType::ImmediateInteger;
    jump.operands.push_back(offset);
    instructions.insert(instructions.begin() + at, std::move(jump));
    for (const auto &site : sites) {
        const int32_t pc = site.pc + (site.pc >= at ? 1 : 0);
        const int32_t target = site.target + (site.target >= at ? 1 : 0);
        PointJumpAt(instructions[pc], pc, target);
    }
    PointJumpAt(instructions[at], at, newTarget);
    for (int32_t i = 0; i < oldSize + 1; ++i)
        instructions[i].instructionIndex = i;
    const auto insertMeta = [&](std::vector<int32_t> &table) {
        if (table.size() == static_cast<size_t>(oldSize))
            table.insert(table.begin() + at, -1);
    };
    insertMeta(lifted.inlineOrigin);
    insertMeta(lifted.inlineLine);
    insertMeta(lifted.recoveredCallAt);
    const auto shift = [&](int32_t &pc) {
        if (pc >= at && pc <= oldSize)
            ++pc;
    };
    for (auto &[pc, reg] : lifted.upvalueCloses)
        shift(pc);
    if (auto *debug = lifted.lpDeserialized) {
        for (auto &local : debug->locvars) {
            shift(local.startpc);
            shift(local.endpc);
        }
        for (auto &pc : debug->codeMovedTo)
            shift(pc);
        ReencodeLines(*debug, origin, oldSize);
    }
    return true;
}

// A list left open up to the stack's top is read by one instruction. Where several calls leave theirs to the same reader, each gets a
// copy of the code from where they meet up to it, as a source spells the reader out with each.
static bool SplitOpenReads(AnalyzedFunction &func) {
    auto &lifted = *func.lpLiftedFunction;
    auto &code = lifted.instructions;
    const auto &blocks = func.basicBlocks;
    const auto size = static_cast<int32_t>(code.size());
    std::vector<const LiftedInstruction *> reader(blocks.size(), nullptr);
    std::vector<uint8_t> passes(blocks.size(), 0), open(blocks.size(), 0);
    std::vector<uint32_t> pending;
    for (const auto &block : blocks) {
        if (!block.lpHead)
            continue;
        passes[block.dwBlockId] = 1;
        for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
            const auto read = SSABuilder::GetImplicitReads(*inst);
            if (read && read->open)
                reader[block.dwBlockId] = inst;
            if ((read && read->open) || SSABuilder::IsMultret(*inst) || inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) {
                passes[block.dwBlockId] = 0;
                break;
            }
        }
    }
    const auto dominators = ImmediateDominators(func);
    for (const auto &block : blocks) {
        if (!reader[block.dwBlockId])
            continue;
        Fission::CheckDecompileDeadline();
        boost::unordered_flat_set<uint32_t> between{block.dwBlockId}, producers;
        pending.assign(1, block.dwBlockId);
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            for (const uint32_t pred : blocks[id].predecessors)
                if (!DominatorReached(dominators, static_cast<int32_t>(pred)))
                    continue;
                else if (!passes[pred])
                    producers.insert(pred);
                else if (between.insert(pred).second)
                    pending.push_back(pred);
        }
        if (producers.size() > 1)
            for (const uint32_t id : between)
                open[id] = 1;
    }
    if (std::ranges::none_of(open, [](uint8_t it) { return it != 0; }))
        return false;
    ProvenEdit edit(func);
    AppendedCopies copies;
    for (const auto &block : blocks) {
        if (!open[block.dwBlockId])
            continue;
        const auto head = static_cast<int32_t>(block.lpHead - code.data());
        std::vector<LiftedInstruction *> jumps;
        size_t ways = 0;
        for (const uint32_t pred : block.predecessors) {
            if (!DominatorReached(dominators, static_cast<int32_t>(pred)))
                continue;
            ++ways;
            auto *tail = blocks[pred].lpTail;
            if (ControlFlowAnalyzer::JumpOperand(tail->operation) && !Fission::LoopForest::Prepares(tail->operation) && !Fission::LoopForest::EndsPass(tail->operation) &&
                Fission::JumpTargetOf(*tail, static_cast<int32_t>(tail - code.data())) == head)
                jumps.push_back(tail);
        }
        // the last way in keeps the code there is
        if (jumps.size() == ways && !jumps.empty())
            jumps.pop_back();
        auto part = block;
        if (const auto *read = reader[block.dwBlockId]) {
            // what it leaves open itself goes with the one that reads that
            for (const auto *at = read; SSABuilder::IsMultret(*read) && at < block.lpTail;)
                if (const auto next = SSABuilder::GetImplicitReads(*++at); next && next->open)
                    read = at;
            part.lpTail = code.data() + (read - code.data());
        }
        const auto length = static_cast<size_t>(part.lpTail - part.lpHead) + 2;
        if (code.size() + jumps.size() * length > lifted.lpDeserialized->instructions.size() * 2 + 256)
            return false;
        for (auto *tail : jumps) {
            edit.Begin();
            const auto copyOf = AppendRegionCopy({part}, code.data(), size, {0}, copies);
            Fission::PointJumpAt(*tail, static_cast<int32_t>(tail - code.data()), copyOf.at(head));
        }
        if (!jumps.empty())
            break;
    }
    if (copies.instructions.empty())
        return false;
    CommitRegionCopies(lifted, size, copies);
    return edit.Holds();
}

static bool RedirectBlockEdge(AnalyzedFunction &func, uint32_t fromId, uint32_t toId, uint32_t headerId) {
    auto &blocks = func.basicBlocks;
    if (fromId >= blocks.size() || toId >= blocks.size() || headerId >= blocks.size())
        return false;
    auto &from = blocks[fromId];
    const auto &to = blocks[toId];
    const auto &header = blocks[headerId];
    if (!from.lpHead || !from.lpTail || !to.lpHead || !header.lpHead)
        return false;
    auto &instructions = func.lpLiftedFunction->instructions;
    const int32_t tailPc = static_cast<int32_t>(from.lpTail - instructions.data());
    const int32_t headerPc = static_cast<int32_t>(header.lpHead - instructions.data());
    const auto jump = ControlFlowAnalyzer::JumpOperand(from.lpTail->operation);
    if (jump && from.successors.size() >= 2) {
        const int32_t targetPc = JumpTargetOf(*from.lpTail, tailPc);
        if (targetPc == static_cast<int32_t>(to.lpHead - instructions.data())) {
            PointJumpAt(*from.lpTail, tailPc, headerPc);
            return true;
        }
        return InsertJumpAfter(*func.lpLiftedFunction, tailPc, headerPc);
    }
    if (from.lpTail->operation == LiftedOperation::JUMP) {
        PointJumpAt(*from.lpTail, tailPc, headerPc);
        return true;
    }
    return InsertJumpAfter(*func.lpLiftedFunction, tailPc, headerPc);
}

// A peeled loop copy can leave a duplicate body block outside the loop after its copied test folds
// away. Redirect the copy's entry through the original loop header instead.
static bool UnpeelCopiedLoopEntries(AnalyzedFunction &func) {
    auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return false;
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    const auto dominates = [&](uint32_t ancestor, uint32_t block) { return intervals.Dominates(static_cast<int32_t>(ancestor), static_cast<int32_t>(block)); };
    const auto same = [](const LiftedInstruction &a, const LiftedInstruction &b) {
        if (a.operation != b.operation || a.operands.size() != b.operands.size())
            return false;
        for (size_t i = 0; i < a.operands.size(); ++i)
            if (!a.operands[i].Matches(b.operands[i]))
                return false;
        return true;
    };
    const auto pureTail = [](const LiftedInstruction &instruction) {
        return instruction.operation == LiftedOperation::NOP || instruction.operation == LiftedOperation::PHI || instruction.operation == LiftedOperation::LOAD ||
               instruction.operation == LiftedOperation::MOVE;
    };
    const uint32_t count = static_cast<uint32_t>(blocks.size());
    std::vector<std::vector<uint32_t>> livePreds(count);
    for (uint32_t id = 0; id < count; ++id) {
        auto &preds = livePreds[id];
        for (const uint32_t pred : blocks[id].predecessors)
            if (pred < count && pred != id && blocks[pred].bType != BlockType::Dead && blocks[pred].lpTail)
                preds.push_back(pred);
    }
    std::vector<uint8_t> onCycle(count, 0);
    std::vector<int32_t> component(count, -1);
    {
        std::vector<std::vector<uint32_t>> reverse(count);
        for (uint32_t from = 0; from < count; ++from)
            for (const uint32_t to : blocks[from].successors)
                if (to < count)
                    reverse[to].push_back(from);
        std::vector<uint8_t> seen(count, 0);
        std::vector<uint32_t> order;
        order.reserve(count);
        struct Frame {
            uint32_t id;
            size_t next;
        };
        for (uint32_t root = 0; root < count; ++root) {
            if (seen[root])
                continue;
            seen[root] = 1;
            std::vector<Frame> stack{{root, 0}};
            while (!stack.empty()) {
                Fission::CheckDecompileDeadline();
                auto &frame = stack.back();
                const auto &successors = blocks[frame.id].successors;
                if (frame.next < successors.size()) {
                    const uint32_t next = successors[frame.next++];
                    if (next < count && !seen[next]) {
                        seen[next] = 1;
                        stack.push_back({next, 0});
                    }
                } else {
                    order.push_back(frame.id);
                    stack.pop_back();
                }
            }
        }
        std::vector<uint32_t> componentSize;
        for (auto it = order.rbegin(); it != order.rend(); ++it) {
            if (component[*it] >= 0)
                continue;
            const int32_t id = static_cast<int32_t>(componentSize.size());
            uint32_t size = 0;
            std::vector<uint32_t> stack{*it};
            component[*it] = id;
            while (!stack.empty()) {
                Fission::CheckDecompileDeadline();
                const uint32_t current = stack.back();
                stack.pop_back();
                ++size;
                for (const uint32_t next : reverse[current])
                    if (component[next] < 0) {
                        component[next] = id;
                        stack.push_back(next);
                    }
            }
            componentSize.push_back(size);
        }
        for (uint32_t id = 0; id < count; ++id)
            if (componentSize[component[id]] > 1 || std::ranges::find(blocks[id].successors, id) != blocks[id].successors.end())
                onCycle[id] = 1;
    }
    const auto mix = [](uint64_t &hash, const uint64_t value) {
        hash ^= value + 0x9e3779b97f4a7c15ULL + (hash << 6) + (hash >> 2);
    };
    const auto mixInstruction = [&](uint64_t &hash, const LiftedInstruction &inst) {
        mix(hash, static_cast<uint64_t>(inst.operation));
        mix(hash, inst.operands.size());
        for (const auto &operand : inst.operands) {
            mix(hash, static_cast<uint64_t>(operand.type));
            mix(hash, operand.Payload());
        }
    };
    // a copy matches only a block whose code, short of the pure instructions either may end with, is the same
    const auto signature = [&](const BasicBlock &block) -> std::optional<uint64_t> {
        uint32_t found = 0;
        const LiftedInstruction *coreEnd = nullptr;
        for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI)
                continue;
            ++found;
            if (!pureTail(*inst))
                coreEnd = inst;
        }
        if (found < 8)
            return std::nullopt;
        uint64_t hash = 1469598103934665603ULL;
        for (const auto *inst = block.lpHead; coreEnd && inst <= coreEnd; ++inst)
            if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::PHI)
                mixInstruction(hash, *inst);
        return hash;
    };
    std::vector<std::optional<uint64_t>> signatures(count);
    for (uint32_t id = 0; id < count; ++id)
        if (blocks[id].lpHead && blocks[id].lpTail)
            signatures[id] = signature(blocks[id]);
    std::vector<std::pair<uint64_t, uint32_t>> copies;
    copies.reserve(count);
    // a copy that loops back by itself, or that nothing enters, never leads a peeled path on to the header
    for (uint32_t id = 0; id < count; ++id)
        if (blocks[id].bType == BlockType::Standard && signatures[id] && !livePreds[id].empty() &&
            std::ranges::none_of(blocks[id].successors, [&](uint32_t next) { return next < count && dominates(next, id); }))
            copies.emplace_back(*signatures[id], id);
    std::ranges::sort(copies, {}, [](const auto &entry) { return std::pair{entry.first, entry.second}; });
    std::vector<uint32_t> seen(count, 0);
    uint32_t stamp = 0;
    // each block's instructions past NOPs and PHIs, gathered the first time a pair asks
    std::vector<std::vector<const LiftedInstruction *>> filtered(count);
    std::vector<uint8_t> isFiltered(count, 0);
    const auto filteredOf = [&](const uint32_t id) -> const std::vector<const LiftedInstruction *> & {
        if (!std::exchange(isFiltered[id], 1))
            for (const auto *i = blocks[id].lpHead; i <= blocks[id].lpTail; ++i)
                if (i->operation != LiftedOperation::NOP && i->operation != LiftedOperation::PHI)
                    filtered[id].push_back(i);
        return filtered[id];
    };
    // the blocks a walk from each copy can step to, found without the header's own limits, which only cut the walk short;
    // nullopt when the copy's region is too large to gather
    std::vector<std::optional<std::vector<uint32_t>>> exits(count);
    std::vector<uint8_t> exitsKnown(count, 0);
    std::vector<uint32_t> regionSeen(count, 0);
    uint32_t regionStamp = 0;
    const auto exitsOf = [&](const uint32_t copyId) -> const std::optional<std::vector<uint32_t>> & {
        if (std::exchange(exitsKnown[copyId], 1))
            return exits[copyId];
        constexpr size_t kRegionLimit = 64;
        ++regionStamp;
        std::vector<uint32_t> targets, pending{copyId};
        regionSeen[copyId] = regionStamp;
        size_t walked = 0;
        while (!pending.empty()) {
            if (++walked > kRegionLimit)
                return exits[copyId];
            const uint32_t current = pending.back();
            pending.pop_back();
            if (std::ranges::any_of(blocks[current].successors, [&](uint32_t next) { return next < count && dominates(next, current); }))
                continue;
            for (const uint32_t next : blocks[current].successors) {
                if (next >= count || dominates(next, current))
                    continue;
                targets.push_back(next);
                if (dominates(copyId, next) && regionSeen[next] != regionStamp) {
                    regionSeen[next] = regionStamp;
                    pending.push_back(next);
                }
            }
        }
        std::ranges::sort(targets);
        exits[copyId] = std::move(targets);
        return exits[copyId];
    };
    for (uint32_t realId = 0; realId < count; ++realId) {
        Fission::CheckDecompileDeadline();
        const auto &real = blocks[realId];
        if (real.bType != BlockType::Standard || !real.lpHead || !real.lpTail || real.lpTail->operation == LiftedOperation::JUMP ||
            real.lpTail->operation == LiftedOperation::LOADNJUMP || real.lpTail->operation == LiftedOperation::RETURN || !signatures[realId])
            continue;
        if (livePreds[realId].size() != 1)
            continue;
        const uint32_t headerId = livePreds[realId].front();
        auto &header = blocks[headerId];
        if ((header.bType != BlockType::LoopHeader && header.bType != BlockType::IfHeader) || !header.lpTail ||
            header.bTerminator != BlockTerminator::Conditional || header.successors.size() != 2 ||
            std::ranges::find(header.successors, realId) == header.successors.end() || !onCycle[headerId] ||
            component[realId] != component[headerId])
            continue;
        // `real` is that loop's body: it comes back to the header itself, not round an enclosing loop
        const auto loopsBack = [&] {
            std::vector<uint8_t> walked(count, 0);
            std::vector<uint32_t> pending{realId};
            walked[realId] = 1;
            while (!pending.empty()) {
                const uint32_t at = pending.back();
                pending.pop_back();
                for (const uint32_t next : blocks[at].successors)
                    if (next == headerId && dominates(headerId, at))
                        return true;
                    else if (next < count && next != headerId && !std::exchange(walked[next], 1))
                        pending.push_back(next);
            }
            return false;
        };
        for (auto copyIt = std::lower_bound(copies.begin(), copies.end(), std::pair{*signatures[realId], uint32_t{0}});
             copyIt != copies.end() && copyIt->first == *signatures[realId]; ++copyIt) {
            const uint32_t copyId = copyIt->second;
            if (copyId == realId)
                continue;
            const auto &copy = blocks[copyId];
            if (!copy.lpHead || !copy.lpTail || dominates(headerId, copyId))
                continue;
            const auto &copyPreds = livePreds[copyId];
            if (copyPreds.empty() || std::ranges::any_of(copyPreds, [&](uint32_t pred) { return dominates(headerId, pred); }))
                continue;
            if (const auto &reach = exitsOf(copyId); reach && !std::ranges::binary_search(*reach, headerId))
                continue;
            const auto &left = filteredOf(copyId);
            const auto &right = filteredOf(realId);
            const size_t common = std::min(left.size(), right.size());
            if (common < 8)
                continue;
            bool equal = true;
            for (size_t i = 0; i < common && equal; ++i)
                equal = same(*left[i], *right[i]);
            if (!equal)
                continue;
            const auto &longer = left.size() > right.size() ? left : right;
            bool pureExtra = true;
            for (size_t i = common; i < longer.size() && pureExtra; ++i)
                pureExtra = pureTail(*longer[i]);
            if (!pureExtra)
                continue;
            // the peeled path must reach the real loop after its copied body runs once
            if (++stamp == 0) {
                std::ranges::fill(seen, 0);
                stamp = 1;
            }
            std::vector<uint32_t> pending{copyId};
            seen[copyId] = stamp;
            bool reachesHeader = false;
            while (!pending.empty() && !reachesHeader) {
                const uint32_t current = pending.back();
                pending.pop_back();
                if (std::ranges::any_of(blocks[current].successors, [&](uint32_t next) { return next < count && dominates(next, current); }))
                    continue;
                for (const uint32_t next : blocks[current].successors) {
                    if (next >= count || dominates(next, current))
                        continue;
                    if (next == headerId) {
                        reachesHeader = true;
                        break;
                    }
                    if (next != realId && next != copyId && !dominates(headerId, next) && dominates(copyId, next) && seen[next] != stamp) {
                        seen[next] = stamp;
                        pending.push_back(next);
                    }
                }
            }
            if (!reachesHeader || !loopsBack())
                continue;
            for (const uint32_t pred : copyPreds) {
                ProvenEdit edit(func);
                edit.Begin();
                if (RedirectBlockEdge(func, pred, copyId, headerId))
                    return edit.Holds();
            }
        }
    }
    return false;
}

// The compiler ends a loop's pass at one jump back; blocks laid out again can leave several. The earlier ones jump to the last.
static bool JoinPlainLatches(AnalyzedFunction &func) {
    auto &code = func.lpLiftedFunction->instructions;
    const auto &blocks = func.basicBlocks;
    const auto dominators = ImmediateDominators(func);
    const DominatorIntervals intervals(dominators);
    std::vector<std::pair<int32_t, int32_t>> moved;
    std::vector<int32_t> latches;
    for (const auto &header : blocks) {
        if (!header.lpHead || !DominatorReached(dominators, header.dwBlockId))
            continue;
        latches.clear();
        for (const uint32_t pred : header.predecessors)
            if (pred < blocks.size() && blocks[pred].lpTail && blocks[pred].lpTail->operation == LiftedOperation::JUMP &&
                DominatorReached(dominators, pred) && intervals.Dominates(static_cast<int32_t>(header.dwBlockId), static_cast<int32_t>(pred)))
                latches.push_back(static_cast<int32_t>(blocks[pred].lpTail - code.data()));
        if (latches.size() < 2)
            continue;
        const int32_t last = std::ranges::max(latches);
        for (const int32_t at : latches)
            if (at != last)
                moved.emplace_back(at, last);
    }
    ProvenEdit edit(func);
    for (const auto &[at, to] : moved) {
        edit.Begin();
        code[at].operands.resize(1);
        PointJumpAt(code[at], at, to);
    }
    return edit.Holds();
}

bool ControlFlowAnalyzer::GiveJumpsBack(AnalyzedFunction &func, const std::vector<std::pair<uint32_t, uint32_t>> &edges) {
    auto &lifted = *func.lpLiftedFunction;
    auto &code = lifted.instructions;
    const auto &blocks = func.basicBlocks;
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    const auto size = static_cast<int32_t>(code.size());
    ProvenEdit edit(func);
    edit.Begin();
    AppendedCopies copies;
    for (const auto &[from, to] : edges) {
        if (blocks[from].ifStatementTrue != to)
            continue;
        const int32_t at = pcOf(blocks[from].lpTail), next = size + static_cast<int32_t>(copies.instructions.size());
        LiftedOperand offset{};
        offset.type = LiftedOperandType::ImmediateInteger;
        LiftedInstruction jump{LiftedOperation::JUMP, next, {offset}};
        PointJumpAt(jump, next, JumpTargetOf(code[at], at));
        copies.instructions.push_back(std::move(jump));
        copies.origin.push_back(-1);
        PointJumpAt(code[at], at, next);
    }
    if (!copies.instructions.empty())
        CommitRegionCopies(lifted, size, copies);
    // the others run on into the header; putting a jump between moves the code behind it, so one at a time
    else if (edges.empty() || !InsertJumpAfter(lifted, pcOf(blocks[edges.front().first].lpTail), pcOf(blocks[edges.front().second].lpHead)))
        return false;
    return edit.Holds();
}

void ControlFlowAnalyzer::IdentifyStructures(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
    const auto threadFlagTests = [&] {
        bool any = false;
        const bool written = m_optimizing || m_flattened || m_relaid.contains(func.lpLiftedFunction);
        for (int round = 0; round < 32 && ThreadConstantFlagTests(func, written, m_deferInlineSelects ? &m_deferredInlineSelect : nullptr); ++round) {
            any = true;
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
        }
        return any;
    };
    const auto hasLayoutEdge = [&] {
        const auto dominators = ImmediateDominators(func);
        const DominatorIntervals intervals(dominators);
        for (const auto &block : func.basicBlocks) {
            if (!block.lpHead || block.bType == BlockType::Dead)
                continue;
            for (const uint32_t successor : block.successors)
                if (successor < block.dwBlockId && !intervals.Dominates(static_cast<int32_t>(successor), static_cast<int32_t>(block.dwBlockId)))
                    return true;
        }
        return false;
    };
    const auto relayout = [&] {
        if (NormalizeLayout(func)) {
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
        }
    };
    const auto reducible = [&] {
        const auto dominators = ImmediateDominators(func);
        const DominatorIntervals intervals(dominators);
        return !Irreducible(func.basicBlocks, [&](uint32_t a, uint32_t b) { return intervals.Dominates(static_cast<int32_t>(a), static_cast<int32_t>(b)); });
    };
    const auto normalizePeeledAndEntries = [&] {
        for (int round = 0; round < 64; ++round) {
            if (!UnpeelCopiedLoopEntries(func))
                break;
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
        }
    };
    const auto joinCopies = [&] {
        if (!m_relaid.contains(func.lpLiftedFunction) && reducible())
            return false;
        const auto rebuild = [&] {
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
        };
        bool joined = false, structured = reducible();
        boost::unordered_flat_set<int32_t> apart;
        for (int round = 0; round < 64; ++round) {
            auto saved = func.lpLiftedFunction->instructions;
            const auto copy = JoinHeaderCopies(func, apart, !structured);
            if (!copy)
                break;
            const auto &lifted = *func.lpLiftedFunction;
            const auto &constants = lifted.lpDeserialized->constants;
            Fission::ProgramComparison comparison{{saved, lifted.upvalueCloses, constants}, {lifted.instructions, lifted.upvalueCloses, constants}};
            const bool alike = comparison.RunsAlike(0, 0);
            rebuild();
            const bool now = reducible();
            if (!alike || (structured && !now)) {
                func.lpLiftedFunction->instructions = std::move(saved);
                rebuild();
                apart.insert(*copy);
                continue;
            }
            structured = now;
            joined = true;
        }
        if (joined)
            relayout();
        return joined;
    };
    const auto pairLoops = [&] {
        if (!JoinLoopCopies(*func.lpLiftedFunction))
            return;
        func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
        LinkBasicBlocks(func.basicBlocks);
        OptimiseGraphInternal(func.basicBlocks);
        PruneUnreachableBlocks(func.basicBlocks);
    };
    const auto spellOutCounters = [&] {
        if (!SpellOutCounters(*func.lpLiftedFunction))
            return false;
        func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
        LinkBasicBlocks(func.basicBlocks);
        if (NormalizeLayout(func, true)) {
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
        }
        OptimiseGraphInternal(func.basicBlocks);
        PruneUnreachableBlocks(func.basicBlocks);
        return true;
    };
    const auto runFlagThreadTests = [&] {
        const bool hadLayoutEdge = hasLayoutEdge();
        std::optional<std::vector<LiftedInstruction>> saved;
        if (!hadLayoutEdge)
            saved = func.lpLiftedFunction->instructions;
        if (!threadFlagTests())
            return false;
        if (!hadLayoutEdge && hasLayoutEdge()) {
            if (reducible()) {
                relayout();
                return true;
            }
            func.lpLiftedFunction->instructions = std::move(*saved);
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
            return false;
        }
        return true;
    };
    pairLoops();
    // a way into the middle of a loop is mostly one no run takes
    if (SpellOutCounters(*func.lpLiftedFunction, true)) {
        m_oddCounters.insert(func.lpLiftedFunction);
        bool folded = false, threaded = true;
        for (int round = 0; round < 64 && std::exchange(threaded, false) && FoldConstantBranches(func, threaded); ++round) {
            folded = true;
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
        }
        if (folded)
            relayout();
        if (runFlagThreadTests() || folded)
            pairLoops();
    }
    spellOutCounters();
    joinCopies();
    normalizePeeledAndEntries();
    if (runFlagThreadTests()) {
        pairLoops();
        // the tests settled may have been what hid which way a loop counts
        if (spellOutCounters())
            joinCopies();
    }
    // splitting a loop's entries can leave copies of the header it settled on
    for (int round = 0; round < 4; ++round) {
        const bool split = SplitIrreducibleEntries(func);
        relayout();
        if (split) {
            runFlagThreadTests();
            relayout();
        }
        if (!joinCopies())
            break;
    }
    if ((m_optimizing || m_flattened || m_relaid.contains(func.lpLiftedFunction)) && ThreadFlagLatches(func)) {
        func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
        LinkBasicBlocks(func.basicBlocks);
        OptimiseGraphInternal(func.basicBlocks);
        PruneUnreachableBlocks(func.basicBlocks);
        threadFlagTests();
    }
    if (RouteConditionalLatches(func)) {
        func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
        LinkBasicBlocks(func.basicBlocks);
        OptimiseGraphInternal(func.basicBlocks);
        PruneUnreachableBlocks(func.basicBlocks);
        threadFlagTests();
    }
    if (m_relaid.contains(func.lpLiftedFunction) && JoinPlainLatches(func)) {
        func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
        LinkBasicBlocks(func.basicBlocks);
        OptimiseGraphInternal(func.basicBlocks);
        PruneUnreachableBlocks(func.basicBlocks);
    }
    {
        // a conditional branch inside a loop that jumps straight to the header is a `continue`: route it through
        // the loop's unconditional latch block so the structure pass does not read it as a repeat-until test.
        // A nested loop header that is also an outer loop's back edge exits through a jump block of its own.
        auto &blocks = func.basicBlocks;
        auto *lifted = func.lpLiftedFunction;
        auto &instructions = lifted->instructions;
        if (!blocks.empty()) {
            const auto dominators = ImmediateDominators(func);
            const DominatorIntervals intervals(dominators);
            const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - instructions.data()); };
            std::vector<std::pair<int32_t, int32_t>> redirects;
            std::vector<std::pair<int32_t, uint32_t>> trampolines;
            for (const auto &header : blocks) {
                if (!header.lpHead)
                    continue;
                std::vector<uint32_t> latches;
                for (const uint32_t predId : header.predecessors) {
                    if (predId >= blocks.size() || predId == header.dwBlockId || !intervals.Dominates(header.dwBlockId, predId))
                        continue;
                    const auto &pred = blocks[predId];
                    if (!pred.lpHead || !pred.lpTail || pred.successors.size() != 1 || pred.successors.front() != header.dwBlockId ||
                        pred.lpTail->operation != LiftedOperation::JUMP)
                        continue;
                    bool pure = true;
                    for (const auto *inst = pred.lpHead; inst <= pred.lpTail; ++inst)
                        if (inst != pred.lpTail && inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::PHI) {
                            pure = false;
                            break;
                        }
                    if (pure)
                        latches.push_back(predId);
                }
                if (latches.empty())
                    continue;
                uint32_t canonical = latches.front();
                for (const uint32_t latch : latches)
                    if (blocks[latch].lpHead->instructionIndex < blocks[canonical].lpHead->instructionIndex)
                        canonical = latch;
                const int32_t latchPc = pcOf(blocks[canonical].lpHead);
                for (const uint32_t predId : header.predecessors) {
                    if (predId == canonical || predId >= blocks.size() || predId == header.dwBlockId || !intervals.Dominates(header.dwBlockId, predId))
                        continue;
                    const auto &pred = blocks[predId];
                    if (!pred.lpTail)
                        continue;
                    const auto jump = JumpOperand(pred.lpTail->operation);
                    if (!jump || pred.lpTail->operation == LiftedOperation::JUMP || pred.lpTail->operation == LiftedOperation::LOADNJUMP ||
                        pred.lpTail->operation == LiftedOperation::RETURN)
                        continue;
                    const int32_t at = pcOf(pred.lpTail);
                    if (JumpTargetOf(*pred.lpTail, at) == pcOf(header.lpHead))
                        redirects.emplace_back(at, latchPc);
                }
            }
            // whether `id` ends a pass of an outer loop from inside a loop nested in it
            const auto leavesInnerLoop = [&](uint32_t id) {
                const auto outer = std::ranges::find_if(blocks[id].successors, [&](uint32_t succ) { return intervals.Dominates(succ, id); });
                if (outer == blocks[id].successors.end())
                    return false;
                std::vector<uint8_t> seen(blocks.size(), 0);
                std::vector<uint32_t> pending;
                for (const uint32_t succ : blocks[id].successors)
                    if (succ != *outer)
                        pending.push_back(succ);
                while (!pending.empty()) {
                    const uint32_t current = pending.back();
                    pending.pop_back();
                    if (current == id)
                        return true;
                    if (current == *outer || std::exchange(seen[current], 1))
                        continue;
                    pending.insert(pending.end(), blocks[current].successors.begin(), blocks[current].successors.end());
                }
                return false;
            };
            for (const auto &source : blocks) {
                if (!source.lpTail || source.lpHead == source.lpTail)
                    continue;
                const auto jump = JumpOperand(source.lpTail->operation);
                if (!jump || source.lpTail->operation == LiftedOperation::JUMP || source.lpTail->operation == LiftedOperation::LOADNJUMP ||
                    source.lpTail->operation == LiftedOperation::RETURN)
                    continue;
                const bool sourceHeader = std::ranges::any_of(source.predecessors, [&](uint32_t predId) {
                    return predId < blocks.size() && predId != source.dwBlockId && intervals.Dominates(source.dwBlockId, predId);
                });
                if (!sourceHeader && !(m_relaid.contains(lifted) && leavesInnerLoop(source.dwBlockId)))
                    continue;
                const int32_t at = pcOf(source.lpTail);
                const int32_t targetPc = JumpTargetOf(*source.lpTail, at);
                const auto target = std::ranges::find_if(blocks, [&](const BasicBlock &block) { return block.lpHead && pcOf(block.lpHead) == targetPc; });
                if (target == blocks.end() || target->dwBlockId == source.dwBlockId || !intervals.Dominates(target->dwBlockId, source.dwBlockId))
                    continue;
                if (std::ranges::any_of(redirects, [&](const auto &entry) { return entry.first == at; }))
                    continue;
                trampolines.emplace_back(at, target->dwBlockId);
            }
            ProvenEdit edit(func);
            if (!redirects.empty() || !trampolines.empty())
                edit.Begin();
            for (const auto &[at, target] : redirects)
                PointJumpAt(instructions[at], at, target);
            if (!trampolines.empty()) {
                const int32_t base = static_cast<int32_t>(instructions.size());
                AppendedCopies copies;
                for (const auto &[at, targetId] : trampolines) {
                    const int32_t next = base + static_cast<int32_t>(copies.instructions.size());
                    LiftedOperand offset{};
                    offset.type = LiftedOperandType::ImmediateInteger;
                    LiftedInstruction jump{LiftedOperation::JUMP, next, {offset}};
                    PointJumpAt(jump, next, pcOf(blocks[targetId].lpHead));
                    copies.instructions.push_back(std::move(jump));
                    copies.origin.push_back(-1);
                    PointJumpAt(instructions[at], at, next);
                }
                CommitRegionCopies(*lifted, base, copies);
            }
            if (edit.Holds()) {
                func.basicBlocks = PartitionBlocks(lifted);
                LinkBasicBlocks(func.basicBlocks);
                OptimiseGraphInternal(func.basicBlocks);
                PruneUnreachableBlocks(func.basicBlocks);
            }
        }
    }
    pairLoops();
    this->IdentifyStructuresInternal(func);

    for (auto &f : func.innerFunctions)
        this->IdentifyStructures(f);
}

// An instruction put in ahead of the word `before`. It jumps to a word of the code around, or to piece `~target` put in with it.
struct Splice {
    int32_t before;
    LiftedInstruction instruction;
    std::optional<int32_t> target{};
};

// Puts `pieces` in and sends the jumps `redirected` names elsewhere. A jump to a word lands past what was put in ahead of it.
// Returns where each word went.
static std::vector<int32_t>
SpliceCode(LiftedFunction &lifted, const std::vector<Splice> &pieces, const boost::unordered_flat_map<int32_t, int32_t> &redirected) {
    auto &code = lifted.instructions;
    const auto size = static_cast<int32_t>(code.size());
    std::vector<size_t> order(pieces.size());
    std::iota(order.begin(), order.end(), size_t{0});
    std::ranges::stable_sort(order, {}, [&](size_t piece) { return pieces[piece].before; });

    std::vector<LiftedInstruction> rebuilt;
    std::vector<int32_t> origin, moved(static_cast<size_t>(size) + 1), placed(pieces.size());
    std::vector<std::optional<int32_t>> goals;
    rebuilt.reserve(code.size() + pieces.size());
    size_t next = 0;
    for (int32_t pc = 0; pc <= size; ++pc) {
        for (; next < order.size() && pieces[order[next]].before == pc; ++next) {
            placed[order[next]] = static_cast<int32_t>(rebuilt.size());
            rebuilt.push_back(pieces[order[next]].instruction);
            origin.push_back(-1);
            goals.push_back(pieces[order[next]].target);
        }
        moved[pc] = static_cast<int32_t>(rebuilt.size());
        if (pc == size)
            break;
        std::optional<int32_t> goal;
        if (const auto jump = ControlFlowAnalyzer::JumpOperand(code[pc].operation); jump && code[pc].operands.size() > jump->first)
            if (const int32_t target = JumpTargetOf(code[pc], pc); target >= 0 && target < size)
                goal = target;
        if (const auto elsewhere = redirected.find(pc); elsewhere != redirected.end())
            goal = elsewhere->second;
        rebuilt.push_back(std::move(code[pc]));
        origin.push_back(pc);
        goals.push_back(goal);
    }
    for (int32_t at = 0; at < static_cast<int32_t>(rebuilt.size()); ++at) {
        rebuilt[at].instructionIndex = at;
        if (goals[at])
            PointJumpAt(rebuilt[at], at, *goals[at] < 0 ? placed[~*goals[at]] : moved[*goals[at]]);
    }
    code = std::move(rebuilt);

    for (auto *table : {&lifted.inlineOrigin, &lifted.inlineLine, &lifted.recoveredCallAt})
        if (table->size() == static_cast<size_t>(size)) {
            std::vector<int32_t> carried(origin.size());
            for (size_t at = 0; at < origin.size(); ++at)
                carried[at] = origin[at] < 0 ? -1 : (*table)[origin[at]];
            *table = std::move(carried);
        }
    for (auto &[pc, reg] : lifted.upvalueCloses)
        if (pc >= 0 && pc <= size)
            pc = moved[pc];
    for (auto &local : lifted.lpDeserialized->locvars) {
        local.startpc = moved[std::clamp(local.startpc, 0, size)];
        local.endpc = moved[std::clamp(local.endpc, 0, size)];
    }
    ReencodeLines(*lifted.lpDeserialized, origin, size);
    return moved;
}

bool ControlFlowAnalyzer::RouteThroughSelector(AnalyzedFunction &func, uint32_t shared) {
    auto &lifted = *func.lpLiftedFunction;
    auto &debug = *lifted.lpDeserialized;
    auto &code = lifted.instructions;
    if (shared >= func.basicBlocks.size() || !func.basicBlocks[shared].lpHead || debug.maxstacksize >= 250)
        return false;
    // the tests of a selector have to be shared
    if (const auto &head = *func.basicBlocks[shared].lpHead; func.selectorsFrom != 0 &&
                                                             (head.operation == LiftedOperation::JUMPIFNOT || head.operation == LiftedOperation::JUMPXEQK) &&
                                                             head.operands[0].value.reg >= func.selectorsFrom)
        return false;
    SetDebugFunction(&lifted);
    if (func.relaid)
        m_relaid.insert(&lifted);
    const auto pcOf = [&](const LiftedInstruction *instruction) { return static_cast<int32_t>(instruction - code.data()); };
    const int32_t sharedAt = pcOf(func.basicBlocks[shared].lpHead);

    // the graph as the code spells it: every block a path runs through has its own jump to point elsewhere
    AnalyzedFunction plain{&lifted, PartitionBlocks(&lifted), {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}};
    auto &blocks = plain.basicBlocks;
    LinkBasicBlocks(blocks);
    PruneUnreachableBlocks(blocks);
    const auto entry = std::ranges::find_if(blocks, [&](const BasicBlock &block) { return pcOf(block.lpHead) == sharedAt; });
    if (entry == blocks.end() || entry->bType == BlockType::Dead)
        return false;
    const uint32_t joined = entry->dwBlockId;
    const auto dominators = ImmediateDominators(plain);
    const DominatorIntervals intervals(dominators);
    const auto dominates = [&](uint32_t ancestor, uint32_t block) { return intervals.Dominates(static_cast<int32_t>(ancestor), static_cast<int32_t>(block)); };
    const int32_t fork = DominatorOf(dominators, static_cast<int32_t>(joined));
    // a loop's own way back stays; past that there have to be several ways in
    if (fork < 0 || std::ranges::count_if(entry->predecessors, [&](uint32_t from) { return !dominates(joined, from); }) < 2)
        return false;

    // what runs from where the paths part up to the shared block
    std::vector<uint8_t> between(blocks.size(), 0);
    std::vector<uint32_t> pending;
    between[fork] = 1;
    const auto reach = [&](uint32_t id) {
        if (!between[id] && !dominates(joined, id)) {
            between[id] = 1;
            pending.push_back(id);
        }
    };
    std::ranges::for_each(blocks[joined].predecessors, reach);
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        std::ranges::for_each(blocks[id].predecessors, reach);
    }

    // where it goes on: a block only one path returns in stays with that path
    std::vector<uint32_t> targets{joined};
    for (const auto &block : blocks)
        if (between[block.dwBlockId])
            for (const uint32_t to : block.successors)
                if (!between[to] && !std::ranges::contains(targets, to) && !(blocks[to].bType == BlockType::Return && blocks[to].predecessors.size() == 1) &&
                    !(blocks[to].bTerminator == BlockTerminator::Return && blocks[to].predecessors.size() == 1))
                    targets.push_back(to);
    if (targets.size() < 2 || targets.size() > 64)
        return false;
    std::ranges::sort(targets.begin() + 1, targets.end());

    // a register an earlier selector is done with, or a new one: it is needed no longer than from the notes to the tests
    const auto readAfter = [&](uint8_t reg) {
        std::vector<uint8_t> seen(blocks.size(), 0);
        std::vector<uint32_t> ahead = targets;
        while (!ahead.empty()) {
            const uint32_t id = ahead.back();
            ahead.pop_back();
            if (std::exchange(seen[id], 1))
                continue;
            bool written = false;
            for (const auto *at = blocks[id].lpHead; at <= blocks[id].lpTail && !written; ++at)
                if (!at->operands.empty() && at->operands[0].type == LiftedOperandType::Register && at->operands[0].value.reg == reg) {
                    if (at->operation != LiftedOperation::LOAD)
                        return true;
                    written = true;
                }
            if (!written)
                ahead.insert(ahead.end(), blocks[id].successors.begin(), blocks[id].successors.end());
        }
        return false;
    };
    uint8_t selector = debug.maxstacksize;
    for (uint8_t reg = func.selectorsFrom; reg != 0 && reg < debug.maxstacksize && selector == debug.maxstacksize; ++reg)
        if (!readAfter(reg))
            selector = reg;
    const auto operand = [](LiftedOperandType type) {
        LiftedOperand value{};
        value.type = type;
        return value;
    };
    const auto reads = [&](LiftedOperation operation) {
        LiftedInstruction instruction{operation, 0, {operand(LiftedOperandType::Register), operand(LiftedOperandType::ImmediateInteger)}};
        instruction.operands[0].value.reg = selector;
        return instruction;
    };
    const LiftedInstruction jump{LiftedOperation::JUMP, 0, {operand(LiftedOperandType::ImmediateInteger)}};
    const bool two = targets.size() == 2;

    std::vector<Splice> pieces;
    boost::unordered_flat_map<int32_t, int32_t> redirected;
    std::vector<int32_t> notes(targets.size(), -1); // per target, the piece noting it
    std::vector<size_t> meets;                      // pieces that jump to the tests
    const auto note = [&](size_t target, int32_t before) {
        auto load = reads(LiftedOperation::LOAD);
        if (two) {
            load.operands[1] = operand(LiftedOperandType::ImmediateBool);
            load.operands[1].value.imm.b = target == 0;
        } else {
            load.operands[1].value.imm.n = static_cast<int32_t>(target) + 1;
        }
        notes[target] = static_cast<int32_t>(pieces.size());
        pieces.push_back({before, std::move(load)});
        meets.push_back(pieces.size());
        pieces.push_back({before, jump});
    };
    const auto targetAt = [&](int32_t pc) {
        return static_cast<size_t>(std::ranges::find_if(targets, [&](uint32_t target) { return pcOf(blocks[target].lpHead) == pc; }) - targets.begin());
    };
    const auto falls = [](LiftedOperation operation) {
        return operation != LiftedOperation::JUMP && operation != LiftedOperation::LOADNJUMP && operation != LiftedOperation::RETURN;
    };
    int32_t behind = 0;
    for (const auto &block : blocks)
        if (between[block.dwBlockId]) {
            const int32_t next = pcOf(block.lpTail) + 1;
            behind = (std::max)(behind, next);
            if (falls(block.lpTail->operation))
                if (const size_t target = targetAt(next); target < targets.size())
                    note(target, next);
        }
    // code falling out of the last of them to a block of its own steps over what is put in there
    if (const auto last = std::ranges::find_if(blocks, [&](const BasicBlock &block) { return pcOf(block.lpTail) + 1 == behind; });
        last != blocks.end() && falls(last->lpTail->operation) && targetAt(behind) == targets.size() && static_cast<size_t>(behind) < code.size())
        pieces.push_back({behind, jump, behind});
    for (const auto &block : blocks) {
        if (!between[block.dwBlockId])
            continue;
        const auto to = JumpOperand(block.lpTail->operation);
        const int32_t at = pcOf(block.lpTail);
        const size_t target = to ? targetAt(JumpTargetOf(*block.lpTail, at)) : targets.size();
        if (target == targets.size())
            continue;
        if (notes[target] < 0)
            note(target, behind);
        redirected.emplace(at, ~notes[target]);
    }
    const auto tests = static_cast<int32_t>(pieces.size());
    for (const size_t piece : meets)
        pieces[piece].target = ~tests;
    const auto constantOf = [&](double value) {
        for (size_t index = 0; index < debug.constants.size(); ++index)
            if (const auto &constant = debug.constants[index]; constant.kType == LUA_TNUMBER && std::holds_alternative<LuauNumber>(constant.constantData) &&
                                                               std::get<LuauNumber>(constant.constantData) == value)
                return static_cast<int32_t>(index);
        LuauConstant constant(LUA_TNUMBER);
        constant.constantData = LuauNumber{value};
        debug.constants.push_back(std::move(constant));
        return static_cast<int32_t>(debug.constants.size() - 1);
    };
    if (two)
        pieces.push_back({behind, reads(LiftedOperation::JUMPIFNOT), pcOf(blocks[targets[1]].lpHead)});
    else
        for (size_t target = targets.size(); --target > 0;) {
            auto test = reads(LiftedOperation::JUMPXEQK);
            test.operands.push_back(operand(LiftedOperandType::ImmediateConstant));
            test.operands.push_back(operand(LiftedOperandType::ImmediateBool));
            test.operands[2].value.imm.k = constantOf(static_cast<double>(target) + 1);
            test.operands[3].value.imm.b = false;
            pieces.push_back({behind, std::move(test), pcOf(blocks[targets[target]].lpHead)});
            pieces.push_back({behind, LiftedInstruction{LiftedOperation::NOP, 0, {}}});
        }
    pieces.push_back({behind, jump, sharedAt});

    ProvenEdit edit(func);
    edit.Adds(selector);
    edit.Begin();
    const auto moved = SpliceCode(lifted, pieces, redirected);
    if (!edit.Holds())
        return false;
    if (selector == debug.maxstacksize) {
        if (func.selectorsFrom == 0)
            func.selectorsFrom = selector;
        ++debug.maxstacksize;
    }
    if (debug.codeMovedTo.empty())
        debug.codeMovedTo = moved;
    else
        for (auto &pc : debug.codeMovedTo)
            pc = pc < static_cast<int32_t>(moved.size()) ? moved[pc] : pc;
    const auto rebuild = [&] {
        func.basicBlocks = PartitionBlocks(&lifted);
        LinkBasicBlocks(func.basicBlocks);
        OptimiseGraphInternal(func.basicBlocks);
        PruneUnreachableBlocks(func.basicBlocks);
    };
    rebuild();
    if (NormalizeLayout(func)) {
        rebuild();
        // no telling where each word is now
        std::ranges::fill(debug.codeMovedTo, INT32_MAX);
    }
    IdentifyStructuresInternal(func);
    return true;
}

std::string GraphVisualizer::EscapeHtml(const std::string &str) {
    std::string result;
    for (char c : str) {
        switch (c) {
        case '&':
            result += "&amp;";
            break;
        case '<':
            result += "&lt;";
            break;
        case '>':
            result += "&gt;";
            break;
        case '\"':
            result += "&quot;";
            break;
        case '\'':
            result += "&#39;";
            break;
        case '\n':
            result += "<BR ALIGN=\"LEFT\"/>";
            break;
        case '\t':
            result += "&nbsp;&nbsp;&nbsp;&nbsp;";
            break;
        default:
            result += c;
            break;
        }
    }
    return result;
}

std::string GraphVisualizer::BlockTypeToString(BlockType type) {
    switch (type) {
    case BlockType::Standard:
        return "Standard";
    case BlockType::IfHeader:
        return "If";
    case BlockType::LoopHeader:
        return "LoopHead";
    case BlockType::LoopLatch:
        return "LoopLatch";
    case BlockType::Break:
        return "Break (Loop)";
    case BlockType::Continue:
        return "Continue (Loop)";
    case BlockType::Return:
        return "Return";
    case BlockType::Dead:
        return "Dead";
    default:
        return "Unknown";
    }
}

std::string GraphVisualizer::OperationToString(LiftedOperation op) { return std::string(::OperationToString(op)); }

std::string GraphVisualizer::FormatOperand(const LiftedOperand &operand, bool isSsa) {
    switch (operand.type) {
    case LiftedOperandType::Register:
        if (isSsa && operand.ssaVersion != -1) {
            return std::format("R{}<SUB>{}</SUB>", operand.value.reg, operand.ssaVersion);
        }
        if (isSsa) {
            return std::format("R{}<SUB>undef</SUB>", operand.value.reg);
        }
        return std::format("R{}", operand.value.reg);
    case LiftedOperandType::ImmediateNil:
        return "nil";
    case LiftedOperandType::ImmediateInteger:
        return std::format("0x{:X}", static_cast<uint32_t>(operand.value.imm.n));
    case LiftedOperandType::ImmediateBool:
        return operand.value.imm.b ? "true" : "false";
    case LiftedOperandType::ImmediateConstant:
        return std::format("K{}", operand.value.imm.k);
    case LiftedOperandType::ImmediateAux:
        return std::format("AUX_{}", operand.value.imm.u);
    default:
        return "?";
    }
}
std::string GraphVisualizer::GenerateNodeHtml(const BasicBlock &block, const LiftedFunction *func, bool isSsa) {
    std::stringstream ss;

    ss << "<TABLE BORDER=\"1\" CELLBORDER=\"0\" CELLSPACING=\"0\" CELLPADDING=\"4\">";

    std::string spec = "";

    if (block.bType == BlockType::LoopHeader || block.bType == BlockType::LoopLatch) {
        if ((block.dwBlockFlags & LoopBlockFlags::ForGeneralLoop) == LoopBlockFlags::ForGeneralLoop) {
            spec = "/For Loop (General Form)";
        } else if ((block.dwBlockFlags & LoopBlockFlags::ForGeneralLoop_Indexed) == LoopBlockFlags::ForGeneralLoop_Indexed) {
            spec = "/For Loop (Indexed Next Form)";
        } else if ((block.dwBlockFlags & LoopBlockFlags::ForGeneralLoop_Pairs) == LoopBlockFlags::ForGeneralLoop_Pairs) {
            spec = "/For Loop (Next Form)";
        } else if ((block.dwBlockFlags & LoopBlockFlags::ForNumericLoop) == LoopBlockFlags::ForNumericLoop) {
            spec = "/For Loop (Numeric Form)";
        } else if ((block.dwBlockFlags & LoopBlockFlags::RepeatUntilLoop) == LoopBlockFlags::RepeatUntilLoop) {
            spec = "/repeat-until structure";
        } else if ((block.dwBlockFlags & LoopBlockFlags::WhileLoop) == LoopBlockFlags::WhileLoop) {
            spec = "/while structure";
        } else {
            spec = "/unrecognized structure";
        }
    }

    ss << "<TR><TD ALIGN=\"LEFT\" BALIGN=\"LEFT\"><B>BLOCK " << block.dwBlockId << " [" << BlockTypeToString(block.bType) << spec << "]</B>";
    if (block.bTerminator == BlockTerminator::Conditional)
        ss << " (Cond)";
    else if (block.bTerminator == BlockTerminator::Unconditional)
        ss << " (Jump)";
    ss << "</TD></TR>";

    ss << "<TR><TD ALIGN=\"LEFT\"><FONT COLOR=\"#888888\">--------------------------------------------------</FONT></TD></TR>";

    if (isSsa) {
        for (const auto &phi : block.phiNodes) {
            std::stringstream line;
            line << FormatOperand(phi.operands[0], isSsa) << " = ϕ(";
            for (size_t i = 1; i < phi.operands.size(); ++i) {
                line << FormatOperand(phi.operands[i], isSsa);
                if (i < phi.operands.size() - 1)
                    line << ", ";
            }
            line << ")";
            ss << "<TR><TD ALIGN=\"LEFT\" BALIGN=\"LEFT\"><I>" << line.str() << "</I></TD></TR>";
        }
        if (!block.phiNodes.empty()) {
            ss << "<TR><TD ALIGN=\"LEFT\"><FONT COLOR=\"#888888\">--------------------------------------------------</FONT></TD></TR>";
        }
    }

    if (block.lpHead && block.lpTail) {
        if (block.dwBlockId == 0) {
            std::stringstream line;
            line << "; Function Debug Name: " << func->name << "\n";
            line << "; Bytecode ID: " << static_cast<int32_t>(func->lpDeserialized->bytecodeId) << "\n";
            line << "; Defined at line: " << static_cast<int32_t>(func->lpDeserialized->lineDefined) << "\n";
            line << "; Total Registers Used: " << static_cast<int32_t>(func->lpDeserialized->maxstacksize) << "\n";
            line << "; Number of Upvalues: " << static_cast<int32_t>(func->lpDeserialized->nups) << "\n";
            line << "; Number of Arguments: " << static_cast<int32_t>(func->lpDeserialized->numparams);
            if (func->lpDeserialized->numparams > 0)
                line << " (R0 - R" << static_cast<int>(func->lpDeserialized->numparams) - 1 << ")";
            line << "\n" << "; Is Variadic: " << (func->lpDeserialized->isvararg ? "Yes" : "No") << ".\n";

            line << "";
            ss << "<TR><TD ALIGN=\"LEFT\" BALIGN=\"LEFT\"><FONT COLOR=\"#005500\">" << EscapeHtml(line.str()) << "</FONT></TD></TR>";
        }
        const LiftedInstruction *current = block.lpHead;
        while (true) {
            if (current < func->instructions.data() || current >= func->instructions.data() + func->instructions.size()) {
                ss << "<TR><TD ALIGN=\"LEFT\"><FONT COLOR=\"RED\">(Ptr Error)</FONT></TD></TR>";
                break;
            }

            std::stringstream line;
            auto idx = std::distance(func->instructions.data(), current);

            line << "_" << idx << ": " << OperationToString(current->operation) << " ";

            for (size_t i = 0; i < current->operands.size(); ++i) {
                line << FormatOperand(current->operands[i], isSsa);
                if (i < current->operands.size() - 1)
                    line << ", ";
            }

            if (current->instructionRemarks) {
                std::string cmt{*current->instructionRemarks};
                if (cmt.find("INFO: ") == 0)
                    cmt = cmt.substr(6);
                line << "  <FONT COLOR=\"#005500\">; " << EscapeHtml(cmt) << "</FONT>";
            }

            ss << "<TR><TD ALIGN=\"LEFT\" BALIGN=\"LEFT\">" << line.str() << "</TD></TR>";

            if (current == block.lpTail)
                break;
            current++;
        }
    } else {
        ss << "<TR><TD ALIGN=\"LEFT\">(Empty)</TD></TR>";
    }

    if (!block.analysisNotes.empty()) {
        ss << "<TR><TD ALIGN=\"LEFT\"><FONT COLOR=\"#888888\">--------------------------------------------------</FONT></TD></TR>";
        ss << "<TR><TD ALIGN=\"LEFT\"><FONT COLOR=\"#555555\"><B>WHY</B></FONT></TD></TR>";
        for (const auto &note : block.analysisNotes)
            ss << "<TR><TD ALIGN=\"LEFT\" BALIGN=\"LEFT\"><FONT POINT-SIZE=\"9\" COLOR=\"#555555\">" << EscapeHtml(note) << "</FONT></TD></TR>";
    }

    ss << "</TABLE>";
    return ss.str();
}

void GraphVisualizer::GenerateFunctionGraph(std::stringstream &dot, const AnalyzedFunction &func, const std::string &funcPrefix, bool isSsa) {
    dot << "\n    subgraph cluster_" << funcPrefix << " {\n";
    dot << "        label=\"" << EscapeHtml(func.lpLiftedFunction->name) << (isSsa ? " (SSA)" : "") << "\";\n";
    dot << "        style=filled; color=lightgrey; node [style=filled,color=white];\n";

    for (const auto &block : func.basicBlocks) {
        if (block.bType == BlockType::Error)
            continue;

        std::string uniqueNodeId = std::format("{}_BLK_{}", funcPrefix, block.dwBlockId);

        std::string fillColor = "white";
        if (block.dwBlockId == 0)
            fillColor = "#E8F5E9"; // Entry
        else if (block.bType == BlockType::Return)
            fillColor = "#FFEBEE"; // Exit
        else if (block.bType == BlockType::LoopHeader)
            fillColor = "#FFF8E1"; // Loop Head
        else if (block.bType == BlockType::LoopLatch)
            fillColor = "#F5F5F5"; // Loop Latch

        dot << "        " << uniqueNodeId << " [\n";
        dot << "            shape=plain\n";
        dot << "            label=<" << GenerateNodeHtml(block, func.lpLiftedFunction, isSsa) << ">\n";
        dot << "            fillcolor=\"" << fillColor << "\"\n";
        dot << "            fontname=\"Courier New\" fontsize=10\n";
        dot << "        ];\n";
    }

    for (const auto &block : func.basicBlocks) {
        if (block.bType == BlockType::Dead || block.bType == BlockType::Error)
            continue;

        std::string srcId = std::format("{}_BLK_{}", funcPrefix, block.dwBlockId);

        bool isFornPrep = (block.lpTail && block.lpTail->operation == LiftedOperation::FORNPREP) ||
                          (block.lpTail && block.lpTail->operation == LiftedOperation::FORGPREP) ||
                          (block.lpTail && block.lpTail->operation == LiftedOperation::FORGPREP_NEXT) ||
                          (block.lpTail && block.lpTail->operation == LiftedOperation::FORGPREP_INEXT);
        bool isFornLoop = (block.lpTail && (block.lpTail->operation == LiftedOperation::FORNLOOP || block.lpTail->operation == LiftedOperation::FORGLOOP));

        if (block.bTerminator == BlockTerminator::Conditional) {
            if (isFornPrep) {
                // FORNPREP: Fallthrough=Enter(Green), Jump=Skip(Red)
                if (block.successors.size() >= 1) // Jump Target (Skip)
                    dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[0])
                        << " [label=\"Skip\", color=\"red3\", fontcolor=\"red3\"];\n";
                if (block.successors.size() >= 2) // Fallthrough (Enter)
                    dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[1])
                        << " [label=\"Enter\", color=\"green4\", fontcolor=\"green4\", weight=2];\n";
            } else if (isFornLoop) {
                // FORNLOOP: Jump=Loop(Blue), Fallthrough=Exit(Red)
                if (block.successors.size() >= 1) // Jump Target (Loop Back)
                    dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[0])
                        << " [label=\"Loop\", style=dashed, color=\"blue\", fontcolor=\"blue\"];\n";
                if (block.successors.size() >= 2) // Fallthrough (Exit)
                    dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[1])
                        << " [label=\"Exit\", color=\"red3\", fontcolor=\"red3\", penwidth=2];\n";
            } else {
                // Standard If/Else
                if (block.successors.size() >= 1)
                    dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[0])
                        << " [label=\"True\", color=\"green4\", fontcolor=\"green4\"];\n";
                if (block.successors.size() >= 2)
                    dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[1])
                        << " [label=\"False\", color=\"red3\", fontcolor=\"red3\"];\n";
            }
        } else {
            for (size_t i = 0; i < block.successors.size(); ++i) {
                bool isBackEdge = (block.successors[i] <= block.dwBlockId);
                dot << "        " << srcId << " -> " << std::format("{}_BLK_{}", funcPrefix, block.successors[i]);
                if (isBackEdge && block.bTerminator == BlockTerminator::Unconditional)
                    dot << " [style=dashed, color=blue, label=\"Back\"];\n";
                else
                    dot << " [color=black];\n";
            }
        }

        // link closures to their children
        if (block.lpHead && block.lpTail) {
            const LiftedInstruction *curr = block.lpHead;
            while (true) {
                if (curr->operation == LiftedOperation::NEWCLOSURE) {
                    if (curr->operands.size() >= 2 && curr->operands[1].type == LiftedOperandType::ImmediateConstant) {
                        int protoIndex = (curr->operands[1].value.imm.k);
                        std::string childEntryId = std::format("{}_SUB_{}_BLK_0", funcPrefix, protoIndex);
                        dot << "        " << srcId << " -> " << childEntryId
                            << " [label=\"Create a New Instance of Closure\", style=dotted, color=purple, fontcolor=purple];\n";
                    }
                } else if (curr->operation == LiftedOperation::DUPCLOSURE) {
                    if (curr->operands.size() >= 3 && curr->operands[2].type == LiftedOperandType::ImmediateInteger) {
                        int protoIndex = (curr->operands[2].value.imm.n);
                        std::string childEntryId = std::format("{}_SUB_{}_BLK_0", funcPrefix, protoIndex);
                        dot << "        " << srcId << " -> " << childEntryId
                            << " [label=\"Attempt to Duplicate Instance of Closure\", style=dotted, color=purple, fontcolor=purple];\n";
                    }
                }
                if (curr == block.lpTail)
                    break;
                curr++;
            }
        }
    }

    int subFuncIndex = 0;
    for (const auto &sub : func.innerFunctions) {
        std::string subPrefix = std::format("{}_SUB_{}", funcPrefix, subFuncIndex++);
        GenerateFunctionGraph(dot, sub, subPrefix, isSsa);
    }
    dot << "    }\n";
}

std::string GraphVisualizer::GenerateDotGraph(const AnalyzedFunction &rootAnalysis, GraphContent contentMode) {
    std::stringstream dot;
    dot << "digraph LuauCFG {\n";
    dot << "    compound=true;\n";
    dot << "    labelloc=\"t\";\n";
    dot << "    fontname=\"Courier New\";\n";

    if (contentMode == GraphContent::IROnly || contentMode == GraphContent::Both) {
        dot << "subgraph cluster_non_ssa {\n";
        dot << "    label=\"Non-SSA\";\n";
        GenerateFunctionGraph(dot, rootAnalysis, "ROOT_NON_SSA", false);
        dot << "}\n";
    }

    if (contentMode == GraphContent::SSAOnly || contentMode == GraphContent::Both) {
        dot << "subgraph cluster_ssa {\n";
        dot << "    label=\"SSA\";\n";
        GenerateFunctionGraph(dot, rootAnalysis, "ROOT_SSA", true);
        dot << "}\n";
    }

    dot << "}\n";
    return dot.str();
}
